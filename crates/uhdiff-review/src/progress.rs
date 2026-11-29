//! Non-blocking, stderr-only CLI progress indicator backed by a background render thread.
//!
//! All terminal rendering runs on a dedicated thread that polls [`ProgressState`] at ~60ms
//! intervals and writes exclusively to `stderr`, keeping `stdout` clean for piped JSON or
//! text output. Shutdown via [`ProgressBar::finish_with_summary`] or [`Drop`] wakes the
//! render thread immediately via [`ProgressState::finish`] so teardown completes in < 1ms.

#![expect(
    clippy::module_name_repetitions,
    reason = "ProgressMode and ProgressBar are imported directly by name"
)]

use alloc::string::String;
use alloc::sync::Arc;
use core::fmt::{self, Write as _};
use core::time::Duration;
use std::io::{self, IsTerminal as _, Write as _};
use std::thread::{self, JoinHandle};
use std::time::Instant;

use uhdiff_hir::progress::{Phase, ProgressState};

/// Frame interval for the animated terminal spinner (~60ms).
const TICK_INTERVAL: Duration = Duration::from_millis(60);

/// Number of character cells in the Unicode progress bar.
const BAR_WIDTH: usize = 10;

/// Filled cell glyph (`█`) for the determinate progress bar.
const BAR_FILLED: char = '\u{2588}';

/// Empty cell glyph (`░`) for the determinate progress bar.
const BAR_EMPTY: char = '\u{2591}';

/// Braille spinner frames (`⠋⠙⠹⠸⠼⠴⠦⠧⠇⠏`) cycled smoothly on each tick.
const SPINNER_FRAMES: [char; 10] = [
    '\u{280b}', '\u{2819}', '\u{2839}', '\u{2838}', '\u{283c}', '\u{2834}', '\u{2826}', '\u{2827}',
    '\u{2807}', '\u{280f}',
];

/// ANSI sequence to return to column 0 and clear the entire current line.
const CLEAR_LINE: &str = "\r\x1b[2K";

/// Controls how CLI progress is rendered on `stderr`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
#[non_exhaustive]
pub enum ProgressMode {
    /// Animated TTY spinner when `stderr` is a terminal; silent (no thread) otherwise.
    #[default]
    Auto,
    /// Always render animated spinner lines to `stderr`, even when not a TTY.
    Always,
    /// Emit one plain line to `stderr` on each phase transition (no ANSI escapes).
    Plain,
    /// Disabled: spawn no thread and write nothing to `stderr`.
    Off,
}

/// Active rendering strategy resolved from [`ProgressMode`] and `stderr().is_terminal()`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ResolvedMode {
    /// Animated carriage-return spinner + bar.
    Tty,
    /// Single-line plain-text phase transitions.
    Plain,
    /// Completely disabled.
    Off,
}

/// Background-threaded CLI progress bar that renders to `stderr` and cleans up on [`Drop`].
pub struct ProgressBar {
    /// Shared atomic progress state passed into pipeline workers.
    state: Arc<ProgressState>,
    /// Handle to the background render thread (`None` when disabled or already joined).
    handle: Option<JoinHandle<()>>,
    /// Resolved rendering strategy.
    mode: ResolvedMode,
    /// Guards against double-finishing when [`Self::finish_with_summary`] is followed by [`Drop`].
    finished: bool,
}

impl fmt::Debug for ProgressBar {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ProgressBar")
            .field("state", &self.state)
            .field("mode", &self.mode)
            .field("active_thread", &self.handle.is_some())
            .field("finished", &self.finished)
            .finish_non_exhaustive()
    }
}

impl ProgressBar {
    /// Starts a new [`ProgressBar`] according to `mode`.
    ///
    /// Spawns zero background threads when `mode` is [`ProgressMode::Off`] or when `mode` is
    /// [`ProgressMode::Auto`] and `stderr` is not a terminal.
    #[must_use]
    pub fn start(mode: ProgressMode) -> Self {
        let state = ProgressState::shared();
        let started_at = Instant::now();
        let resolved = match mode {
            ProgressMode::Off => ResolvedMode::Off,
            ProgressMode::Always => ResolvedMode::Tty,
            ProgressMode::Plain => ResolvedMode::Plain,
            ProgressMode::Auto => {
                if io::stderr().is_terminal() {
                    ResolvedMode::Tty
                } else {
                    ResolvedMode::Off
                }
            }
        };

        let handle = match resolved {
            ResolvedMode::Off => None,
            ResolvedMode::Tty => {
                let thread_state = Arc::clone(&state);
                thread::Builder::new()
                    .name(String::from("uhdiff-progress"))
                    .spawn(move || render_tty_loop(&thread_state, started_at))
                    .ok()
            }
            ResolvedMode::Plain => {
                let thread_state = Arc::clone(&state);
                thread::Builder::new()
                    .name(String::from("uhdiff-progress"))
                    .spawn(move || render_plain_loop(&thread_state, started_at))
                    .ok()
            }
        };

        let effective_mode = if handle.is_some() {
            resolved
        } else {
            ResolvedMode::Off
        };

        Self {
            state,
            handle,
            mode: effective_mode,
            finished: false,
        }
    }

    /// Returns a cloned handle to the underlying [`ProgressState`] for worker threads.
    #[must_use]
    pub fn state(&self) -> Arc<ProgressState> {
        Arc::clone(&self.state)
    }

    /// Stops the background thread, clears the progress line, and emits no summary.
    pub fn finish(&mut self) {
        self.finish_with_summary(None);
    }

    /// Stops the background thread immediately, clears the spinner line, and optionally prints
    /// a dim summary line to `stderr`.
    pub fn finish_with_summary(&mut self, summary: Option<&str>) {
        if self.finished {
            return;
        }
        self.finished = true;
        self.state.finish();

        if let Some(join_handle) = self.handle.take() {
            drop(join_handle.join());
        }

        match self.mode {
            ResolvedMode::Off => {}
            ResolvedMode::Tty => {
                let mut stderr = io::stderr().lock();
                drop(stderr.write_all(CLEAR_LINE.as_bytes()));
                if let Some(text) = summary
                    && !text.is_empty()
                {
                    let mut line = String::with_capacity(text.len().saturating_add(10));
                    line.push_str("\x1b[2m");
                    line.push_str(text);
                    line.push_str("\x1b[0m\n");
                    drop(stderr.write_all(line.as_bytes()));
                }
                drop(stderr.flush());
            }
            ResolvedMode::Plain => {
                if let Some(text) = summary
                    && !text.is_empty()
                {
                    let mut stderr = io::stderr().lock();
                    let mut line = String::with_capacity(text.len().saturating_add(1));
                    line.push_str(text);
                    line.push('\n');
                    drop(stderr.write_all(line.as_bytes()));
                    drop(stderr.flush());
                }
            }
        }
    }
}

impl Drop for ProgressBar {
    fn drop(&mut self) {
        self.finish_with_summary(None);
    }
}

/// Renders animated spinner + progress bar frames to `stderr` until `state` finishes.
fn render_tty_loop(state: &ProgressState, started_at: Instant) {
    let mut frame_idx = 0_usize;
    loop {
        let snap = state.snapshot();
        if snap.finished {
            break;
        }

        let spinner = SPINNER_FRAMES
            .get(frame_idx.checked_rem(SPINNER_FRAMES.len()).unwrap_or(0))
            .copied()
            .unwrap_or('\u{280b}');
        let line = format_line(
            spinner,
            snap.phase.label(),
            &snap.detail,
            snap.done,
            snap.total,
            started_at.elapsed().as_millis(),
        );

        let mut output = String::with_capacity(CLEAR_LINE.len().saturating_add(line.len()));
        output.push_str(CLEAR_LINE);
        output.push_str(&line);

        {
            let mut stderr = io::stderr().lock();
            drop(stderr.write_all(output.as_bytes()));
            drop(stderr.flush());
        }

        frame_idx = frame_idx.wrapping_add(1);
        if state.wait_for_tick(TICK_INTERVAL) {
            break;
        }
    }
}

/// Emits one plain-text line to `stderr` whenever the active phase or detail changes.
fn render_plain_loop(state: &ProgressState, started_at: Instant) {
    let mut last_phase: Option<Phase> = None;
    let mut last_detail = String::new();

    loop {
        let snap = state.snapshot();
        if snap.finished {
            break;
        }

        let changed = last_phase != Some(snap.phase) || last_detail != snap.detail;
        if changed {
            last_phase = Some(snap.phase);
            last_detail.clone_from(&snap.detail);

            let elapsed = format_elapsed(started_at.elapsed().as_millis());
            let mut line = String::with_capacity(64);
            append_phase_label(&mut line, snap.phase.label(), &snap.detail);
            if snap.total > 0 {
                line.push_str(" (");
                append_thousands(&mut line, snap.total);
                line.push(')');
            }
            line.push_str(" [");
            line.push_str(&elapsed);
            line.push_str("]\n");

            let mut stderr = io::stderr().lock();
            drop(stderr.write_all(line.as_bytes()));
            drop(stderr.flush());
        }

        if state.wait_for_tick(TICK_INTERVAL) {
            break;
        }
    }
}

/// Formats a single animated progress line without leading ANSI clear escapes or trailing newline.
///
/// Examples:
/// - Indeterminate: `<spinner> Discovering files  0.2s`
/// - Determinate:   `<spinner> Extracting symbols [███████░░░] 11,402/14,910 (76%)  0.8s`
#[must_use]
pub(crate) fn format_line(
    spinner: char,
    phase: &str,
    detail: &str,
    done: usize,
    total: usize,
    elapsed_ms: u128,
) -> String {
    let mut out = String::with_capacity(96);
    out.push(spinner);
    out.push(' ');
    append_phase_label(&mut out, phase, detail);

    if total > 0 {
        let clamped_done = done.min(total);
        let done_wide = u128::try_from(clamped_done).unwrap_or(0);
        let total_wide = u128::try_from(total).unwrap_or(1);
        let bar_wide = u128::try_from(BAR_WIDTH).unwrap_or(10);

        let filled_wide = done_wide
            .saturating_mul(bar_wide)
            .checked_div(total_wide)
            .unwrap_or(0);
        let filled = usize::try_from(filled_wide)
            .unwrap_or(BAR_WIDTH)
            .min(BAR_WIDTH);
        let empty = BAR_WIDTH.saturating_sub(filled);

        let percent = done_wide
            .saturating_mul(100)
            .checked_div(total_wide)
            .unwrap_or(0);

        out.push_str(" [");
        for _cell in 0_usize..filled {
            out.push(BAR_FILLED);
        }
        for _cell in 0_usize..empty {
            out.push(BAR_EMPTY);
        }
        out.push_str("] ");
        append_thousands(&mut out, clamped_done);
        out.push('/');
        append_thousands(&mut out, total);
        out.push_str(" (");
        let _res = write!(out, "{percent}");
        out.push_str("%)");
    }

    out.push_str("  ");
    out.push_str(&format_elapsed(elapsed_ms));
    out
}

/// Appends the phase label and optional detail text to `out`.
fn append_phase_label(out: &mut String, phase: &str, detail: &str) {
    if detail.is_empty() {
        out.push_str(phase);
    } else if phase == Phase::Custom.label() || phase.is_empty() {
        out.push_str(detail);
    } else {
        out.push_str(phase);
        out.push_str(": ");
        out.push_str(detail);
    }
}

/// Formats `value` with ASCII comma thousands separators (e.g. `11402` -> `"11,402"`).
#[cfg(test)]
#[must_use]
pub(crate) fn format_count(value: usize) -> String {
    let mut out = String::with_capacity(16);
    append_thousands(&mut out, value);
    out
}

/// Appends `value` formatted with ASCII comma thousands separators to `out`.
fn append_thousands(out: &mut String, value: usize) {
    let mut digits = String::with_capacity(20);
    let _res = write!(digits, "{value}");
    let len = digits.len();
    for (idx, byte) in digits.bytes().enumerate() {
        let remaining = len.saturating_sub(idx);
        if idx > 0 && remaining.checked_rem(3) == Some(0) {
            out.push(',');
        }
        out.push(char::from(byte));
    }
}

/// Formats an elapsed duration in milliseconds as a concise string (`0.8s`, `12.4s`, `1m 05s`).
#[must_use]
pub(crate) fn format_elapsed(elapsed_ms: u128) -> String {
    let total_tenths = elapsed_ms.checked_div(100).unwrap_or(0);
    let total_secs = total_tenths.checked_div(10).unwrap_or(0);
    let tenths = total_tenths.checked_rem(10).unwrap_or(0);

    let mut out = String::with_capacity(12);
    if total_secs >= 60 {
        let mins = total_secs.checked_div(60).unwrap_or(0);
        let secs = total_secs.checked_rem(60).unwrap_or(0);
        let _res = write!(out, "{mins}m {secs:02}s");
    } else {
        let _res = write!(out, "{total_secs}.{tenths}s");
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn format_count_adds_thousands_separators() {
        assert_eq!(format_count(0), "0");
        assert_eq!(format_count(7), "7");
        assert_eq!(format_count(999), "999");
        assert_eq!(format_count(1_000), "1,000");
        assert_eq!(format_count(11_402), "11,402");
        assert_eq!(format_count(1_234_567), "1,234,567");
    }

    #[test]
    fn format_elapsed_subminute_and_minute() {
        assert_eq!(format_elapsed(0), "0.0s");
        assert_eq!(format_elapsed(840), "0.8s");
        assert_eq!(format_elapsed(12_450), "12.4s");
        assert_eq!(format_elapsed(65_000), "1m 05s");
        assert_eq!(format_elapsed(125_999), "2m 05s");
    }

    #[test]
    fn format_line_indeterminate_and_detail() {
        let plain = format_line('\u{280b}', "Discovering files", "", 0, 0, 250);
        assert_eq!(plain, "\u{280b} Discovering files  0.2s");

        let with_detail = format_line(
            '\u{2819}',
            "Fetching repository",
            "origin/main",
            0,
            0,
            1_400,
        );
        assert_eq!(
            with_detail,
            "\u{2819} Fetching repository: origin/main  1.4s"
        );

        let custom = format_line('\u{2839}', "Working", "Cloning repo", 0, 0, 500);
        assert_eq!(custom, "\u{2839} Cloning repo  0.5s");
    }

    #[test]
    fn format_line_determinate_bar_and_clamping() {
        let mid = format_line('\u{2838}', "Extracting symbols", "", 11_402, 14_910, 820);
        assert_eq!(
            mid,
            "\u{2838} Extracting symbols [\u{2588}\u{2588}\u{2588}\u{2588}\u{2588}\u{2588}\u{2588}\u{2591}\u{2591}\u{2591}] 11,402/14,910 (76%)  0.8s"
        );

        let full = format_line('\u{283c}', "Resolving calls", "", 500, 500, 2_100);
        assert_eq!(
            full,
            "\u{283c} Resolving calls [\u{2588}\u{2588}\u{2588}\u{2588}\u{2588}\u{2588}\u{2588}\u{2588}\u{2588}\u{2588}] 500/500 (100%)  2.1s"
        );

        let overflow = format_line('\u{2834}', "Resolving calls", "", 600, 500, 2_100);
        assert_eq!(
            overflow,
            "\u{2834} Resolving calls [\u{2588}\u{2588}\u{2588}\u{2588}\u{2588}\u{2588}\u{2588}\u{2588}\u{2588}\u{2588}] 500/500 (100%)  2.1s"
        );
    }

    #[test]
    fn off_mode_spawns_no_thread() {
        let mut bar = ProgressBar::start(ProgressMode::Off);
        assert!(bar.handle.is_none());
        bar.state().set_phase_with_total(Phase::Extracting, 10);
        bar.state().inc(5);
        assert_eq!(bar.state().done(), 5);
        bar.finish_with_summary(Some("done"));
        assert!(bar.state().is_finished());
    }

    #[test]
    fn finish_shuts_down_without_waiting_for_tick() {
        let mut bar = ProgressBar::start(ProgressMode::Plain);
        assert!(bar.handle.is_some());

        let finish_started = Instant::now();
        bar.finish_with_summary(None);
        let teardown_elapsed = finish_started.elapsed();

        assert!(bar.handle.is_none());
        assert!(bar.state().is_finished());
        // Must wake immediately via Condvar, well below the 60ms tick interval.
        assert!(teardown_elapsed < Duration::from_millis(30));

        // Second finish call is a safe no-op.
        bar.finish();
    }
}
