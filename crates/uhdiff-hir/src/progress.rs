//! Lock-free, atomic progress state shared between worker threads and a CLI progress renderer.
//!
//! Worker threads update progress via relaxed atomic counters (`inc`, `set_done`) and
//! phase transitions (`set_phase`, `set_phase_with_total`) with zero mutex contention on
//! the hot path. A separate background renderer thread polls [`ProgressState::snapshot`]
//! and blocks on [`ProgressState::wait_for_tick`], waking immediately when
//! [`ProgressState::finish`] is called.

use alloc::string::String;
use alloc::sync::Arc;
use core::fmt;
use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use core::time::Duration;
use std::sync::{Condvar, Mutex, PoisonError};

/// High-level pipeline or CLI execution phase.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum Phase {
    /// Walking the workspace to discover source files.
    Discovering,
    /// Parsing and extracting symbols from source files.
    Extracting,
    /// Building the workspace symbol and type index.
    Indexing,
    /// Resolving call targets and type references.
    Resolving,
    /// Condensing strongly connected components into a layered DAG.
    Condensing,
    /// Formatting or serializing the output payload.
    Serializing,
    /// Cloning or fetching a remote repository or pull request.
    FetchingRepo,
    /// Computing git or unified diff hunks and changed symbols.
    Diffing,
    /// Custom phase described via [`ProgressState::set_detail`].
    Custom,
}

impl Phase {
    /// Converts this phase to its compact numeric discriminant for atomic storage.
    #[must_use]
    pub const fn as_usize(self) -> usize {
        match self {
            Self::Discovering => 0,
            Self::Extracting => 1,
            Self::Indexing => 2,
            Self::Resolving => 3,
            Self::Condensing => 4,
            Self::Serializing => 5,
            Self::FetchingRepo => 6,
            Self::Diffing => 7,
            Self::Custom => 8,
        }
    }

    /// Reconstructs a [`Phase`] from its numeric discriminant, falling back to [`Phase::Custom`].
    #[must_use]
    pub const fn from_usize(index: usize) -> Self {
        match index {
            0 => Self::Discovering,
            1 => Self::Extracting,
            2 => Self::Indexing,
            3 => Self::Resolving,
            4 => Self::Condensing,
            5 => Self::Serializing,
            6 => Self::FetchingRepo,
            7 => Self::Diffing,
            _ => Self::Custom,
        }
    }

    /// Returns the concise human-readable label for this phase.
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::Discovering => "Discovering files",
            Self::Extracting => "Extracting symbols",
            Self::Indexing => "Indexing workspace",
            Self::Resolving => "Resolving calls",
            Self::Condensing => "Condensing DAG",
            Self::Serializing => "Serializing output",
            Self::FetchingRepo => "Fetching repository",
            Self::Diffing => "Computing diff",
            Self::Custom => "Working",
        }
    }
}

/// Point-in-time snapshot of [`ProgressState`] read by a renderer thread.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
#[expect(
    clippy::module_name_repetitions,
    reason = "ProgressSnapshot is part of the public progress API"
)]
pub struct ProgressSnapshot {
    /// Active execution phase.
    pub phase: Phase,
    /// Optional custom detail text for the current phase.
    pub detail: String,
    /// Completed work items in the current phase.
    pub done: usize,
    /// Total expected work items in the current phase (`0` if indeterminate).
    pub total: usize,
    /// Whether the tracked operation has finished.
    pub finished: bool,
}

/// Thread-safe, lock-free-on-hot-path progress state shared via `Arc<ProgressState>`.
#[expect(
    clippy::module_name_repetitions,
    reason = "ProgressState is the required public type name"
)]
pub struct ProgressState {
    /// Encoded [`Phase`] discriminant.
    phase_idx: AtomicUsize,
    /// Number of completed items in the current phase.
    done: AtomicUsize,
    /// Total expected items in the current phase (`0` when indeterminate).
    total: AtomicUsize,
    /// Whether [`Self::finish`] has been called.
    finished: AtomicBool,
    /// Whether `detail` currently holds non-empty text for the active phase.
    has_detail: AtomicBool,
    /// Custom phase detail text (locked only on rare phase-detail changes).
    detail: Mutex<String>,
    /// Condition variable paired with `wake_lock` for immediate shutdown wakeup.
    wake_cond: Condvar,
    /// Flag guarded by `wake_lock` signaling completion to `wait_for_tick`.
    wake_lock: Mutex<bool>,
}

impl Default for ProgressState {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for ProgressState {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ProgressState")
            .field("phase", &self.phase())
            .field("done", &self.done())
            .field("total", &self.total())
            .field("finished", &self.is_finished())
            .finish_non_exhaustive()
    }
}

impl ProgressState {
    /// Creates a new [`ProgressState`] initialized at [`Phase::Discovering`].
    #[must_use]
    pub const fn new() -> Self {
        Self {
            phase_idx: AtomicUsize::new(Phase::Discovering.as_usize()),
            done: AtomicUsize::new(0),
            total: AtomicUsize::new(0),
            finished: AtomicBool::new(false),
            has_detail: AtomicBool::new(false),
            detail: Mutex::new(String::new()),
            wake_cond: Condvar::new(),
            wake_lock: Mutex::new(false),
        }
    }

    /// Creates a new [`ProgressState`] wrapped in an [`Arc`].
    #[must_use]
    pub fn shared() -> Arc<Self> {
        Arc::new(Self::new())
    }

    /// Transitions to `phase` with an indeterminate item count (`total = 0`).
    ///
    /// Lock-free: performs only atomic stores.
    pub fn set_phase(&self, phase: Phase) {
        self.done.store(0, Ordering::Relaxed);
        self.total.store(0, Ordering::Release);
        self.has_detail.store(false, Ordering::Release);
        self.phase_idx.store(phase.as_usize(), Ordering::Release);
    }

    /// Transitions to `phase` with a known `total` item count and resets `done` to `0`.
    ///
    /// Lock-free: performs only atomic stores.
    pub fn set_phase_with_total(&self, phase: Phase, total: usize) {
        self.done.store(0, Ordering::Relaxed);
        self.total.store(total, Ordering::Release);
        self.has_detail.store(false, Ordering::Release);
        self.phase_idx.store(phase.as_usize(), Ordering::Release);
    }

    /// Updates the optional detail string for the current phase.
    ///
    /// Intended for infrequent phase-level annotations (~6 times per run), not hot loops.
    pub fn set_detail(&self, detail: &str) {
        let mut guard = self.detail.lock().unwrap_or_else(PoisonError::into_inner);
        guard.clear();
        guard.push_str(detail);
        drop(guard);
        self.has_detail.store(!detail.is_empty(), Ordering::Release);
    }

    /// Increments the completed-item counter by `count` using a relaxed atomic fetch-add.
    ///
    /// Safe to call from hot worker loops with zero mutex contention.
    pub fn inc(&self, count: usize) {
        let _prev = self.done.fetch_add(count, Ordering::Relaxed);
    }

    /// Sets the completed-item counter directly using a relaxed atomic store.
    pub fn set_done(&self, done: usize) {
        self.done.store(done, Ordering::Relaxed);
    }

    /// Updates the total expected item count for the current phase.
    pub fn set_total(&self, total: usize) {
        self.total.store(total, Ordering::Release);
    }

    /// Marks the operation as finished and wakes any thread waiting in [`Self::wait_for_tick`].
    pub fn finish(&self) {
        self.finished.store(true, Ordering::Release);
        let mut guard = self
            .wake_lock
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        *guard = true;
        drop(guard);
        self.wake_cond.notify_all();
    }

    /// Returns the current [`Phase`].
    #[must_use]
    pub fn phase(&self) -> Phase {
        Phase::from_usize(self.phase_idx.load(Ordering::Acquire))
    }

    /// Returns the current completed-item count.
    #[must_use]
    pub fn done(&self) -> usize {
        self.done.load(Ordering::Relaxed)
    }

    /// Returns the current total-item count (`0` if indeterminate).
    #[must_use]
    pub fn total(&self) -> usize {
        self.total.load(Ordering::Acquire)
    }

    /// Returns `true` once [`Self::finish`] has been called.
    #[must_use]
    pub fn is_finished(&self) -> bool {
        self.finished.load(Ordering::Acquire)
    }

    /// Returns a copy of the active detail string (empty if none is set for the active phase).
    #[must_use]
    pub fn detail(&self) -> String {
        if !self.has_detail.load(Ordering::Acquire) {
            return String::new();
        }
        let guard = self.detail.lock().unwrap_or_else(PoisonError::into_inner);
        guard.clone()
    }

    /// Captures a consistent-enough point-in-time [`ProgressSnapshot`] for display.
    #[must_use]
    pub fn snapshot(&self) -> ProgressSnapshot {
        let finished = self.is_finished();
        let phase = self.phase();
        let total = self.total();
        let done = self.done();
        let detail = self.detail();
        ProgressSnapshot {
            phase,
            detail,
            done,
            total,
            finished,
        }
    }

    /// Blocks for up to `timeout` or until [`Self::finish`] is called.
    ///
    /// Returns `true` if the operation has finished, or `false` if the timeout elapsed first.
    pub fn wait_for_tick(&self, timeout: Duration) -> bool {
        if self.is_finished() {
            return true;
        }
        let (final_guard, _wait_result) = self
            .wake_cond
            .wait_timeout_while(
                self.wake_lock
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner),
                timeout,
                |is_done| !*is_done,
            )
            .unwrap_or_else(PoisonError::into_inner);
        let signalled = *final_guard;
        drop(final_guard);
        signalled || self.is_finished()
    }
}

#[cfg(test)]
mod tests {
    use std::thread;
    use std::time::Instant;

    use super::*;

    #[test]
    fn phase_round_trip_and_labels() {
        let all_phases = [
            Phase::Discovering,
            Phase::Extracting,
            Phase::Indexing,
            Phase::Resolving,
            Phase::Condensing,
            Phase::Serializing,
            Phase::FetchingRepo,
            Phase::Diffing,
            Phase::Custom,
        ];
        for (expected_idx, phase) in all_phases.into_iter().enumerate() {
            assert_eq!(phase.as_usize(), expected_idx);
            assert_eq!(Phase::from_usize(expected_idx), phase);
            assert_ne!(phase.label(), "");
        }
        assert_eq!(Phase::from_usize(999), Phase::Custom);
    }

    #[test]
    fn phase_transitions_reset_counters_and_detail() {
        let state = ProgressState::new();
        state.set_phase_with_total(Phase::Extracting, 100);
        state.set_detail("parsing workspace");
        state.inc(42);

        let snap = state.snapshot();
        assert_eq!(snap.phase, Phase::Extracting);
        assert_eq!(snap.done, 42);
        assert_eq!(snap.total, 100);
        assert_eq!(snap.detail, "parsing workspace");
        assert!(!snap.finished);

        state.set_phase(Phase::Indexing);
        let next_snap = state.snapshot();
        assert_eq!(next_snap.phase, Phase::Indexing);
        assert_eq!(next_snap.done, 0);
        assert_eq!(next_snap.total, 0);
        assert_eq!(next_snap.detail, "");

        state.set_done(15);
        state.set_total(30);
        assert_eq!(state.done(), 15);
        assert_eq!(state.total(), 30);
    }

    #[test]
    fn concurrent_inc_is_exact() {
        let state = ProgressState::shared();
        state.set_phase_with_total(Phase::Extracting, 4_000);

        let mut handles = Vec::new();
        for _worker in 0_usize..4_usize {
            let shared_state = Arc::clone(&state);
            handles.push(thread::spawn(move || {
                for _iter in 0_usize..1_000_usize {
                    shared_state.inc(1);
                }
            }));
        }
        for handle in handles {
            assert_eq!(handle.join().ok(), Some(()));
        }
        assert_eq!(state.done(), 4_000);
    }

    #[test]
    fn finish_wakes_wait_for_tick_immediately() {
        let state = ProgressState::shared();
        let worker_state = Arc::clone(&state);

        let started = Instant::now();
        let handle = thread::spawn(move || worker_state.wait_for_tick(Duration::from_secs(5)));

        thread::sleep(Duration::from_millis(5));
        state.finish();

        let woke = handle.join().unwrap_or(false);
        assert!(woke);
        assert!(state.is_finished());
        assert!(started.elapsed() < Duration::from_millis(500));
    }
}
