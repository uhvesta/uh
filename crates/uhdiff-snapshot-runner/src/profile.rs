//! CPU-profiling mode: runs `uhdiff dag` under the platform sampler (`/usr/bin/sample` on
//! macOS, `perf` on Linux), folds the stacks, demangles Rust symbols, and writes
//! `stacks.out` and `summary.txt`.

use alloc::collections::{BTreeMap, BTreeSet};
use core::time::Duration;
use std::env;
use std::fs;
use std::io::{self, BufReader, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::thread;
use std::time::Instant;

/// How many frames each `summary.txt` table lists.
const TOP_FRAMES: usize = 30;

/// How long to wait for the sampler to finish writing after the profiled process exits.
const SAMPLER_GRACE: Duration = Duration::from_secs(300);

/// What to profile and where to put the results.
#[derive(Debug)]
pub(crate) struct ProfileRequest<'req> {
    /// The `uhdiff` binary.
    pub uhdiff: &'req Path,
    /// The repository passed to `uhdiff dag`.
    pub repo: &'req Path,
    /// Extra arguments forwarded to `uhdiff dag`.
    pub uhdiff_args: &'req [String],
    /// Profile name: the output directory is `profiles/<name>/`.
    pub name: &'req str,
    /// Number of profiled runs; their samples are summed.
    pub runs: u32,
}

/// Folded stacks: `frame;frame;...` mapped to its sample count.
type Folded = BTreeMap<String, u64>;

/// The smallest `uhdiff dag --json` output accepted as a real run.
const MIN_OUTPUT_BYTES: u64 = 64;

/// What one profiled run produced.
#[derive(Debug)]
struct RunRecord {
    /// Wall time from spawn to exit.
    wall: Duration,
    /// Bytes `uhdiff` wrote to stdout.
    stdout_bytes: u64,
    /// `nodes` in the DAG it printed.
    nodes: usize,
    /// `edges` in the DAG it printed.
    edges: usize,
}

/// The profiled repository and how many files it holds.
#[derive(Debug)]
struct Checkout {
    /// The directory `uhdiff dag` is run on.
    path: PathBuf,
    /// Files under `path`, excluding `.git/`.
    files: usize,
}

/// Profiles `uhdiff dag` and writes the profile files, printing their paths and the summary.
pub(crate) fn run_profile(req: &ProfileRequest<'_>) -> Result<(), String> {
    let out_dir = output_dir(req.name);
    fs::create_dir_all(&out_dir)
        .map_err(|err| format!("failed to create {}: {err}", out_dir.display()))?;

    let checkout = Checkout {
        path: req.repo.to_path_buf(),
        files: count_files(req.repo),
    };

    let mut folded = Folded::new();
    let mut records = Vec::new();
    for run_idx in 0..req.runs.max(1) {
        let (wall, run_folded) = profile_once(req, &out_dir, run_idx)?;
        let record = check_run_output(&out_dir, wall)?;
        records.push(record);
        for (stack, count) in run_folded {
            let slot = folded.entry(stack).or_insert(0);
            *slot = slot.saturating_add(count);
        }
    }
    if folded.is_empty() {
        return Err(
            "no samples collected: every run finished before the sampler attached".to_owned(),
        );
    }

    let stacks_path = out_dir.join("stacks.out");
    let summary_path = out_dir.join("summary.txt");

    let mut stacks_text = String::new();
    for (stack, count) in &folded {
        push_line(&mut stacks_text, &format!("{stack} {count}"));
    }
    fs::write(&stacks_path, &stacks_text)
        .map_err(|err| format!("failed to write {}: {err}", stacks_path.display()))?;

    let summary = summarize(req, &checkout, &records, &folded);
    fs::write(&summary_path, &summary)
        .map_err(|err| format!("failed to write {}: {err}", summary_path.display()))?;

    drop(writeln!(
        io::stdout(),
        "{summary}\nProfile written to:\n  {}\n  {}",
        stacks_path.display(),
        summary_path.display()
    ));
    Ok(())
}

/// `$BUILD_WORKSPACE_DIRECTORY/profiles/<name>` under `bazel run`, else `./profiles/<name>`.
fn output_dir(name: &str) -> PathBuf {
    let root = env::var_os("BUILD_WORKSPACE_DIRECTORY").map_or_else(
        || env::current_dir().unwrap_or_else(|_| PathBuf::from(".")),
        PathBuf::from,
    );
    root.join("profiles").join(name)
}

/// Counts regular files under `dir` (following symlinks), skipping `.git`.
fn count_files(dir: &Path) -> usize {
    let mut count: usize = 0;
    let mut pending = vec![dir.to_path_buf()];
    while let Some(current) = pending.pop() {
        let Ok(entries) = fs::read_dir(&current) else {
            continue;
        };
        for entry in entries.filter_map(Result::ok) {
            let path = entry.path();
            if entry.file_name() == ".git" {
                continue;
            }
            if path.is_dir() {
                pending.push(path);
                continue;
            }
            if path.is_file() {
                count = count.saturating_add(1);
            }
        }
    }
    count
}

/// Path of the captured `uhdiff` stdout for a run.
fn stdout_path(out_dir: &Path) -> PathBuf {
    out_dir.join("uhdiff.stdout.json")
}

/// Path of the captured `uhdiff` stderr for a run.
fn stderr_path(out_dir: &Path) -> PathBuf {
    out_dir.join("uhdiff.stderr.txt")
}

/// Opens the stdout and stderr capture files for a run.
fn capture_files(out_dir: &Path) -> Result<(fs::File, fs::File), String> {
    let open = |path: PathBuf| {
        fs::File::create(&path).map_err(|err| format!("failed to create {}: {err}", path.display()))
    };
    Ok((open(stdout_path(out_dir))?, open(stderr_path(out_dir))?))
}

/// The last lines of the captured stderr, for error messages.
fn stderr_tail(out_dir: &Path) -> String {
    let text = fs::read_to_string(stderr_path(out_dir)).unwrap_or_default();
    let lines: Vec<&str> = text.lines().collect();
    let start = lines.len().saturating_sub(20);
    lines.get(start..).unwrap_or(&[]).join("\n")
}

/// Checks that a run printed a real, non-empty DAG, and records its size.
fn check_run_output(out_dir: &Path, wall: Duration) -> Result<RunRecord, String> {
    let path = stdout_path(out_dir);
    let stdout_bytes = fs::metadata(&path).map_or(0, |meta| meta.len());
    if stdout_bytes < MIN_OUTPUT_BYTES {
        return Err(format!(
            "uhdiff dag printed only {stdout_bytes} bytes; stderr:\n{}",
            stderr_tail(out_dir)
        ));
    }
    let file =
        fs::File::open(&path).map_err(|err| format!("failed to open {}: {err}", path.display()))?;
    let dag: serde_json::Value = serde_json::from_reader(BufReader::new(file)).map_err(|err| {
        format!(
            "uhdiff dag output is not valid JSON: {err}; stderr:\n{}",
            stderr_tail(out_dir)
        )
    })?;
    let count = |field: &str| {
        dag.get(field)
            .and_then(serde_json::Value::as_array)
            .map_or(0, Vec::len)
    };
    let nodes = count("nodes");
    let edges = count("edges");
    drop(fs::remove_file(&path));
    if nodes == 0 {
        return Err(format!(
            "uhdiff dag printed a DAG with no nodes; stderr:\n{}",
            stderr_tail(out_dir)
        ));
    }
    Ok(RunRecord {
        wall,
        stdout_bytes,
        nodes,
        edges,
    })
}

/// The `uhdiff dag` argument list.
fn dag_args(req: &ProfileRequest<'_>) -> Vec<String> {
    let mut args = vec![
        "dag".to_owned(),
        req.repo.display().to_string(),
        "--json".to_owned(),
    ];
    args.extend(req.uhdiff_args.iter().cloned());
    args
}

/// Profiles one run, returning its wall time and demangled folded stacks.
fn profile_once(
    req: &ProfileRequest<'_>,
    out_dir: &Path,
    run_idx: u32,
) -> Result<(Duration, Folded), String> {
    if cfg!(target_os = "macos") {
        profile_once_sample(req, out_dir, run_idx)
    } else {
        profile_once_perf(req, out_dir, run_idx)
    }
}

/// macOS: spawns `uhdiff`, attaches `/usr/bin/sample`, and folds its call graph.
fn profile_once_sample(
    req: &ProfileRequest<'_>,
    out_dir: &Path,
    run_idx: u32,
) -> Result<(Duration, Folded), String> {
    let raw_path = out_dir.join(format!("raw.sample.{run_idx}.txt"));
    drop(fs::remove_file(&raw_path));

    let start = Instant::now();
    let mut child = spawn_uhdiff(req, out_dir)?;
    let pid = child.id().to_string();
    let spawned_sampler = Command::new("/usr/bin/sample")
        .args([pid.as_str(), "3600", "1", "-mayDie", "-file"])
        .arg(&raw_path)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn();
    let status = child
        .wait()
        .map_err(|err| format!("failed to wait for uhdiff: {err}"))?;
    let wall = start.elapsed();
    let mut sampler =
        spawned_sampler.map_err(|err| format!("failed to run /usr/bin/sample: {err}"))?;
    if !status.success() {
        drop(sampler.kill());
        drop(sampler.wait());
        return Err(format!(
            "uhdiff dag exited with {:?}; stderr:\n{}",
            status.code(),
            stderr_tail(out_dir)
        ));
    }
    wait_or_kill(&mut sampler, "/usr/bin/sample")?;

    let Ok(raw_text) = fs::read_to_string(&raw_path) else {
        drop(writeln!(
            io::stderr(),
            "warning: run {} finished in {}ms before /usr/bin/sample attached; no samples",
            run_idx.saturating_add(1),
            wall.as_millis()
        ));
        return Ok((wall, Folded::new()));
    };
    drop(fs::remove_file(&raw_path));
    Ok((wall, fold_lines(collapse_sample(&raw_text).as_bytes())))
}

/// Linux: runs `uhdiff` under `perf record`, then folds `perf script`.
fn profile_once_perf(
    req: &ProfileRequest<'_>,
    out_dir: &Path,
    run_idx: u32,
) -> Result<(Duration, Folded), String> {
    let data_path = out_dir.join(format!("raw.perf.{run_idx}.data"));
    let (stdout_file, stderr_file) = capture_files(out_dir)?;
    let start = Instant::now();
    let status = Command::new("perf")
        .args(["record", "-F", "999", "-g", "-o"])
        .arg(&data_path)
        .arg("--")
        .arg(req.uhdiff)
        .args(dag_args(req))
        .stdin(Stdio::null())
        .stdout(stdout_file)
        .stderr(stderr_file)
        .status()
        .map_err(|err| format!("failed to run perf record (is perf installed?): {err}"))?;
    let wall = start.elapsed();
    if !status.success() {
        return Err(format!(
            "perf record exited with {:?} (check kernel.perf_event_paranoid); stderr:\n{}",
            status.code(),
            stderr_tail(out_dir)
        ));
    }
    let script = Command::new("perf")
        .arg("script")
        .arg("-i")
        .arg(&data_path)
        .stderr(Stdio::null())
        .output()
        .map_err(|err| format!("failed to run perf script: {err}"))?;
    drop(fs::remove_file(&data_path));
    if !script.status.success() {
        return Err(format!(
            "perf script exited with {:?}",
            script.status.code()
        ));
    }
    let script_text = String::from_utf8_lossy(&script.stdout);
    Ok((wall, fold_lines(collapse_perf(&script_text).as_bytes())))
}

/// Spawns `uhdiff dag` with its stdout and stderr captured to files in `out_dir`.
fn spawn_uhdiff(req: &ProfileRequest<'_>, out_dir: &Path) -> Result<Child, String> {
    let (stdout_file, stderr_file) = capture_files(out_dir)?;
    Command::new(req.uhdiff)
        .args(dag_args(req))
        .stdin(Stdio::null())
        .stdout(stdout_file)
        .stderr(stderr_file)
        .spawn()
        .map_err(|err| format!("failed to execute {}: {err}", req.uhdiff.display()))
}

/// Waits up to [`SAMPLER_GRACE`] for `child`, killing it if it is still running.
fn wait_or_kill(child: &mut Child, what: &str) -> Result<(), String> {
    let deadline = Instant::now().checked_add(SAMPLER_GRACE);
    loop {
        match child.try_wait() {
            Ok(Some(_)) => return Ok(()),
            Ok(None) => {}
            Err(err) => return Err(format!("failed to wait for {what}: {err}")),
        }
        if deadline.is_none_or(|limit| Instant::now() >= limit) {
            drop(child.kill());
            drop(child.wait());
            return Err(format!("{what} did not finish; killed it"));
        }
        thread::sleep(Duration::from_millis(50));
    }
}

/// Collapses macOS `/usr/bin/sample` call-graph output into folded stack lines.
fn collapse_sample(raw: &str) -> String {
    let mut in_graph = false;
    let mut stack: Vec<(usize, String, u64)> = Vec::new();
    let mut out = String::new();

    for line in raw.lines() {
        if !in_graph {
            if line.starts_with("Call graph:") {
                in_graph = true;
            }
            continue;
        }
        if line.is_empty() || line.starts_with("Total number in stack") {
            break;
        }
        let Some((depth, count, frame)) = parse_sample_line(line) else {
            continue;
        };
        while stack
            .last()
            .is_some_and(|&(prev_depth, _, _)| prev_depth >= depth)
        {
            if let Some((_, name, rem)) = stack.pop()
                && rem > 0
            {
                let mut frames: Vec<&str> = stack
                    .iter()
                    .map(|(_, frame_name, _)| frame_name.as_str())
                    .collect();
                frames.push(&name);
                push_line(&mut out, &format!("{} {rem}", frames.join(";")));
            }
        }
        if let Some((_, _, parent_rem)) = stack.last_mut() {
            *parent_rem = parent_rem.saturating_sub(count);
        }
        stack.push((depth, frame, count));
    }
    while let Some((_, name, rem)) = stack.pop() {
        if rem > 0 {
            let mut frames: Vec<&str> = stack
                .iter()
                .map(|(_, frame_name, _)| frame_name.as_str())
                .collect();
            frames.push(&name);
            push_line(&mut out, &format!("{} {rem}", frames.join(";")));
        }
    }
    out
}

/// Parses one indented `/usr/bin/sample` call-graph line into `(depth, count, frame_name)`.
fn parse_sample_line(line: &str) -> Option<(usize, u64, String)> {
    let trimmed_start = line.trim_start_matches([' ', '+', '!', ':', '|']);
    let depth = line.len().saturating_sub(trimmed_start.len());
    let (count_str, raw_rest) = trimmed_start.split_once(' ')?;
    let count = count_str.parse::<u64>().ok()?;
    let rest = raw_rest.trim();
    let frame = rest
        .split("  (")
        .next()
        .unwrap_or(rest)
        .split(" + ")
        .next()
        .unwrap_or(rest)
        .trim();
    if frame.is_empty() {
        return None;
    }
    Some((depth, count, frame.to_owned()))
}

/// Collapses Linux `perf script` output into folded stack lines.
fn collapse_perf(raw: &str) -> String {
    let mut out = String::new();
    let mut frames: Vec<String> = Vec::new();
    let mut in_sample = false;

    let flush = |pending: &mut Vec<String>, dest: &mut String| {
        if !pending.is_empty() {
            pending.reverse();
            push_line(dest, &format!("{} 1", pending.join(";")));
            pending.clear();
        }
    };

    for line in raw.lines() {
        if line.trim().is_empty() {
            flush(&mut frames, &mut out);
            in_sample = false;
            continue;
        }
        if !line.starts_with(['\t', ' ']) {
            flush(&mut frames, &mut out);
            in_sample = true;
            continue;
        }
        if in_sample {
            let mut parts = line.split_whitespace();
            let _addr = parts.next();
            if let Some(sym) = parts.next() {
                let clean = sym.split('+').next().unwrap_or(sym);
                if !clean.is_empty() && clean != "[unknown]" {
                    frames.push(clean.to_owned());
                }
            }
        }
    }
    flush(&mut frames, &mut out);
    out
}

/// Parses folded stack output, demangling and normalizing every frame.
fn fold_lines(collapsed: &[u8]) -> Folded {
    let text = String::from_utf8_lossy(collapsed);
    let mut folded = Folded::new();
    for line in text.lines() {
        let Some((stack, count_text)) = line.rsplit_once(' ') else {
            continue;
        };
        let Ok(count) = count_text.parse::<u64>() else {
            continue;
        };
        let frames: Vec<String> = stack
            .split(';')
            .enumerate()
            .map(|(idx, frame)| clean_frame(idx, frame))
            .collect();
        let slot = folded.entry(frames.join(";")).or_insert(0);
        *slot = slot.saturating_add(count);
    }
    folded
}

/// Demangles one frame (dropping hashes), and names thread roots uniformly so runs merge.
fn clean_frame(idx: usize, raw_frame: &str) -> String {
    let frame = raw_frame.trim();
    if idx == 0 && frame.starts_with("Thread_") {
        return "thread".to_owned();
    }
    let symbol = frame
        .strip_prefix('_')
        .filter(|rest| rest.starts_with("_R"))
        .unwrap_or(frame);
    let demangled = rustc_demangle::try_demangle(symbol)
        .map_or_else(|_| frame.to_owned(), |name| format!("{name:#}"));
    demangled.replace(';', ",")
}

/// Whether `frames` is a pre-`main` dynamic-loader stack (`_dyld_start`, `dyld4::...`): the
/// process sits there while `/usr/bin/sample` attaches, so it measures the sampler, not
/// `uhdiff`.
fn is_startup_stack(frames: &[&str]) -> bool {
    !frames.contains(&"main")
        && frames
            .iter()
            .any(|frame| *frame == "_dyld_start" || frame.starts_with("dyld4::"))
}

/// Whether `frame` is a first-party `uhdiff_*` function.
fn is_uhdiff_frame(frame: &str) -> bool {
    frame.starts_with("uhdiff_") || frame.starts_with("<uhdiff_")
}

/// Builds `summary.txt`: wall times, total samples, top self frames and top inclusive
/// `uhdiff_*` functions.
fn summarize(
    req: &ProfileRequest<'_>,
    checkout: &Checkout,
    records: &[RunRecord],
    folded: &Folded,
) -> String {
    let mut self_counts: BTreeMap<&str, u64> = BTreeMap::new();
    let mut inclusive: BTreeMap<&str, u64> = BTreeMap::new();
    let mut total: u64 = 0;
    let mut startup: u64 = 0;
    for (stack, &count) in folded {
        let frames: Vec<&str> = stack.split(';').collect();
        if is_startup_stack(&frames) {
            startup = startup.saturating_add(count);
            continue;
        }
        total = total.saturating_add(count);
        if let Some(&leaf) = frames.last() {
            let slot = self_counts.entry(leaf).or_insert(0);
            *slot = slot.saturating_add(count);
        }
        let unique: BTreeSet<&str> = frames
            .iter()
            .copied()
            .filter(|frame| is_uhdiff_frame(frame))
            .collect();
        for frame in unique {
            let slot = inclusive.entry(frame).or_insert(0);
            *slot = slot.saturating_add(count);
        }
    }

    let mut out = String::new();
    push_line(&mut out, &format!("=== uhdiff profile: {} ===", req.name));
    push_line(
        &mut out,
        &format!(
            "command: {} {}",
            req.uhdiff.display(),
            dag_args(req).join(" ")
        ),
    );
    push_line(
        &mut out,
        &format!(
            "repo: {} ({} files)",
            checkout.path.display(),
            checkout.files
        ),
    );
    for (idx, record) in records.iter().enumerate() {
        push_line(
            &mut out,
            &format!(
                "run {}: wall {}ms, exit 0, stdout {} bytes, nodes={}, edges={}",
                idx.saturating_add(1),
                record.wall.as_millis(),
                record.stdout_bytes,
                record.nodes,
                record.edges
            ),
        );
    }
    push_line(
        &mut out,
        &format!("total samples: {total} (percentages below are of these)"),
    );
    push_line(
        &mut out,
        &format!(
            "excluded startup samples: {startup} (pre-`main` dyld frames while the sampler attached)"
        ),
    );
    write_table(&mut out, "self time", &self_counts, total);
    write_table(
        &mut out,
        "inclusive time, uhdiff_* functions",
        &inclusive,
        total,
    );
    out
}

/// Appends the top [`TOP_FRAMES`] entries of `counts` (by count, then name) to `out`.
fn write_table(out: &mut String, title: &str, counts: &BTreeMap<&str, u64>, total: u64) {
    let mut rows: Vec<(&str, u64)> = counts.iter().map(|(&name, &count)| (name, count)).collect();
    rows.sort_by(|left, right| right.1.cmp(&left.1).then_with(|| left.0.cmp(right.0)));
    push_line(out, &format!("\n--- top {TOP_FRAMES} by {title} ---"));
    push_line(out, &format!("{:>9} {:>8}  frame", "samples", "percent"));
    for (name, count) in rows.into_iter().take(TOP_FRAMES) {
        push_line(
            out,
            &format!("{count:>9} {:>8}  {name}", format_pct(count, total)),
        );
    }
}

/// Appends `line` and a newline to `out`.
fn push_line(out: &mut String, line: &str) {
    out.push_str(line);
    out.push('\n');
}

/// Formats `part / total` as a percentage with two decimals, without floating point.
#[expect(
    clippy::integer_division,
    clippy::integer_division_remainder_used,
    reason = "exact decimal percentage formatting from integer sample counts"
)]
fn format_pct(part: u64, total: u64) -> String {
    let basis = u128::from(part)
        .saturating_mul(10_000)
        .checked_div(u128::from(total))
        .unwrap_or(0);
    format!("{}.{:02}%", basis / 100, basis % 100)
}

#[cfg(test)]
mod tests {
    use super::{clean_frame, fold_lines, format_pct};

    #[test]
    fn demangles_v0_and_names_threads() {
        assert_eq!(clean_frame(0, "Thread_123   DispatchQueue_1"), "thread");
        assert_eq!(
            clean_frame(1, "_RNvCs1234_7mycrate3foo"),
            "mycrate::foo",
            "v0 symbols lose their crate hash"
        );
        assert_eq!(clean_frame(1, "__RNvCs1234_7mycrate3foo"), "mycrate::foo");
        assert_eq!(clean_frame(1, "write"), "write");
    }

    #[test]
    fn folds_and_merges_lines() {
        let folded = fold_lines(b"Thread_1;a;b 3\nThread_2;a;b 4\nbad line\n");
        assert_eq!(folded.get("thread;a;b"), Some(&7));
        assert_eq!(folded.len(), 1);
    }

    #[test]
    fn formats_percentages() {
        assert_eq!(format_pct(1, 3), "33.33%");
        assert_eq!(format_pct(5, 0), "0.00%");
        assert_eq!(format_pct(10, 10), "100.00%");
    }
}
