//! Custom Bazel test runner for validating `uhdiff` DAG snapshots, structural invariants,
//! optional side-by-side parity against a reference CLI binary, timed benchmarks,
//! CPU profiles (`--profile`), and hand-curated golden-edge checks (`--golden`).

extern crate alloc;

mod golden;
mod profile;

use alloc::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::io::{self, Write as _};
use std::path::{Path, PathBuf};
use std::process::{self, Command, ExitCode};
use std::time::Instant;

use clap::Parser;
use serde_json::Value;

/// CLI arguments for `uhdiff-snapshot-runner`.
#[derive(Debug, Parser)]
#[command(name = "uhdiff-snapshot-runner")]
struct Cli {
    /// Path to the compiled `uhdiff` binary.
    #[arg(long)]
    uhdiff: PathBuf,
    /// Hermetic `.tar` archive of a pinned git repository (unpacked into a temp dir).
    #[arg(long)]
    repo_tar: Option<PathBuf>,
    /// Existing local repository directory (alternative to `--repo-tar`).
    #[arg(long)]
    repo_dir: Option<PathBuf>,
    /// Path to the local golden JSON snapshot file (optional when gitignored on a fresh checkout).
    #[arg(long)]
    snapshot: Option<PathBuf>,
    /// Workspace-relative path of the snapshot file (used by `--update` under `bazel run`).
    #[arg(long)]
    snapshot_workspace_rel: Option<PathBuf>,
    /// Regenerate the checked-in snapshot file instead of comparing against it.
    #[arg(long)]
    update: bool,
    /// Run in performance benchmark mode for `<N>` timed iterations (after 1 warmup run).
    #[arg(long)]
    bench_runs: Option<u32>,
    /// Optional path to a reference CLI binary for side-by-side parity/perf reporting.
    #[arg(long)]
    compare_bin: Option<PathBuf>,
    /// Profile one `uhdiff dag` run with the platform sampler and write
    /// `profiles/<profile-name>/{stacks.out,summary.txt}`.
    #[arg(long)]
    profile: bool,
    /// Name of the profile output directory under `profiles/`.
    #[arg(long, default_value = "uhdiff")]
    profile_name: String,
    /// Number of profiled runs whose samples are summed (`--profile` only).
    #[arg(long, default_value_t = 1)]
    profile_runs: u32,
    /// Check the hand-curated golden edges in this `goldens/<repo>.edges` file (runs
    /// `uhdiff dag --layer <layer>` once per layer the file names) instead of a snapshot.
    #[arg(long)]
    golden: Option<PathBuf>,
    /// Extra arguments forwarded to `uhdiff dag` (after `--`).
    #[arg(last = true)]
    uhdiff_args: Vec<String>,
}

fn main() -> ExitCode {
    let cli = match parse_cli() {
        Ok(parsed) => parsed,
        Err(err) => {
            drop(writeln!(io::stderr(), "uhdiff-snapshot-runner: {err}"));
            return ExitCode::FAILURE;
        }
    };
    match run(&cli) {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            drop(writeln!(io::stderr(), "uhdiff-snapshot-runner: {err}"));
            ExitCode::FAILURE
        }
    }
}

/// Parses CLI arguments, merging Bazel `ctx.actions.args()` multiline param file
/// (via `UHDIFF_RUNNER_PARAMS`) with any runtime arguments passed to `bazel run`.
fn parse_cli() -> Result<Cli, String> {
    let runtime_args: Vec<String> = env::args().collect();
    let Some(params_path) = env::var_os("UHDIFF_RUNNER_PARAMS") else {
        return Ok(Cli::parse_from(runtime_args));
    };

    let content = fs::read_to_string(&params_path)
        .map_err(|err| format!("failed to read UHDIFF_RUNNER_PARAMS: {err}"))?;
    let mut merged: Vec<String> = Vec::new();
    if let Some(prog) = runtime_args.first() {
        merged.push(prog.clone());
    } else {
        merged.push("uhdiff-snapshot-runner".to_owned());
    }

    let param_lines: Vec<String> = content
        .lines()
        .filter(|line| !line.is_empty())
        .map(str::to_owned)
        .collect();
    let extra_runtime: &[String] = runtime_args.get(1..).unwrap_or(&[]);

    if let Some(sep_idx) = param_lines.iter().position(|item| item == "--") {
        if let Some(before) = param_lines.get(..sep_idx) {
            merged.extend_from_slice(before);
        }
        merged.extend_from_slice(extra_runtime);
        if let Some(after) = param_lines.get(sep_idx..) {
            merged.extend_from_slice(after);
        }
    } else {
        merged.extend(param_lines);
        merged.extend_from_slice(extra_runtime);
    }

    Ok(Cli::parse_from(merged))
}

/// Executes the snapshot runner workflow: unpack -> run uhdiff -> validate -> update or compare.
fn run(args: &Cli) -> Result<(), String> {
    let (repo_path, cleanup_dir) = prepare_repo(args)?;
    let result = run_against_repo(args, &repo_path);
    if let Some(dir) = cleanup_dir {
        drop(fs::remove_dir_all(dir));
    }
    result
}

/// Runs `uh dag`, validates invariants, optionally benchmarks or compares with a reference CLI,
/// and updates or verifies the snapshot.
fn run_against_repo(args: &Cli, repo_path: &Path) -> Result<(), String> {
    if args.profile {
        return profile::run_profile(&profile::ProfileRequest {
            uhdiff: &args.uhdiff,
            repo: repo_path,
            uhdiff_args: &args.uhdiff_args,
            name: &args.profile_name,
            runs: args.profile_runs,
        });
    }
    if let Some(runs) = args.bench_runs {
        return run_benchmark(args, repo_path, runs.max(1));
    }
    if let Some(goldens) = args.golden.as_deref() {
        return run_golden(args, repo_path, goldens);
    }

    let output = Command::new(&args.uhdiff)
        .arg("dag")
        .arg(repo_path)
        .arg("--pretty-json")
        .args(&args.uhdiff_args)
        .output()
        .map_err(|err| format!("failed to execute {}: {err}", args.uhdiff.display()))?;

    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!(
            "uhdiff dag exited with {:?}:\n{stderr}",
            output.status.code()
        ));
    }

    let raw_json = String::from_utf8(output.stdout)
        .map_err(|err| format!("uhdiff output is not valid UTF-8: {err}"))?;
    let actual: Value = serde_json::from_str(&raw_json)
        .map_err(|err| format!("uhdiff output is not valid JSON: {err}"))?;

    validate_dag_invariants(&actual, &args.uhdiff_args)?;

    if let Some(ref_bin) = args.compare_bin.as_deref() {
        compare_with_ref(ref_bin, repo_path, &args.uhdiff_args, &actual)?;
    }

    if args.update {
        let target = resolve_update_target(args)?;
        if let Some(parent) = target.parent() {
            fs::create_dir_all(parent)
                .map_err(|err| format!("failed to create {}: {err}", parent.display()))?;
        }
        let formatted = serde_json::to_string_pretty(&actual)
            .map_err(|err| format!("failed to format JSON: {err}"))?;
        fs::write(&target, format!("{formatted}\n"))
            .map_err(|err| format!("failed to write {}: {err}", target.display()))?;
        let summary = summarize_dag(&actual);
        drop(writeln!(
            io::stdout(),
            "Updated snapshot {}: {summary}",
            target.display()
        ));
        return Ok(());
    }

    let Some(snapshot_path) = args.snapshot.as_ref() else {
        let summary = summarize_dag(&actual);
        drop(writeln!(
            io::stdout(),
            "Validated DAG invariants (no local snapshot file present): {summary}"
        ));
        return Ok(());
    };

    let expected_raw = fs::read_to_string(snapshot_path)
        .map_err(|err| format!("failed to read snapshot {}: {err}", snapshot_path.display()))?;
    let expected: Value = serde_json::from_str(&expected_raw).map_err(|err| {
        format!(
            "snapshot {} is not valid JSON: {err}",
            snapshot_path.display()
        )
    })?;

    if actual != expected {
        let report = diff_dags(&expected, &actual);
        return Err(format!(
            "snapshot mismatch against {}:\n{report}\nRun the corresponding `*_update` target via `bazel run` to update the snapshot.",
            snapshot_path.display()
        ));
    }

    Ok(())
}

/// Checks every directive of the `goldens` file, one `uhdiff dag` run per layer it names,
/// and fails listing every directive that does not hold.
fn run_golden(args: &Cli, repo_path: &Path, goldens: &Path) -> Result<(), String> {
    let name = goldens.display().to_string();
    let src = fs::read_to_string(goldens)
        .map_err(|err| format!("failed to read goldens {name}: {err}"))?;
    let directives = golden::parse(&name, &src)?;
    let layers: BTreeSet<golden::Layer> = directives.iter().map(golden::Directive::layer).collect();
    let mut failures = Vec::new();
    for layer in layers {
        let output = Command::new(&args.uhdiff)
            .arg("dag")
            .arg(repo_path)
            .arg("--json")
            .args(["--layer", layer.as_str()])
            .args(&args.uhdiff_args)
            .output()
            .map_err(|err| format!("failed to execute {}: {err}", args.uhdiff.display()))?;
        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            return Err(format!(
                "uhdiff dag --layer {} exited with {:?}:\n{stderr}",
                layer.as_str(),
                output.status.code()
            ));
        }
        let dag: Value = serde_json::from_slice(&output.stdout)
            .map_err(|err| format!("uhdiff output is not valid JSON: {err}"))?;
        let index = golden::EdgeIndex::from_dag(&dag);
        let selected: Vec<&golden::Directive> = directives
            .iter()
            .filter(|directive| directive.layer() == layer)
            .collect();
        failures.extend(golden::check(&name, &selected, &index));
    }
    if failures.is_empty() {
        drop(writeln!(
            io::stdout(),
            "{name}: all {} golden edges hold",
            directives.len()
        ));
        return Ok(());
    }
    Err(format!(
        "{} of {} golden edges in {name} failed:\n{}\n\nIf a change is intended, verify it against the source and edit {name}.",
        failures.len(),
        directives.len(),
        failures.join("\n")
    ))
}

/// Unpacks `--repo-tar` into a temporary directory or returns `--repo-dir` directly.
fn prepare_repo(args: &Cli) -> Result<(PathBuf, Option<PathBuf>), String> {
    if let Some(dir) = args.repo_dir.as_ref() {
        return Ok((dir.clone(), None));
    }
    let tar_path = args
        .repo_tar
        .as_ref()
        .ok_or_else(|| "either --repo-tar or --repo-dir must be provided".to_owned())?;

    let base_tmp = env::var_os("TEST_TMPDIR").map_or_else(env::temp_dir, PathBuf::from);
    let unpack_dir = base_tmp.join(format!("uhdiff_snap_repo_{}", process::id()));
    if unpack_dir.exists() {
        drop(fs::remove_dir_all(&unpack_dir));
    }
    fs::create_dir_all(&unpack_dir)
        .map_err(|err| format!("failed to create {}: {err}", unpack_dir.display()))?;

    let status = Command::new("tar")
        .arg("-xf")
        .arg(tar_path)
        .arg("-C")
        .arg(&unpack_dir)
        .status()
        .map_err(|err| format!("failed to run tar: {err}"))?;
    if !status.success() {
        return Err(format!(
            "tar -xf {} failed with {:?}",
            tar_path.display(),
            status.code()
        ));
    }

    Ok((unpack_dir.clone(), Some(unpack_dir)))
}

/// Resolves the destination path for `--update` (using `$BUILD_WORKSPACE_DIRECTORY` under `bazel run`).
fn resolve_update_target(args: &Cli) -> Result<PathBuf, String> {
    if let (Some(ws_root), Some(rel)) = (
        env::var_os("BUILD_WORKSPACE_DIRECTORY"),
        args.snapshot_workspace_rel.as_ref(),
    ) {
        return Ok(PathBuf::from(ws_root).join(rel));
    }
    args.snapshot
        .clone()
        .or_else(|| args.snapshot_workspace_rel.clone())
        .ok_or_else(|| "no snapshot path provided for --update".to_owned())
}

/// Validates core DAG, layering, and boundary invariants on a parsed JSON `Dag`.
fn validate_dag_invariants(dag: &Value, uhdiff_args: &[String]) -> Result<(), String> {
    let nodes = dag
        .get("nodes")
        .and_then(Value::as_array)
        .ok_or_else(|| "DAG JSON missing `nodes` array".to_owned())?;
    let edges = dag
        .get("edges")
        .and_then(Value::as_array)
        .ok_or_else(|| "DAG JSON missing `edges` array".to_owned())?;
    let externals = dag
        .get("external_boundaries")
        .and_then(Value::as_array)
        .ok_or_else(|| "DAG JSON missing `external_boundaries` array".to_owned())?;

    let mut node_layers: BTreeMap<&str, u64> = BTreeMap::new();
    for node in nodes {
        let id = node
            .get("id")
            .and_then(Value::as_str)
            .ok_or_else(|| "node missing string `id`".to_owned())?;
        let layer = node
            .get("topo_layer")
            .and_then(Value::as_u64)
            .ok_or_else(|| format!("node `{id}` missing numeric `topo_layer`"))?;
        let _: Option<u64> = node_layers.insert(id, layer);
    }

    let ext_ids: BTreeSet<&str> = externals
        .iter()
        .filter_map(|ext| ext.get("id").and_then(Value::as_str))
        .collect();

    let is_types_only = flag_value(uhdiff_args, "--layer") == Some("types");
    let is_boundaries_none = flag_value(uhdiff_args, "--boundaries") == Some("none");
    let exclude_tests = uhdiff_args.iter().any(|arg| arg == "--exclude-tests");
    let has_bridges = uhdiff_args.iter().any(|arg| arg == "--bridges");

    if is_boundaries_none && !externals.is_empty() {
        return Err(format!(
            "--boundaries none expected 0 external_boundaries, got {}",
            externals.len()
        ));
    }
    if exclude_tests {
        for node in nodes {
            if node.get("is_test").and_then(Value::as_bool) == Some(true) {
                let id = node
                    .get("id")
                    .and_then(Value::as_str)
                    .unwrap_or("<unknown>");
                return Err(format!("--exclude-tests leaked test node `{id}`"));
            }
        }
    }
    if has_bridges {
        for node in nodes {
            if node.get("changed").and_then(Value::as_bool) != Some(true) {
                let id = node
                    .get("id")
                    .and_then(Value::as_str)
                    .unwrap_or("<unknown>");
                return Err(format!("--bridges retained unchanged node `{id}`"));
            }
        }
    }

    validate_edges(edges, &node_layers, &ext_ids, is_types_only)?;

    if let Some(stats_edges) = dag
        .get("stats")
        .and_then(|stats| stats.get("edges"))
        .and_then(Value::as_u64)
        && usize::try_from(stats_edges).ok() != Some(edges.len())
    {
        return Err(format!(
            "stats.edges ({stats_edges}) != edges.len() ({})",
            edges.len()
        ));
    }

    if let Some(companion) = dag.get("companion_types_dag")
        && !companion.is_null()
    {
        let companion_args = vec!["--layer".to_owned(), "types".to_owned()];
        validate_dag_invariants(companion, &companion_args)?;
    }

    Ok(())
}

/// Validates edge endpoint existence, acyclicity (`from.layer > to.layer`), and layer isolation.
fn validate_edges(
    edges: &[Value],
    node_layers: &BTreeMap<&str, u64>,
    ext_ids: &BTreeSet<&str>,
    is_types_only: bool,
) -> Result<(), String> {
    for edge in edges {
        let from = edge
            .get("from")
            .and_then(Value::as_str)
            .ok_or_else(|| "edge missing `from`".to_owned())?;
        let to = edge
            .get("to")
            .and_then(Value::as_str)
            .ok_or_else(|| "edge missing `to`".to_owned())?;
        let dispatch = edge.get("dispatch").and_then(Value::as_str).unwrap_or("");

        if !node_layers.contains_key(from) {
            return Err(format!("edge `from` endpoint `{from}` not found in nodes"));
        }
        if !node_layers.contains_key(to) && !ext_ids.contains(to) {
            return Err(format!(
                "edge `to` endpoint `{to}` not found in nodes or external_boundaries"
            ));
        }

        // A statically bound call closing a cycle with override edges (`Sub.m` calling
        // `super.m()`) need not point down a layer.
        if dispatch != "non_virtual"
            && let (Some(&from_layer), Some(&to_layer)) =
                (node_layers.get(from), node_layers.get(to))
            && from_layer <= to_layer
        {
            return Err(format!(
                "topological invariant violated on edge `{from}` ({from_layer}) -> `{to}` ({to_layer})"
            ));
        }

        if is_types_only
            && matches!(
                dispatch,
                "direct" | "dynamic_dispatch" | "non_virtual" | "override" | "bridge"
            )
        {
            return Err(format!(
                "call-layer dispatch `{dispatch}` leaked into --layer types on `{from}` -> `{to}`"
            ));
        }
    }
    Ok(())
}

/// Returns the value following a `--flag <value>` pair in `args`.
fn flag_value<'arg>(args: &'arg [String], flag: &str) -> Option<&'arg str> {
    let mut iter = args.iter();
    while let Some(item) = iter.next() {
        if item == flag {
            return iter.next().map(String::as_str);
        }
        if let Some(rest) = item.strip_prefix(flag)
            && let Some(val) = rest.strip_prefix('=')
        {
            return Some(val);
        }
    }
    None
}

/// Builds standard `dag <repo> --json ...` CLI arguments.
fn build_uhdiff_args(repo_path: &Path, extra_args: &[String]) -> Vec<String> {
    let mut cmd_args: Vec<String> = vec![
        "dag".to_owned(),
        repo_path.display().to_string(),
        "--json".to_owned(),
    ];
    cmd_args.extend(extra_args.iter().cloned());
    cmd_args
}

/// Runs a multi-iteration wall-clock benchmark for `uhdiff` (and optionally a reference binary).
fn run_benchmark(args: &Cli, repo_path: &Path, runs: u32) -> Result<(), String> {
    let uhdiff_cmd_args = build_uhdiff_args(repo_path, &args.uhdiff_args);

    let uhdiff_times = measure_command(&args.uhdiff, &uhdiff_cmd_args, None, runs)?;
    print_timing_row("uhdiff", &uhdiff_times);

    if let Some(ref_bin) = args.compare_bin.as_deref() {
        let ref_times = measure_command(ref_bin, &uhdiff_cmd_args, None, runs)?;
        print_timing_row("reference", &ref_times);
    }

    Ok(())
}

/// Runs 1 warmup + `runs` timed executions of `bin` and returns sorted durations in microseconds.
fn measure_command(
    bin: &Path,
    cmd_args: &[String],
    home_override: Option<&Path>,
    runs: u32,
) -> Result<Vec<u128>, String> {
    let run_once = || -> Result<u128, String> {
        let mut cmd = Command::new(bin);
        let _args = cmd.args(cmd_args);
        if let Some(home) = home_override {
            let _env = cmd.env("HOME", home);
        }
        let start = Instant::now();
        let output = cmd
            .output()
            .map_err(|err| format!("failed to execute {}: {err}", bin.display()))?;
        let elapsed_us = start.elapsed().as_micros();
        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            return Err(format!(
                "{} failed ({:?}): {stderr}",
                bin.display(),
                output.status.code()
            ));
        }
        Ok(elapsed_us)
    };

    // Warmup run (OS page cache).
    let _warmup = run_once()?;

    let mut times = Vec::with_capacity(usize::try_from(runs).unwrap_or(1));
    for _ in 0..runs {
        times.push(run_once()?);
    }
    times.sort_unstable();
    Ok(times)
}

/// Prints min / median / max wall-clock timing for a benchmarked binary.
fn print_timing_row(label: &str, sorted_us: &[u128]) {
    let min_us = sorted_us.first().copied().unwrap_or(0);
    let mid = sorted_us.len() >> 1_u32;
    let med_us = sorted_us.get(mid).copied().unwrap_or(min_us);
    let max_us = sorted_us.last().copied().unwrap_or(med_us);
    drop(writeln!(
        io::stdout(),
        "  {label:<8} min={}  median={}  max={}  (runs={})",
        format_us(min_us),
        format_us(med_us),
        format_us(max_us),
        sorted_us.len()
    ));
}

/// Formats microseconds as `X.XXms` without floating-point arithmetic.
#[expect(
    clippy::integer_division,
    clippy::integer_division_remainder_used,
    reason = "exact decimal millisecond formatting from integer microseconds"
)]
fn format_us(micros: u128) -> String {
    let whole_ms = micros / 1_000;
    let frac_hundredths = (micros % 1_000) / 10;
    format!("{whole_ms:>4}.{frac_hundredths:02}ms")
}

/// Runs a reference CLI binary with the same flags and prints a side-by-side parity summary.
fn compare_with_ref(
    ref_bin: &Path,
    repo_path: &Path,
    uhdiff_args: &[String],
    uhdiff_dag: &Value,
) -> Result<(), String> {
    let ref_args = build_uhdiff_args(repo_path, uhdiff_args);
    let output = Command::new(ref_bin)
        .args(&ref_args)
        .output()
        .map_err(|err| format!("failed to execute {}: {err}", ref_bin.display()))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!("reference dag failed:\n{stderr}"));
    }

    let ref_dag: Value = serde_json::from_slice(&output.stdout)
        .map_err(|err| format!("reference dag output is not valid JSON: {err}"))?;

    drop(writeln!(
        io::stdout(),
        "=== Parity Comparison (uhdiff vs reference) ===\n  uhdiff:    {}\n  reference: {}",
        summarize_dag(uhdiff_dag),
        summarize_dag(&ref_dag)
    ));
    Ok(())
}

/// Produces a concise one-line summary of a DAG JSON value.
fn summarize_dag(dag: &Value) -> String {
    let nodes = dag
        .get("nodes")
        .and_then(Value::as_array)
        .map_or(0, Vec::len);
    let edges = dag
        .get("edges")
        .and_then(Value::as_array)
        .map_or(0, Vec::len);
    let exts = dag
        .get("external_boundaries")
        .and_then(Value::as_array)
        .map_or(0, Vec::len);
    let unres = dag
        .get("unresolved_internal")
        .and_then(Value::as_array)
        .map_or(0, Vec::len);
    format!("nodes={nodes}, edges={edges}, external_boundaries={exts}, unresolved={unres}")
}

/// Produces a concise structural diff between `expected` and `actual` DAG JSON values.
fn diff_dags(expected: &Value, actual: &Value) -> String {
    let exp_nodes = collect_ids(expected, "nodes");
    let act_nodes = collect_ids(actual, "nodes");
    let exp_edges = collect_edges(expected);
    let act_edges = collect_edges(actual);

    let mut lines = vec![
        format!("  expected: {}", summarize_dag(expected)),
        format!("  actual:   {}", summarize_dag(actual)),
    ];

    for missing in exp_nodes.difference(&act_nodes).take(10) {
        lines.push(format!("  - node: {missing}"));
    }
    for added in act_nodes.difference(&exp_nodes).take(10) {
        lines.push(format!("  + node: {added}"));
    }
    for missing in exp_edges.difference(&act_edges).take(10) {
        lines.push(format!("  - edge: {missing}"));
    }
    for added in act_edges.difference(&exp_edges).take(10) {
        lines.push(format!("  + edge: {added}"));
    }

    lines.join("\n")
}

/// Collects sorted `id` strings from a named JSON array field.
fn collect_ids(dag: &Value, field: &str) -> BTreeSet<String> {
    dag.get(field)
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(|item| item.get("id").and_then(Value::as_str).map(str::to_owned))
        .collect()
}

/// Collects sorted `"from --dispatch--> to"` edge descriptions.
fn collect_edges(dag: &Value) -> BTreeSet<String> {
    dag.get("edges")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(|edge| {
            let from = edge.get("from").and_then(Value::as_str)?;
            let to = edge.get("to").and_then(Value::as_str)?;
            let dispatch = edge.get("dispatch").and_then(Value::as_str).unwrap_or("");
            Some(format!("{from} --{dispatch}--> {to}"))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::{flag_value, validate_dag_invariants};

    #[test]
    fn validates_well_formed_dag_and_catches_topo_violation() {
        let good = json!({
            "nodes": [
                {"id": "a", "topo_layer": 1_u32, "is_test": false, "changed": true},
                {"id": "b", "topo_layer": 0_u32, "is_test": false, "changed": true}
            ],
            "edges": [
                {"from": "a", "to": "b", "dispatch": "direct"}
            ],
            "external_boundaries": [],
            "stats": {"edges": 1_u32}
        });
        validate_dag_invariants(&good, &[]).expect("valid DAG must pass");

        let bad = json!({
            "nodes": [
                {"id": "a", "topo_layer": 0_u32},
                {"id": "b", "topo_layer": 1_u32}
            ],
            "edges": [
                {"from": "a", "to": "b", "dispatch": "direct"}
            ],
            "external_boundaries": [],
            "stats": {"edges": 1_u32}
        });
        assert!(
            validate_dag_invariants(&bad, &[]).is_err(),
            "topo inversion must fail"
        );
    }

    #[test]
    fn parses_flag_values() {
        let args = vec![
            "--layer".to_owned(),
            "types".to_owned(),
            "--boundaries=none".to_owned(),
        ];
        assert_eq!(flag_value(&args, "--layer"), Some("types"));
        assert_eq!(flag_value(&args, "--boundaries"), Some("none"));
    }
}
