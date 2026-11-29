//! Shared test harness helpers for synthetic end-to-end regression tests.

use core::sync::atomic::{AtomicU64, Ordering};
use std::{env, fs, process};

use uhdiff_hir::edge::Confidence;
use uhdiff_hir::language::Registry;
use uhdiff_pipeline::pipeline::{self, BoundaryMode, DagLayer, DagOptions};
use uhdiff_report::Dag;

/// Monotonic counter to give each synthetic test a unique temporary workspace directory.
static NEXT_ID: AtomicU64 = AtomicU64::new(0);

/// Writes `files` into an isolated temp directory, builds a call DAG with `registry`, and cleans up.
///
/// # Panics
///
/// Panics if writing the temporary workspace or building the DAG fails.
#[must_use]
pub fn build_calls_dag(test_name: &str, registry: &Registry, files: &[(&str, &str)]) -> Dag {
    build_layer_dag(test_name, registry, files, DagLayer::Calls)
}

/// Writes `files` into an isolated temp directory, builds a type DAG with `registry`, and cleans up.
///
/// # Panics
///
/// Panics if writing the temporary workspace or building the DAG fails.
#[must_use]
pub fn build_types_dag(test_name: &str, registry: &Registry, files: &[(&str, &str)]) -> Dag {
    build_layer_dag(test_name, registry, files, DagLayer::Types)
}

/// Writes `files` into an isolated temp directory, builds a DAG for `layer`, and cleans up.
#[expect(clippy::expect_used, reason = "test harness helper")]
fn build_layer_dag(
    test_name: &str,
    registry: &Registry,
    files: &[(&str, &str)],
    layer: DagLayer,
) -> Dag {
    let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("uhdiff_synth_{test_name}_{}_{seq}", process::id()));
    drop(fs::remove_dir_all(&dir));
    fs::create_dir_all(&dir).expect("create synthetic workspace dir");
    for (rel_path, content) in files {
        let full = dir.join(rel_path);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).expect("create synthetic parent dir");
        }
        fs::write(&full, content).expect("write synthetic source file");
    }
    let mut opts = DagOptions::new(false);
    opts.layer = layer;
    opts.boundaries = BoundaryMode::All;
    let result = pipeline::build_dag(&dir, registry, &opts);
    drop(fs::remove_dir_all(&dir));
    result.expect("build synthetic dag")
}

/// Returns `true` if `id` matches `suffix` (either exact or `::suffix` / `/suffix`).
fn id_matches(id: &str, suffix: &str) -> bool {
    id == suffix
        || id.strip_suffix(suffix).is_some_and(|prefix| {
            prefix.is_empty() || prefix.ends_with('/') || prefix.ends_with("::")
        })
}

/// Asserts that `dag` contains at least one edge from `from` to `to` (any confidence).
///
/// # Panics
///
/// Panics if no matching edge is found in `dag`.
pub fn assert_edge(dag: &Dag, from: &str, to: &str) {
    let found = dag
        .edges
        .iter()
        .any(|edge| id_matches(&edge.from, from) && id_matches(&edge.to, to));
    assert!(
        found,
        "expected edge `{from} -> {to}` not found.\nActual edges:\n{}",
        format_edges(dag)
    );
}

/// Asserts that `dag` contains NO certain edge from `from` to `to`.
///
/// # Panics
///
/// Panics if a matching certain edge is found in `dag`.
pub fn assert_no_certain_edge(dag: &Dag, from: &str, to: &str) {
    let found = dag.edges.iter().any(|edge| {
        edge.confidence == Confidence::Certain
            && id_matches(&edge.from, from)
            && id_matches(&edge.to, to)
    });
    assert!(
        !found,
        "unexpected certain edge `{from} -> {to}` found.\nActual edges:\n{}",
        format_edges(dag)
    );
}

/// Formats `dag.edges` concisely for assertion failure diagnostics.
fn format_edges(dag: &Dag) -> String {
    dag.edges
        .iter()
        .map(|edge| format!("  {:?}: {} -> {}", edge.confidence, edge.from, edge.to))
        .collect::<Vec<_>>()
        .join("\n")
}
