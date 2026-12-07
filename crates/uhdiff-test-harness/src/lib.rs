//! Shared test harness helpers for synthetic end-to-end regression tests.

#![expect(
    clippy::pub_use,
    reason = "language crates' tests depend only on the harness; `assert_suppressed`, \
              `audit_dir` and `assert_unresolved_reason` callers need the resolver's audit \
              types and reason strings"
)]

use core::sync::atomic::{AtomicU64, Ordering};
use std::path::Path;
use std::{env, fs, io, process};

use uhdiff_hir::edge::Confidence;
pub use uhdiff_hir::edge::{ExternalKind, PossibleReason};
use uhdiff_hir::language::Registry;
use uhdiff_index::Workspace;
use uhdiff_pipeline::pipeline::{self, BoundaryMode, DagLayer, DagOptions, DiffInput};
use uhdiff_report::{Dag, DagNode};
pub use uhdiff_resolve::calls::{
    BUILTIN_NAME_UNTYPED_RECEIVER, CallAudit, Suppression, UNKNOWN_RECEIVER_TYPE,
    audit_call_outcomes,
};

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

/// Like [`build_calls_dag`], with test code (test files, `#[test]` functions) kept in the
/// DAG (`--tests`).
///
/// # Panics
///
/// Panics if writing the temporary workspace or building the DAG fails.
#[must_use]
pub fn build_calls_dag_with_tests(
    test_name: &str,
    registry: &Registry,
    files: &[(&str, &str)],
) -> Dag {
    let mut opts = DagOptions::new(true);
    opts.layer = DagLayer::Calls;
    opts.boundaries = BoundaryMode::All;
    build_dag_with_options(test_name, registry, files, &opts)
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

/// Writes `files` into an isolated temp directory, builds a call DAG in diff mode from the
/// unified diff `patch` (`--diff`), optionally sliced with `--bridges`, and cleans up.
///
/// # Panics
///
/// Panics if writing the temporary workspace or building the DAG fails.
#[must_use]
pub fn build_calls_dag_with_diff(
    test_name: &str,
    registry: &Registry,
    files: &[(&str, &str)],
    patch: &str,
    bridges: bool,
) -> Dag {
    let mut opts = DagOptions::new(false);
    opts.layer = DagLayer::Calls;
    opts.boundaries = BoundaryMode::All;
    opts.diff = Some(DiffInput::Patch(patch.to_owned()));
    opts.bridges = bridges;
    build_dag_with_options(test_name, registry, files, &opts)
}

/// Ids of the nodes of `dag` marked `changed`, sorted.
#[must_use]
pub fn changed_ids(dag: &Dag) -> Vec<String> {
    let mut ids: Vec<String> = dag
        .nodes
        .iter()
        .filter(|node| node.changed)
        .map(|node| node.id.clone())
        .collect();
    ids.sort();
    ids
}

/// Returns the node of `dag` whose id is or ends with `id` (see [`assert_edge`]).
///
/// # Panics
///
/// Panics if no node matches.
#[must_use]
#[expect(
    clippy::panic,
    reason = "test harness assertion: a missing node fails the calling test with the node list"
)]
pub fn node<'dag>(dag: &'dag Dag, id: &str) -> &'dag DagNode {
    dag.nodes
        .iter()
        .find(|node| id_matches(&node.id, id))
        .unwrap_or_else(|| {
            panic!(
                "expected node `{id}` not found.\nNodes: {:?}",
                dag.nodes.iter().map(|node| &node.id).collect::<Vec<_>>()
            )
        })
}

/// Writes `files` into an isolated temp directory, builds a DAG for `layer`, and cleans up.
fn build_layer_dag(
    test_name: &str,
    registry: &Registry,
    files: &[(&str, &str)],
    layer: DagLayer,
) -> Dag {
    let mut opts = DagOptions::new(false);
    opts.layer = layer;
    opts.boundaries = BoundaryMode::All;
    build_dag_with_options(test_name, registry, files, &opts)
}

/// Writes `files` into an isolated temp directory, builds a DAG with `opts`, and cleans up.
#[expect(clippy::expect_used, reason = "test harness helper")]
fn build_dag_with_options(
    test_name: &str,
    registry: &Registry,
    files: &[(&str, &str)],
    opts: &DagOptions,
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
    let result = pipeline::build_dag(&dir, registry, opts);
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

/// Asserts that `dag` has an edge `from -> to` (in `edges` or `intra_scc_edges`) whose
/// confidence is `confidence`.
///
/// # Panics
///
/// Panics if no such edge is found.
pub fn assert_edge_confidence(dag: &Dag, from: &str, to: &str, confidence: Confidence) {
    let found = dag.edges.iter().chain(&dag.intra_scc_edges).any(|edge| {
        edge.confidence == confidence && id_matches(&edge.from, from) && id_matches(&edge.to, to)
    });
    assert!(
        found,
        "expected {confidence:?} edge `{from} -> {to}` not found.\nActual edges:\n{}",
        format_edges(dag)
    );
}

/// Asserts that `dag` has no edge `from -> to` at any confidence, in `edges` or
/// `intra_scc_edges`.
///
/// # Panics
///
/// Panics if a matching edge is found.
pub fn assert_no_edge_any_confidence(dag: &Dag, from: &str, to: &str) {
    let found = dag
        .edges
        .iter()
        .chain(&dag.intra_scc_edges)
        .any(|edge| id_matches(&edge.from, from) && id_matches(&edge.to, to));
    assert!(
        !found,
        "unexpected edge `{from} -> {to}` found.\nActual edges:\n{}",
        format_edges(dag)
    );
}

/// Asserts that `dag` has an edge from `from` to an external boundary whose id contains
/// `id_part`.
///
/// # Panics
///
/// Panics if no such edge is found.
pub fn assert_external_edge(dag: &Dag, from: &str, id_part: &str) {
    let found = dag.edges.iter().any(|edge| {
        id_matches(&edge.from, from) && edge.to.starts_with("ext::") && edge.to.contains(id_part)
    });
    assert!(
        found,
        "expected edge `{from} -> ext::*{id_part}*` not found.\nActual edges:\n{}",
        format_edges(dag)
    );
}

/// Asserts that `dag` has no certain edge from `from` to an external boundary of `origin`
/// that calls `method`, through any member path (`ext::{origin}.{method}`,
/// `ext::{origin}.Type.{method}`).
///
/// # Panics
///
/// Panics if such an edge is found.
pub fn assert_no_certain_external_call(dag: &Dag, from: &str, origin: &str, method: &str) {
    let prefix = format!("ext::{origin}.");
    let suffix = format!(".{method}");
    let found = dag.edges.iter().any(|edge| {
        edge.confidence == Confidence::Certain
            && id_matches(&edge.from, from)
            && edge.to.starts_with(&prefix)
            && edge.to.ends_with(&suffix)
    });
    assert!(
        !found,
        "unexpected certain edge `{from} -> {prefix}*{suffix}` found.\nActual edges:\n{}",
        format_edges(dag)
    );
}

/// Asserts that `dag` records an unresolved call in a file ending with `file` whose
/// expression contains `expression`.
///
/// # Panics
///
/// Panics if no such unresolved call is found.
pub fn assert_unresolved_call(dag: &Dag, file: &str, expression: &str) {
    let found = dag
        .unresolved_internal
        .iter()
        .any(|call| call.file.ends_with(file) && call.expression.contains(expression));
    assert!(
        found,
        "expected unresolved `{expression}` in `{file}` not found.\nUnresolved: {:?}\nActual edges:\n{}",
        dag.unresolved_internal
            .iter()
            .map(|call| format!(
                "{}:{} {} ({})",
                call.file, call.line, call.expression, call.reason
            ))
            .collect::<Vec<_>>(),
        format_edges(dag)
    );
}

/// Asserts that `dag` records an unresolved call in a file ending with `file` whose
/// expression contains `expression`, with exactly the reason `reason`.
///
/// # Panics
///
/// Panics if no such unresolved call carries that reason.
pub fn assert_unresolved_reason(dag: &Dag, file: &str, expression: &str, reason: &str) {
    let found = dag.unresolved_internal.iter().any(|call| {
        call.file.ends_with(file) && call.expression.contains(expression) && call.reason == reason
    });
    assert!(
        found,
        "expected unresolved `{expression}` in `{file}` with reason `{reason}` not found.\nUnresolved: {:?}",
        dag.unresolved_internal
            .iter()
            .map(|call| format!(
                "{}:{} {} ({})",
                call.file, call.line, call.expression, call.reason
            ))
            .collect::<Vec<_>>(),
    );
}

/// Asserts that `dag` records an opaque external chain at `file`/`expression`.
///
/// The chain is in a file ending with `file`, its expression contains `expression`, and it
/// is headed at the boundary `head` (third-party when
/// `kind` is [`ExternalKind::Dependency`], a standard-library table gap when
/// [`ExternalKind::Stdlib`]), and that no unresolved call of that file contains `expression`.
///
/// # Panics
///
/// Panics if no such chain is recorded or the call is also listed as unresolved.
pub fn assert_opaque_chain(
    dag: &Dag,
    file: &str,
    expression: &str,
    head: &str,
    kind: ExternalKind,
) {
    let found = dag.opaque_external_chains.iter().any(|chain| {
        chain.file.ends_with(file)
            && chain.expression.contains(expression)
            && chain.head == head
            && chain.kind == kind
    });
    assert!(
        found,
        "expected opaque chain `{expression}` in `{file}` headed at `{head}` ({kind:?}) not found.\nOpaque: {:?}\nUnresolved: {:?}",
        dag.opaque_external_chains, dag.unresolved_internal,
    );
    assert_not_unresolved(dag, file, expression);
    let (opaque, stdlib) =
        dag.opaque_external_chains
            .iter()
            .fold((0_usize, 0_usize), |(opaque, stdlib), chain| {
                let calls = usize::try_from(chain.calls).unwrap_or(usize::MAX);
                if chain.kind == ExternalKind::Stdlib {
                    (opaque, stdlib.saturating_add(calls))
                } else {
                    (opaque.saturating_add(calls), stdlib)
                }
            });
    assert_eq!(
        (dag.stats.opaque_external, dag.stats.untyped_stdlib),
        (opaque, stdlib),
        "stats must count the calls of the opaque chains by kind"
    );
}

/// Asserts that no unresolved call of a file ending with `file` contains `expression`.
///
/// # Panics
///
/// Panics if such an unresolved call is recorded.
pub fn assert_not_unresolved(dag: &Dag, file: &str, expression: &str) {
    let listed: Vec<_> = dag
        .unresolved_internal
        .iter()
        .filter(|call| call.file.ends_with(file) && call.expression.contains(expression))
        .collect();
    assert!(
        listed.is_empty(),
        "`{expression}` in `{file}` must not be listed as unresolved: {listed:?}"
    );
}

/// Asserts that no opaque external chain of a file ending with `file` contains `expression`.
///
/// # Panics
///
/// Panics if such a chain is recorded.
pub fn assert_no_opaque_chain(dag: &Dag, file: &str, expression: &str) {
    let listed: Vec<_> = dag
        .opaque_external_chains
        .iter()
        .filter(|chain| chain.file.ends_with(file) && chain.expression.contains(expression))
        .collect();
    assert!(
        listed.is_empty(),
        "`{expression}` in `{file}` must not be an opaque external chain: {listed:?}"
    );
}

/// Asserts that `dag` has an edge `from -> to` that is only possible, for `reason`.
///
/// # Panics
///
/// Panics if no such edge carries that reason.
pub fn assert_possible_edge(dag: &Dag, from: &str, to: &str, reason: PossibleReason) {
    let found = dag.edges.iter().chain(&dag.intra_scc_edges).any(|edge| {
        edge.confidence == Confidence::Possible
            && edge.reason == Some(reason)
            && id_matches(&edge.from, from)
            && id_matches(&edge.to, to)
    });
    assert!(
        found,
        "expected possible edge `{from}` -> `{to}` ({reason:?}) not found.\nActual edges:\n{}",
        format_edges(dag)
    );
}

/// Audits how every call site of the workspace under `root` ends ([`audit_call_outcomes`]):
/// an edge, an external boundary, an unresolved entry or a named suppression.
///
/// # Errors
///
/// Returns an [`io::Error`] if `root` cannot be traversed.
pub fn audit_dir(root: &Path, registry: &Registry) -> io::Result<CallAudit> {
    let (extracted, meta) = pipeline::extract_from_disk(root, registry, true)?;
    let index = Workspace::build(extracted, meta, true);
    Ok(audit_call_outcomes(&index, registry))
}

/// Writes `files` into an isolated temp directory and audits its call sites ([`audit_dir`]).
///
/// # Panics
///
/// Panics if writing or reading the temporary workspace fails.
#[must_use]
#[expect(clippy::expect_used, reason = "test harness helper")]
pub fn audit_calls(test_name: &str, registry: &Registry, files: &[(&str, &str)]) -> CallAudit {
    let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("uhdiff_audit_{test_name}_{}_{seq}", process::id()));
    drop(fs::remove_dir_all(&dir));
    fs::create_dir_all(&dir).expect("create synthetic workspace dir");
    for (rel_path, content) in files {
        let full = dir.join(rel_path);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).expect("create synthetic parent dir");
        }
        fs::write(&full, content).expect("write synthetic source file");
    }
    let audit = audit_dir(&dir, registry);
    drop(fs::remove_dir_all(&dir));
    audit.expect("audit synthetic workspace")
}

/// Asserts that no call site vanished: each produced an edge, an external boundary, an
/// unresolved entry or a named suppression.
///
/// # Panics
///
/// Panics if [`CallAudit::silent`] is not empty.
pub fn assert_no_silent_calls(audit: &CallAudit) {
    assert!(
        audit.silent.is_empty(),
        "call sites vanished without an outcome:\n{}\n{audit:?}",
        audit.silent.join("\n")
    );
}

/// Asserts that `audit` counted exactly `count` call sites under `reason`.
///
/// # Panics
///
/// Panics if the count differs.
pub fn assert_suppressed(audit: &CallAudit, reason: Suppression, count: usize) {
    let actual = audit.suppressed.get(&reason).copied().unwrap_or(0);
    assert_eq!(
        actual,
        count,
        "expected {count} call sites suppressed as `{}`, found {actual}: {audit:?}",
        reason.as_str()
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
