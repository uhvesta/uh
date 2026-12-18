//! Tarjan's Strongly Connected Components condensation and bottom-up topological layering.

use alloc::borrow::Cow;
use core::num::NonZeroUsize;
use std::panic;
use std::thread;

use uhdiff_hir::edge::{DispatchKind, ExternalKind, OpaqueChain, PossibleReason, UnresolvedCall};
use uhdiff_hir::fx::{FxBuildHasher, FxHashMap as HashMap};
use uhdiff_hir::ids::FileId;
use uhdiff_hir::parse::discover::SkippedSource;
use uhdiff_index::{IndexedCallable, Workspace};
use uhdiff_report::{
    BorrowedDag, BorrowedDagEdge, BorrowedDagMember, BorrowedDagNode, BorrowedExternalBoundary,
    BorrowedLines, BorrowedMembers, Dag, DagEdge, DagMember, DagNode, DagNodeKind, DagStats,
    ExternalBoundary,
};
use uhdiff_resolve::calls::{ExternalHit, ResolutionOutput, ResolvedEdge};
use uhdiff_resolve::csr::{CsrBuilder, CsrGraph, compute_topo_layers};

/// Minimum graph size before spawning worker threads during condensation.
const PARALLEL_SCC_THRESHOLD: usize = 4096;

/// Condenses `resolution` over `index` into an acyclic, topologically layered [`Dag`].
#[must_use]
pub fn condense_to_dag(index: &Workspace, mut resolution: ResolutionOutput) -> Dag {
    canonicalize_boundary_metadata(&mut resolution.externals);
    relabel_calls_into_skipped_files(index, &mut resolution);
    let (components, callable_to_scc) = recursion_components(index, &resolution.edges);
    let num_sccs = components.num_sccs();

    let layers = build_scc_layers(
        num_sccs,
        &callable_to_scc,
        &resolution.edges,
        &resolution.externals,
    );
    let scc_ids = build_scc_ids(index, &components);
    let deduped_externals = dedup_externals(&resolution.externals);
    let names = EdgeNames::new_with_externals(
        index,
        &components,
        &callable_to_scc,
        &scc_ids,
        &resolution.edges,
        deduped_externals,
        false,
    );
    let nodes = build_dag_nodes(index, &components, &layers, &scc_ids, &names.scc_order);
    let (edges, external_boundaries) =
        build_dag_edges(&names, &components, &callable_to_scc, &resolution);
    let intra_scc_edges = build_intra_scc_edges(&names, &callable_to_scc, &resolution);

    let mut unresolved_internal = resolution.unresolved;
    sort_unresolved(&mut unresolved_internal);
    let mut opaque_external_chains = resolution.opaque;
    condense_opaque_chains(&mut opaque_external_chains);

    let stats = build_dag_stats(index, edges.len(), unresolved_internal.len())
        .with_opaque_chains(&opaque_external_chains);

    Dag {
        nodes,
        edges,
        external_boundaries,
        intra_scc_edges,
        unresolved_internal,
        opaque_external_chains,
        skipped_files: index.meta.skipped_files.clone(),
        stats,
        companion_types_dag: None,
    }
}

/// Merges the per-call-site entries of [`ResolutionOutput::opaque`] into one entry per chain,
/// sorted by `(file, line, expression, head)`.
///
/// The steps of one chain are written on one line, start at one head, and each is written as a
/// prefix of the next (`a.b().c()` then `a.b().c().d()`; the call a step makes drops its
/// arguments, so `x.On("f").Return()` is a step of `x.On("f").Return(p).Once()`). A chain
/// keeps its longest expression and the number of its steps. Entries that are chains already
/// merge the same way, so the function is idempotent.
pub(crate) fn condense_opaque_chains(entries: &mut Vec<OpaqueChain>) {
    if entries.len() <= 1 {
        return;
    }
    // Shortest expression first within one `(file, line, head)` run: a chain's root precedes
    // its steps.
    entries.sort_unstable_by(|left, right| {
        left.file
            .cmp(&right.file)
            .then_with(|| left.line.cmp(&right.line))
            .then_with(|| left.head.cmp(&right.head))
            .then_with(|| left.kind.cmp(&right.kind))
            .then_with(|| left.expression.len().cmp(&right.expression.len()))
            .then_with(|| left.expression.cmp(&right.expression))
    });
    let mut chains: Vec<(String, OpaqueChain)> = Vec::with_capacity(entries.len());
    let mut run_start = 0_usize;
    for entry in entries.drain(..) {
        let same_run = chains.get(run_start).is_some_and(|(_, first)| {
            first.file == entry.file
                && first.line == entry.line
                && first.head == entry.head
                && first.kind == entry.kind
        });
        if !same_run {
            run_start = chains.len();
        }
        let joined = chains
            .get_mut(run_start..)
            .into_iter()
            .flatten()
            .find(|(stem, _)| continues_chain(stem, &entry.expression));
        if let Some((_, chain)) = joined {
            chain.calls = chain.calls.saturating_add(entry.calls);
            if entry.expression.len() >= chain.expression.len() {
                chain.expression = entry.expression;
            }
        } else {
            let stem = entry
                .expression
                .strip_suffix("()")
                .unwrap_or(&entry.expression)
                .to_owned();
            chains.push((stem, entry));
        }
    }
    entries.extend(chains.into_iter().map(|(_, chain)| chain));
    entries.sort_unstable_by(|left, right| {
        left.file
            .cmp(&right.file)
            .then_with(|| left.line.cmp(&right.line))
            .then_with(|| left.expression.cmp(&right.expression))
            .then_with(|| left.head.cmp(&right.head))
    });
}

/// Whether `expression` is the chain root written `stem()` itself or a later step of it
/// (`stem(..).next()`).
fn continues_chain(stem: &str, expression: &str) -> bool {
    expression
        .strip_prefix(stem)
        .is_some_and(|rest| rest.starts_with('('))
}

/// Condenses `resolution` over `index` into a zero-copy [`BorrowedDag`] and passes it to `visit`,
/// returning both `visit`'s result and `resolution` so the caller can dispose of large tables
/// asynchronously.
#[expect(
    clippy::too_many_lines,
    reason = "orchestrates 3 parallel condensation stages over BorrowedDag"
)]
pub fn with_condensed_dag<R, F>(
    index: &Workspace,
    mut resolution: ResolutionOutput,
    companion_types_dag: Option<&Dag>,
    visit: F,
) -> (R, ResolutionOutput)
where
    F: FnOnce(&BorrowedDag<'_>) -> R,
{
    canonicalize_boundary_metadata(&mut resolution.externals);
    relabel_calls_into_skipped_files(index, &mut resolution);
    let parallel = index.callables.len() >= PARALLEL_SCC_THRESHOLD
        && thread::available_parallelism().map_or(1, NonZeroUsize::get) > 1;

    // Stage 1: run Tarjan recursion condensation concurrently with external-ID deduplication and
    // unresolved-call sorting (all three read/mutate disjoint fields of `resolution`).
    let ((components, callable_to_scc), deduped_externals) = if parallel {
        let edges_slice = resolution.edges.as_slice();
        let externals_slice = resolution.externals.as_slice();
        let unresolved_slice = resolution.unresolved.as_mut_slice();
        let opaque = &mut resolution.opaque;
        thread::scope(|scope| {
            let side_handle = scope.spawn(move || {
                sort_unresolved(unresolved_slice);
                condense_opaque_chains(opaque);
                dedup_externals(externals_slice)
            });
            let rec = recursion_components(index, edges_slice);
            let ext = side_handle
                .join()
                .unwrap_or_else(|payload| panic::resume_unwind(payload));
            (rec, ext)
        })
    } else {
        sort_unresolved(&mut resolution.unresolved);
        condense_opaque_chains(&mut resolution.opaque);
        let rec = recursion_components(index, &resolution.edges);
        let ext = dedup_externals(&resolution.externals);
        (rec, ext)
    };
    let num_sccs = components.num_sccs();

    let scc_ids = build_scc_ids(index, &components);

    let result = {
        // Stage 2: compute topological SCC layers concurrently with global rank assignment
        // (`EdgeNames` does not depend on `layers`).
        let (layers, names) = if parallel {
            thread::scope(|scope| {
                let layers_handle = scope.spawn(|| {
                    build_scc_layers(
                        num_sccs,
                        &callable_to_scc,
                        &resolution.edges,
                        &resolution.externals,
                    )
                });
                let built_names = EdgeNames::new_with_externals(
                    index,
                    &components,
                    &callable_to_scc,
                    &scc_ids,
                    &resolution.edges,
                    deduped_externals,
                    true,
                );
                let built_layers = layers_handle
                    .join()
                    .unwrap_or_else(|payload| panic::resume_unwind(payload));
                (built_layers, built_names)
            })
        } else {
            let built_layers = build_scc_layers(
                num_sccs,
                &callable_to_scc,
                &resolution.edges,
                &resolution.externals,
            );
            let built_names = EdgeNames::new_with_externals(
                index,
                &components,
                &callable_to_scc,
                &scc_ids,
                &resolution.edges,
                deduped_externals,
                false,
            );
            (built_layers, built_names)
        };

        // Stage 3: materialize nodes, condensed edges, intra-SCC edges, and callable stats in
        // parallel.
        let (nodes, (edges, external_boundaries), intra_scc_edges, callable_count) = if parallel {
            thread::scope(|scope| {
                let nodes_handle = scope.spawn(|| {
                    build_borrowed_dag_nodes_parallel(
                        index,
                        &components,
                        &layers,
                        &scc_ids,
                        &names.scc_order,
                    )
                });
                let intra_handle = scope.spawn(|| {
                    let intra =
                        build_borrowed_intra_scc_edges(&names, &callable_to_scc, &resolution);
                    let count = count_dag_callables(index);
                    (intra, count)
                });
                let built_edges = build_borrowed_dag_edges_parallel(
                    &names,
                    &components,
                    &callable_to_scc,
                    &resolution,
                );
                let built_nodes = nodes_handle
                    .join()
                    .unwrap_or_else(|payload| panic::resume_unwind(payload));
                let (built_intra, count) = intra_handle
                    .join()
                    .unwrap_or_else(|payload| panic::resume_unwind(payload));
                (built_nodes, built_edges, built_intra, count)
            })
        } else {
            let built_nodes =
                build_borrowed_dag_nodes(index, &components, &layers, &scc_ids, &names.scc_order);
            let built_edges =
                build_borrowed_dag_edges(&names, &components, &callable_to_scc, &resolution);
            let built_intra = build_borrowed_intra_scc_edges(&names, &callable_to_scc, &resolution);
            let count = count_dag_callables(index);
            (built_nodes, built_edges, built_intra, count)
        };

        let stats = DagStats {
            files_indexed: count_indexed_files(index),
            callables: callable_count,
            edges: edges.len(),
            unresolved: resolution.unresolved.len(),
            opaque_external: 0,
            untyped_stdlib: 0,
            skipped_files: index.meta.skipped_files.len(),
        }
        .with_opaque_chains(&resolution.opaque);

        let dag = BorrowedDag {
            nodes,
            edges,
            external_boundaries,
            intra_scc_edges,
            unresolved_internal: resolution.unresolved.as_slice(),
            opaque_external_chains: resolution.opaque.as_slice(),
            skipped_files: index.meta.skipped_files.as_slice(),
            stats,
            companion_types_dag,
        };
        visit(&dag)
    };

    (result, resolution)
}

/// Gives every call into one external boundary the same `origin` and `kind`, so the boundary
/// the report lists does not depend on which call the resolver happened to visit first (which
/// follows file names).
///
/// The resolver names a boundary's origin from what is written at the call site: the package
/// for `time.Now()`, the package and type for a method reached through a typed value
/// (`t.UTC()` on a `time.Time`). An `origin` is "the package or library", so of the origins
/// the calls into one boundary report, the shortest is the boundary's (ties: the smallest
/// string); `kind` follows the same call.
fn canonicalize_boundary_metadata(externals: &mut [ExternalHit]) {
    /// Order of preference among the calls into one boundary.
    const fn rank(hit: &ExternalHit) -> (usize, &str, u8) {
        let kind = match hit.kind {
            ExternalKind::Stdlib => 0_u8,
            ExternalKind::Dependency => 1_u8,
            ExternalKind::Interface => 2_u8,
            ExternalKind::Generated => 3_u8,
        };
        (hit.origin.len(), hit.origin.as_str(), kind)
    }

    if externals.len() < 2 {
        return;
    }
    let mut best: HashMap<&str, usize> =
        HashMap::with_capacity_and_hasher(externals.len() >> 2_u32, FxBuildHasher::default());
    let mut mixed = false;
    for (idx, hit) in externals.iter().enumerate() {
        let slot = best.entry(hit.id.as_str()).or_insert(idx);
        if let Some(current) = externals.get(*slot)
            && (current.origin != hit.origin || current.kind != hit.kind)
        {
            mixed = true;
            if rank(hit) < rank(current) {
                *slot = idx;
            }
        }
    }
    if !mixed {
        return;
    }
    let fixes: Vec<(usize, String, ExternalKind)> = externals
        .iter()
        .enumerate()
        .filter_map(|(idx, hit)| {
            let chosen = externals.get(*best.get(hit.id.as_str())?)?;
            (chosen.origin != hit.origin || chosen.kind != hit.kind)
                .then(|| (idx, chosen.origin.clone(), chosen.kind))
        })
        .collect();
    drop(best);
    for (idx, origin, kind) in fixes {
        if let Some(hit) = externals.get_mut(idx) {
            hit.origin = origin;
            hit.kind = kind;
        }
    }
}

/// Moves every third-party boundary call whose target names a skipped workspace file from
/// `resolution.externals` to `resolution.unresolved`.
///
/// A file the graph skips ([`WorkspaceMeta::skipped_files`]) is not in the index, so the
/// resolver finds the modules it defines nowhere in the workspace and takes calls into them
/// for calls into a dependency. They are not: the callee is workspace code the graph cannot
/// see. The call is reported as unresolved, with a reason naming the file, and never as an
/// `ext::` boundary.
///
/// The target names a skipped file when it begins with the tail of the file's path, without
/// its extension, or of its directory (`gen.big.g0` and `gen/big.py`; `p.L.f` and
/// `src/main/java/p/L.java`; Go's `big.G0` and `g/big/big.go`): the way an import path names a
/// module or package file under some source root. With no skipped file this does nothing.
///
/// [`WorkspaceMeta::skipped_files`]: uhdiff_hir::parse::discover::WorkspaceMeta::skipped_files
fn relabel_calls_into_skipped_files(index: &Workspace, resolution: &mut ResolutionOutput) {
    let skipped_files = &index.meta.skipped_files;
    if skipped_files.is_empty() || resolution.externals.is_empty() {
        return;
    }
    let stems: Vec<(Vec<&str>, &SkippedSource)> = skipped_files
        .iter()
        .map(|skipped| {
            let without_ext = skipped
                .rel_path
                .rsplit_once('.')
                .filter(|(_, ext)| !ext.contains('/'))
                .map_or(skipped.rel_path.as_str(), |(stem, _)| stem);
            (without_ext.split('/').collect(), skipped)
        })
        .collect();
    let mut moved = Vec::new();
    resolution.externals.retain(|hit| {
        if hit.kind != ExternalKind::Dependency {
            return true;
        }
        let tokens: Vec<&str> = hit
            .target
            .split(['.', '/', ':'])
            .filter(|token| !token.is_empty())
            .collect();
        let Some(skipped) = stems
            .iter()
            .find(|(stem, _)| target_begins_with_path_tail(&tokens, stem))
            .map(|(_, skipped)| *skipped)
        else {
            return true;
        };
        let file = usize::try_from(hit.from.0)
            .ok()
            .and_then(|at| index.callables.get(at))
            .and_then(|callable| index.files.get(usize::try_from(callable.file_id.0).ok()?))
            .map_or_else(String::new, |file| file.rel_path.clone());
        moved.push(UnresolvedCall {
            file,
            line: hit.line,
            expression: format!("{}()", hit.target),
            reason: format!(
                "target file skipped ({}): {}",
                skipped.reason, skipped.rel_path
            ),
        });
        false
    });
    resolution.unresolved.append(&mut moved);
}

/// Whether `tokens` (a call target split at its separators) begins with a tail of `stem` (a
/// file path without extension, split at `/`) or of the stem's directory, leaving at least the
/// called name itself.
fn target_begins_with_path_tail(tokens: &[&str], stem: &[&str]) -> bool {
    let begins_with_tail_of = |path: &[&str]| {
        (0..path.len()).any(|skip| {
            path.get(skip..).is_some_and(|tail| {
                tail.len() < tokens.len() && tokens.get(..tail.len()) == Some(tail)
            })
        })
    };
    let dir = stem.get(..stem.len().saturating_sub(1)).unwrap_or(&[]);
    begins_with_tail_of(stem) || begins_with_tail_of(dir)
}

/// Sorts unresolved call sites deterministically by `(file, line, expression)`.
fn sort_unresolved(unresolved: &mut [UnresolvedCall]) {
    if unresolved.len() <= 1 {
        return;
    }

    // Unresolved calls are typically emitted grouped by sorted file path. Sort each same-file run
    // by `(line, expression)` without re-comparing `file`, and fall back to a full stable sort
    // only if file boundaries are not strictly ascending.
    let len = unresolved.len();
    let mut files_strictly_ascending = true;
    let mut run_start = 0_usize;

    while run_start < len {
        let mut run_end = run_start.saturating_add(1);
        while run_end < len {
            let same_file = match (unresolved.get(run_start), unresolved.get(run_end)) {
                (Some(first), Some(curr)) => first.file == curr.file,
                _ => false,
            };
            if !same_file {
                break;
            }
            run_end = run_end.saturating_add(1);
        }

        if files_strictly_ascending && run_start > 0 {
            let ascending = match (
                unresolved.get(run_start.saturating_sub(1)),
                unresolved.get(run_start),
            ) {
                (Some(prev), Some(curr)) => prev.file < curr.file,
                _ => false,
            };
            if !ascending {
                files_strictly_ascending = false;
            }
        }

        if run_end.saturating_sub(run_start) > 1
            && let Some(run) = unresolved.get_mut(run_start..run_end)
        {
            let already_sorted = run
                .windows(2)
                .all(|pair| match (pair.first(), pair.get(1)) {
                    (Some(left), Some(right)) => left
                        .line
                        .cmp(&right.line)
                        .then_with(|| left.expression.cmp(&right.expression))
                        .is_le(),
                    _ => true,
                });
            if !already_sorted {
                run.sort_by(|left, right| {
                    left.line
                        .cmp(&right.line)
                        .then_with(|| left.expression.cmp(&right.expression))
                });
            }
        }

        run_start = run_end;
    }

    if !files_strictly_ascending {
        unresolved.sort_by(|left, right| {
            left.file
                .cmp(&right.file)
                .then_with(|| left.line.cmp(&right.line))
                .then_with(|| left.expression.cmp(&right.expression))
        });
    }
}

/// Counts callables in `index` that carry a body or are explicit declarations.
fn count_dag_callables(index: &Workspace) -> usize {
    index
        .callables
        .iter()
        .filter(|callable| callable.has_body || callable.is_declaration)
        .count()
}

/// Counts the files whose declarations are in the graph: all of them, or all but the test
/// files under `--exclude-tests` (which the index knows but leaves out).
fn count_indexed_files(index: &Workspace) -> usize {
    if index.meta.tests_excluded {
        index.files.iter().filter(|file| !file.is_test).count()
    } else {
        index.files.len()
    }
}

/// Computes [`DagStats`] for a condensed call DAG.
fn build_dag_stats(index: &Workspace, edges: usize, unresolved: usize) -> DagStats {
    DagStats {
        files_indexed: count_indexed_files(index),
        callables: count_dag_callables(index),
        edges,
        unresolved,
        opaque_external: 0,
        untyped_stdlib: 0,
        skipped_files: index.meta.skipped_files.len(),
    }
}

/// Flat CSR storage for SCC member lists (`offsets[scc]..offsets[scc+1]` into `members`),
/// avoiding one heap `Vec<usize>` allocation per SCC.
struct SccComponents {
    /// Start offset into `members` for each SCC, plus a trailing sentinel equal to `members.len()`.
    offsets: Vec<u32>,
    /// Callable indices grouped by SCC, in ascending callable-index order within each SCC.
    members: Vec<u32>,
}

impl SccComponents {
    /// Number of strongly connected components.
    const fn num_sccs(&self) -> usize {
        self.offsets.len().saturating_sub(1)
    }

    /// Callable indices belonging to `scc`.
    fn members(&self, scc: usize) -> &[u32] {
        let (Some(&start), Some(&end)) = (
            self.offsets.get(scc),
            self.offsets.get(scc.saturating_add(1)),
        ) else {
            return &[];
        };
        self.members
            .get(u32_to_usize(start)..u32_to_usize(end))
            .unwrap_or(&[])
    }

    /// Number of callables in `scc`.
    fn len_of(&self, scc: usize) -> usize {
        self.members(scc).len()
    }
}

/// Builds the 2-vertex-per-callable expanded graph (entry + body) for [`recursion_components`].
fn build_expanded_graph(has_body_flags: &[bool], edges: &[ResolvedEdge]) -> CsrGraph {
    let count = has_body_flags.len();
    let has_body = |idx: usize| has_body_flags.get(idx).copied().unwrap_or(false);
    let entry = |idx: usize| count.saturating_add(idx);
    let vertex = |idx: usize| if has_body(idx) { idx } else { entry(idx) };
    let in_range = |edge: &&ResolvedEdge| edge.from.idx() < count && edge.to.idx() < count;
    let source_vertex = |edge: &ResolvedEdge| {
        let from = edge.from.idx();
        if edge.dispatch == DispatchKind::Override {
            entry(from)
        } else {
            vertex(from)
        }
    };
    let endpoints = |edge: &ResolvedEdge| {
        let (from, to) = (edge.from.idx(), edge.to.idx());
        match edge.dispatch {
            DispatchKind::Override => (entry(from), entry(to)),
            DispatchKind::NonVirtual => (vertex(from), vertex(to)),
            DispatchKind::Direct
            | DispatchKind::DynamicDispatch
            | DispatchKind::Bridge
            | DispatchKind::StructField
            | DispatchKind::Embeds
            | DispatchKind::Implements
            | DispatchKind::TypeAlias
            | DispatchKind::Generated
            | DispatchKind::FunctionRef => (vertex(from), entry(to)),
        }
    };
    let mut counts = CsrBuilder::new(count.saturating_mul(2));
    for (idx, &body) in has_body_flags.iter().enumerate() {
        if body {
            counts.count(entry(idx));
        }
    }
    for edge in edges.iter().filter(in_range) {
        counts.count(source_vertex(edge));
    }
    let mut filler = counts.finish_counts();
    for (idx, &body) in has_body_flags.iter().enumerate() {
        if body {
            filler.push(entry(idx), idx);
        }
    }
    for edge in edges.iter().filter(in_range) {
        let (source, target) = endpoints(edge);
        filler.push(source, target);
    }
    filler.finish()
}

/// The recursive groups of `edges`'s callables, callees first, plus the dense
/// `callable_to_scc` mapping.
///
/// A method is two vertices: its dispatch entry, which a virtual call reaches and which
/// dispatches to its body and its overrides' entries, and its body, which makes its calls and
/// which a statically bound call (`super.m()`, an inherited body) reaches directly. A bodyless
/// declaration is its entry alone. Groups are the components of that graph, over every edge,
/// possible ones included, projected to the methods' bodies (a declaration's entry): so
/// `Sub.m` calling `super.m()` does not flow back into `Sub.m` through `Base.m`'s override,
/// while recursion through a statically bound call is kept. Groups then merge along any cycle
/// of their virtual and override edges, so those edges stay acyclic for layering: a method
/// whose entry dispatches into a recursion its body is not part of (a delegating override
/// calling the method it overrides) joins it.
fn recursion_components(index: &Workspace, edges: &[ResolvedEdge]) -> (SccComponents, Vec<u32>) {
    let count = index.callables.len();
    // Dense 1-byte-per-callable flag array fits in L1/L2 cache instead of chasing large
    // `IndexedCallable` structs on every edge endpoint.
    let has_body_flags: Vec<bool> = index
        .callables
        .iter()
        .map(|callable| callable.has_body)
        .collect();
    let entry = |idx: usize| count.saturating_add(idx);
    let vertex = |idx: usize| {
        if has_body_flags.get(idx).copied().unwrap_or(false) {
            idx
        } else {
            entry(idx)
        }
    };
    let in_range = |edge: &&ResolvedEdge| edge.from.idx() < count && edge.to.idx() < count;
    let expanded = build_expanded_graph(&has_body_flags, edges);
    let (num_expanded_sccs, component_of) = tarjan_scc_map(expanded.num_nodes(), &expanded);

    // Groups by expanded component, then merged along cycles of virtual and override edges.
    let mut group_of: Vec<u32> = Vec::with_capacity(count);
    let mut group_ids: Vec<u32> = vec![u32::MAX; num_expanded_sccs];
    let mut num_groups: u32 = 0;
    for idx in 0..count {
        let component = u32_to_usize(component_of.get(vertex(idx)).copied().unwrap_or(0));
        let assigned = group_ids.get_mut(component).map_or(0, |slot| {
            if *slot == u32::MAX {
                *slot = num_groups;
                num_groups = num_groups.saturating_add(1);
            }
            *slot
        });
        group_of.push(assigned);
    }

    let num_groups_usize = u32_to_usize(num_groups);
    let mut group_counts = CsrBuilder::new(num_groups_usize);
    for edge in edges.iter().filter(in_range) {
        if edge.dispatch == DispatchKind::NonVirtual {
            continue;
        }
        if let (Some(&from), Some(&to)) =
            (group_of.get(edge.from.idx()), group_of.get(edge.to.idx()))
            && from != to
        {
            group_counts.count(u32_to_usize(from));
        }
    }
    let mut group_filler = group_counts.finish_counts();
    for edge in edges.iter().filter(in_range) {
        if edge.dispatch == DispatchKind::NonVirtual {
            continue;
        }
        if let (Some(&from), Some(&to)) =
            (group_of.get(edge.from.idx()), group_of.get(edge.to.idx()))
            && from != to
        {
            group_filler.push_u32(u32_to_usize(from), to);
        }
    }
    let groups = group_filler.finish();
    let (num_sccs, final_of) = tarjan_scc_map(groups.num_nodes(), &groups);

    // Map each callable to its final SCC and pack members into flat CSR storage.
    let mut callable_to_scc: Vec<u32> = Vec::with_capacity(count);
    let mut member_counts = CsrBuilder::new(num_sccs);
    for &group in &group_of {
        let scc = final_of.get(u32_to_usize(group)).copied().unwrap_or(0);
        callable_to_scc.push(scc);
        member_counts.count(u32_to_usize(scc));
    }
    let mut member_filler = member_counts.finish_counts();
    for (cid, &scc) in callable_to_scc.iter().enumerate() {
        member_filler.push(u32_to_usize(scc), cid);
    }
    let packed = member_filler.finish();
    let components = SccComponents {
        offsets: packed.offsets,
        members: packed.targets,
    };
    (components, callable_to_scc)
}

/// Builds condensed SCC adjacency and computes bottom-up topological layers.
///
/// Layers follow call and `override` edges (a declaration sits above its implementations),
/// except a statically bound call that closes a cycle with them (`Sub.m` calling
/// `super.m()`), which is the one edge allowed not to point down a layer.
fn build_scc_layers(
    num_sccs: usize,
    callable_to_scc: &[u32],
    edges: &[ResolvedEdge],
    externals: &[ExternalHit],
) -> Vec<u32> {
    let mut call_counts = CsrBuilder::new(num_sccs);
    let mut static_counts = CsrBuilder::new(num_sccs);
    let mut has_external: Vec<bool> = vec![false; num_sccs];

    for edge in edges {
        if let (Some(&from_scc), Some(&to_scc)) = (
            callable_to_scc.get(edge.from.idx()),
            callable_to_scc.get(edge.to.idx()),
        ) && from_scc != to_scc
        {
            if edge.dispatch == DispatchKind::NonVirtual {
                static_counts.count(u32_to_usize(from_scc));
            } else {
                call_counts.count(u32_to_usize(from_scc));
            }
        }
    }
    let mut call_filler = call_counts.finish_counts();
    let mut static_filler = static_counts.finish_counts();
    for edge in edges {
        if let (Some(&from_scc), Some(&to_scc)) = (
            callable_to_scc.get(edge.from.idx()),
            callable_to_scc.get(edge.to.idx()),
        ) && from_scc != to_scc
        {
            if edge.dispatch == DispatchKind::NonVirtual {
                static_filler.push_u32(u32_to_usize(from_scc), to_scc);
            } else {
                call_filler.push_u32(u32_to_usize(from_scc), to_scc);
            }
        }
    }
    let call_adj = call_filler.finish();
    let static_adj = static_filler.finish();

    for hit in externals {
        if let Some(&from_scc) = callable_to_scc.get(hit.from.idx())
            && let Some(flag) = has_external.get_mut(u32_to_usize(from_scc))
        {
            *flag = true;
        }
    }
    if !static_adj.has_edges() {
        return compute_topo_layers(num_sccs, &call_adj, &has_external);
    }
    layer_with_static_calls(num_sccs, &call_adj, &static_adj, &has_external)
}

/// Computes topological layers when statically bound calls are present, excluding only static
/// calls that close a cycle in the combined graph.
fn layer_with_static_calls(
    num_sccs: usize,
    call_adj: &CsrGraph,
    static_adj: &CsrGraph,
    has_external: &[bool],
) -> Vec<u32> {
    let (_, cycle_of) = tarjan_scc_map_combined(num_sccs, call_adj, static_adj);
    let order = topo_order_filtered(num_sccs, call_adj, static_adj, &cycle_of);
    let mut layers = vec![0_u32; num_sccs];
    for scc_u32 in order {
        let scc_idx = u32_to_usize(scc_u32);
        let mut layer = u32::from(has_external.get(scc_idx).copied().unwrap_or(false));
        for &callee in call_adj.neighbors(scc_idx) {
            layer = layer.max(
                layers
                    .get(u32_to_usize(callee))
                    .copied()
                    .unwrap_or(0)
                    .saturating_add(1),
            );
        }
        let from_cycle = cycle_of.get(scc_idx).copied();
        for &callee in static_adj.neighbors(scc_idx) {
            let callee_idx = u32_to_usize(callee);
            if cycle_of.get(callee_idx).copied() != from_cycle {
                layer = layer.max(
                    layers
                        .get(callee_idx)
                        .copied()
                        .unwrap_or(0)
                        .saturating_add(1),
                );
            }
        }
        if let Some(slot) = layers.get_mut(scc_idx) {
            *slot = layer;
        }
    }
    layers
}

/// Immutable precomputed lookup of the first type declaration's optional `display_name` per
/// `(file_id, type_name)`, guarded by a per-file flag array so files without custom display names
/// skip hashing. Safe to share across worker threads with a stack-local [`TypeDisplayCache`].
struct TypeDisplayTable<'idx> {
    /// Whether `index.files[file_id]` has at least one type with a custom `display_name`.
    file_has_display: Vec<bool>,
    /// First type declaration's optional `display_name` for `(file_id, type_name)` in files where
    /// `file_has_display[file_id]` is `true`.
    map: HashMap<(FileId, &'idx str), Option<&'idx str>>,
}

/// Per-worker 1-entry owner cache paired with [`TypeDisplayTable`] so consecutive methods of the
/// same owner skip hash-map probes.
#[derive(Default)]
struct TypeDisplayCache<'idx> {
    /// Most recently queried `(file_id, owner_name)` key.
    last_key: Option<(FileId, &'idx str)>,
    /// Cached `display_name` result for `last_key`.
    last_val: Option<&'idx str>,
}

impl<'idx> TypeDisplayTable<'idx> {
    /// Builds the per-file flag array and sparse `(file_id, type_name)` map once.
    fn new(index: &'idx Workspace) -> Self {
        let mut file_has_display = vec![false; index.files.len()];
        let mut any_display = false;
        for decl in &index.types {
            if decl.display_name.is_some() {
                any_display = true;
                if let Some(slot) = file_has_display.get_mut(decl.file_id.idx()) {
                    *slot = true;
                }
            }
        }
        if !any_display {
            return Self {
                file_has_display: Vec::new(),
                map: HashMap::default(),
            };
        }
        let mut map = HashMap::default();
        for decl in &index.types {
            if file_has_display
                .get(decl.file_id.idx())
                .copied()
                .unwrap_or(false)
            {
                let _: &mut Option<&'idx str> = map
                    .entry((decl.file_id, decl.name.as_str()))
                    .or_insert(decl.display_name.as_deref());
            }
        }
        Self {
            file_has_display,
            map,
        }
    }

    /// Whether any type in the workspace has a custom `display_name`.
    const fn is_active(&self) -> bool {
        !self.file_has_display.is_empty()
    }

    /// Looks up the optional custom `display_name` for `(file_id, owner_name)`.
    fn get(
        &self,
        file_id: FileId,
        owner_name: &'idx str,
        cache: &mut TypeDisplayCache<'idx>,
    ) -> Option<&'idx str> {
        if !self
            .file_has_display
            .get(file_id.idx())
            .copied()
            .unwrap_or(false)
        {
            return None;
        }
        let key = (file_id, owner_name);
        if cache.last_key == Some(key) {
            return cache.last_val;
        }
        let val = self.map.get(&key).copied().flatten();
        cache.last_key = Some(key);
        cache.last_val = val;
        val
    }
}

/// The member a multi-member recursive group is named and located by: its declaration member
/// with the smallest qualified name when it has one (a group holding an interface or abstract
/// method is entered through that declaration, so callers of the declaration read as calls to
/// it), otherwise its member with the smallest qualified name. Depends only on the members'
/// names and kinds, never on file order.
fn group_representative<'idx>(
    index: &'idx Workspace,
    members: &[u32],
) -> Option<&'idx IndexedCallable> {
    members
        .iter()
        .filter_map(|&cid| index.callables.get(u32_to_usize(cid)))
        .min_by(|left, right| {
            right
                .is_declaration
                .cmp(&left.is_declaration)
                .then_with(|| left.qualified_name.cmp(&right.qualified_name))
        })
}

/// Whether `callable` is a synthetic initializer (module, package or class initialization code).
const fn is_initializer_callable(callable: &IndexedCallable) -> bool {
    callable.is_initializer
}

/// A group member's node kind: [`DagNodeKind::Declaration`] for a bodyless declaration.
const fn member_kind(callable: &IndexedCallable) -> DagNodeKind {
    if callable.is_declaration {
        DagNodeKind::Declaration
    } else {
        DagNodeKind::Callable
    }
}

/// Computes each SCC's stable string ID without allocating `DagNode`s, borrowing directly from
/// `index` for single-member SCCs.
fn build_scc_ids<'idx>(index: &'idx Workspace, components: &SccComponents) -> Vec<Cow<'idx, str>> {
    let num_sccs = components.num_sccs();
    let mut scc_ids: Vec<Cow<'idx, str>> = Vec::with_capacity(num_sccs);
    for scc_idx in 0..num_sccs {
        let members = components.members(scc_idx);
        if members.len() <= 1 {
            let first_cid = members.first().copied().map_or(0, u32_to_usize);
            let qname_str = index
                .callables
                .get(first_cid)
                .map_or("", |callable| callable.qualified_name.as_str());
            scc_ids.push(Cow::Borrowed(qname_str));
            continue;
        }
        let lead = group_representative(index, members)
            .map_or("", |callable| callable.qualified_name.as_str());
        let mut scc_id = String::with_capacity(5_usize.saturating_add(lead.len()));
        scc_id.push_str("scc::");
        scc_id.push_str(lead);
        scc_ids.push(Cow::Owned(scc_id));
    }
    scc_ids
}

/// Formats a custom qualified display name when `callable`'s owner type has an explicit
/// `display_name` in `display_names`; returns `None` in the common case.
fn format_callable_display_name<'idx>(
    rel_path: &str,
    callable: &'idx IndexedCallable,
    display_names: &TypeDisplayTable<'idx>,
    cache: &mut TypeDisplayCache<'idx>,
) -> Option<String> {
    let owner_name = callable.owner_type.as_deref()?;
    let owner_display = display_names.get(callable.file_id, owner_name, cache)?;
    let mut out = String::with_capacity(
        rel_path
            .len()
            .saturating_add(2)
            .saturating_add(owner_display.len())
            .saturating_add(1)
            .saturating_add(callable.name.len()),
    );
    out.push_str(rel_path);
    out.push_str("::");
    out.push_str(owner_display);
    out.push('.');
    out.push_str(&callable.name);
    Some(out)
}

/// Builds condensed [`DagNode`] entries directly in sorted `DagNode::id` order (`scc_order`),
/// avoiding any post-construction sort or relocation of `DagNode` structs.
fn build_dag_nodes(
    index: &Workspace,
    components: &SccComponents,
    layers: &[u32],
    scc_ids: &[Cow<'_, str>],
    scc_order: &[u32],
) -> Vec<DagNode> {
    let display_names = TypeDisplayTable::new(index);
    let any_display = display_names.is_active();
    let mut display_cache = TypeDisplayCache::default();
    let mut nodes = Vec::with_capacity(scc_order.len());

    for &scc_u32 in scc_order {
        let comp_idx = u32_to_usize(scc_u32);
        let members = components.members(comp_idx);
        let first_cid = members.first().copied().map_or(0, u32_to_usize);
        let first_callable = index.callables.get(first_cid);

        // Fast path for single-callable SCCs (the vast majority): skip node allocation for
        // bodyless overload signatures.
        if members.len() <= 1 {
            if members.len() == 1
                && first_callable
                    .is_some_and(|callable| !callable.has_body && !callable.is_declaration)
            {
                continue;
            }
            let qname_str = scc_ids.get(comp_idx).map_or("", Cow::as_ref);
            let rel_path = first_callable
                .and_then(|callable| index.files.get(callable.file_id.idx()))
                .map(|indexed| indexed.rel_path.as_str());
            let file = rel_path.map_or_else(String::new, str::to_owned);
            let start_line = first_callable.map_or(0, |callable| callable.span.start_line);
            let end_line = first_callable.map_or(0, |callable| callable.span.end_line);
            let topo_layer = layers.get(comp_idx).copied().unwrap_or(0);
            let is_test = first_callable.is_some_and(|callable| callable.is_test);
            let id = qname_str.to_owned();
            let short = first_callable.map_or_else(String::new, |callable| callable.name.clone());
            let display = first_callable
                .and_then(|callable| {
                    any_display
                        .then(|| {
                            let path = rel_path?;
                            format_callable_display_name(
                                path,
                                callable,
                                &display_names,
                                &mut display_cache,
                            )
                        })
                        .flatten()
                })
                .unwrap_or_else(|| id.clone());
            let kind = if first_callable.is_some_and(|callable| callable.is_declaration) {
                DagNodeKind::Declaration
            } else {
                DagNodeKind::Callable
            };
            let member_names = if first_callable.is_some() {
                vec![id.clone()]
            } else {
                Vec::new()
            };
            nodes.push(DagNode {
                id,
                kind,
                name: short,
                qualified_name: display,
                file,
                start_line,
                end_line,
                topo_layer,
                is_test,
                changed: false,
                members: member_names,
                is_initializer: first_callable.is_some_and(is_initializer_callable),
                member_spans: Vec::new(),
                type_kind: None,
            });
            continue;
        }

        let topo_layer = layers.get(comp_idx).copied().unwrap_or(0);
        let scc_id = scc_ids
            .get(comp_idx)
            .map_or_else(String::new, |id| id.as_ref().to_owned());
        nodes.push(recursive_group_node(index, members, scc_id, topo_layer));
    }

    nodes
}

/// The [`DagNode`] of a recursive group of several callables (`members`, callable indices):
/// each member with its own file and lines in `member_spans` (sorted by id), the group located
/// at its representative (see [`group_representative`]) and test code only when every member
/// is: a cycle that a test fake joins (an rpc, its production handlers and a fake handler)
/// still holds production code.
fn recursive_group_node(
    index: &Workspace,
    members: &[u32],
    scc_id: String,
    topo_layer: u32,
) -> DagNode {
    let mut member_spans: Vec<DagMember> = Vec::with_capacity(members.len());
    let mut all_members_test = !members.is_empty();
    for &cid in members {
        if let Some(callable) = index.callables.get(u32_to_usize(cid)) {
            member_spans.push(DagMember {
                id: callable.qualified_name.clone(),
                kind: member_kind(callable),
                file: index
                    .files
                    .get(callable.file_id.idx())
                    .map_or_else(String::new, |indexed| indexed.rel_path.clone()),
                start_line: callable.span.start_line,
                end_line: callable.span.end_line,
                is_initializer: is_initializer_callable(callable),
                type_kind: None,
            });
            all_members_test &= callable.is_test;
        }
    }
    member_spans.sort_by(|left, right| left.id.cmp(&right.id));
    let member_names: Vec<String> = member_spans
        .iter()
        .map(|member| member.id.clone())
        .collect();

    let representative = group_representative(index, members);
    let file = representative
        .and_then(|callable| index.files.get(callable.file_id.idx()))
        .map_or_else(String::new, |indexed| indexed.rel_path.clone());
    DagNode {
        id: scc_id.clone(),
        kind: DagNodeKind::RecursiveGroup,
        name: format!("recursive({})", members.len()),
        qualified_name: scc_id,
        file,
        start_line: representative.map_or(0, |callable| callable.span.start_line),
        end_line: representative.map_or(0, |callable| callable.span.end_line),
        topo_layer,
        is_test: all_members_test,
        changed: false,
        members: member_names,
        is_initializer: false,
        member_spans,
        type_kind: None,
    }
}

/// Builds zero-copy [`BorrowedDagNode`] entries for a contiguous slice of `scc_order`,
/// performing zero per-node heap allocations for single-callable SCCs.
fn build_borrowed_dag_nodes_chunk<'names>(
    index: &'names Workspace,
    components: &SccComponents,
    layers: &[u32],
    scc_ids: &'names [Cow<'names, str>],
    scc_order: &[u32],
    display_names: &TypeDisplayTable<'names>,
) -> Vec<BorrowedDagNode<'names>> {
    let any_display = display_names.is_active();
    let mut display_cache = TypeDisplayCache::default();
    let mut nodes = Vec::with_capacity(scc_order.len());

    for &scc_u32 in scc_order {
        let comp_idx = u32_to_usize(scc_u32);
        let members = components.members(comp_idx);
        let first_cid = members.first().copied().map_or(0, u32_to_usize);
        let first_callable = index.callables.get(first_cid);

        if members.len() <= 1 {
            if members.len() == 1
                && first_callable
                    .is_some_and(|callable| !callable.has_body && !callable.is_declaration)
            {
                continue;
            }
            let qname_str = scc_ids.get(comp_idx).map_or("", Cow::as_ref);
            let rel_path = first_callable
                .and_then(|callable| index.files.get(callable.file_id.idx()))
                .map(|indexed| indexed.rel_path.as_str());
            let file = rel_path.unwrap_or("");
            let start_line = first_callable.map_or(0, |callable| callable.span.start_line);
            let end_line = first_callable.map_or(0, |callable| callable.span.end_line);
            let topo_layer = layers.get(comp_idx).copied().unwrap_or(0);
            let is_test = first_callable.is_some_and(|callable| callable.is_test);
            let short = first_callable.map_or("", |callable| callable.name.as_str());
            let display = first_callable
                .and_then(|callable| {
                    any_display
                        .then(|| {
                            let path = rel_path?;
                            format_callable_display_name(
                                path,
                                callable,
                                display_names,
                                &mut display_cache,
                            )
                        })
                        .flatten()
                })
                .map_or(Cow::Borrowed(qname_str), Cow::Owned);
            let kind = if first_callable.is_some_and(|callable| callable.is_declaration) {
                DagNodeKind::Declaration
            } else {
                DagNodeKind::Callable
            };
            let member_names = if first_callable.is_some() {
                BorrowedMembers::Single([qname_str])
            } else {
                BorrowedMembers::Many(Vec::new())
            };
            nodes.push(BorrowedDagNode {
                id: qname_str,
                kind,
                name: Cow::Borrowed(short),
                qualified_name: display,
                file,
                start_line,
                end_line,
                topo_layer,
                is_test,
                changed: false,
                members: member_names,
                is_initializer: first_callable.is_some_and(is_initializer_callable),
                member_spans: Vec::new(),
                type_kind: None,
            });
            continue;
        }

        let topo_layer = layers.get(comp_idx).copied().unwrap_or(0);
        let scc_id = scc_ids.get(comp_idx).map_or("", Cow::as_ref);
        nodes.push(borrowed_recursive_group_node(
            index, members, scc_id, topo_layer,
        ));
    }

    nodes
}

/// [`recursive_group_node`] as a zero-copy [`BorrowedDagNode`] borrowing from `index`.
fn borrowed_recursive_group_node<'names>(
    index: &'names Workspace,
    members: &[u32],
    scc_id: &'names str,
    topo_layer: u32,
) -> BorrowedDagNode<'names> {
    let mut member_spans: Vec<BorrowedDagMember<'names>> = Vec::with_capacity(members.len());
    let mut all_members_test = !members.is_empty();
    for &cid in members {
        if let Some(callable) = index.callables.get(u32_to_usize(cid)) {
            member_spans.push(BorrowedDagMember {
                id: callable.qualified_name.as_str(),
                kind: member_kind(callable),
                file: index
                    .files
                    .get(callable.file_id.idx())
                    .map_or("", |indexed| indexed.rel_path.as_str()),
                start_line: callable.span.start_line,
                end_line: callable.span.end_line,
                is_initializer: is_initializer_callable(callable),
                type_kind: None,
            });
            all_members_test &= callable.is_test;
        }
    }
    member_spans.sort_unstable_by(|left, right| left.id.cmp(right.id));
    let member_names: Vec<&'names str> = member_spans.iter().map(|member| member.id).collect();

    let representative = group_representative(index, members);
    let file = representative
        .and_then(|callable| index.files.get(callable.file_id.idx()))
        .map_or("", |indexed| indexed.rel_path.as_str());
    BorrowedDagNode {
        id: scc_id,
        kind: DagNodeKind::RecursiveGroup,
        name: Cow::Owned(format!("recursive({})", members.len())),
        qualified_name: Cow::Borrowed(scc_id),
        file,
        start_line: representative.map_or(0, |callable| callable.span.start_line),
        end_line: representative.map_or(0, |callable| callable.span.end_line),
        topo_layer,
        is_test: all_members_test,
        changed: false,
        members: BorrowedMembers::Many(member_names),
        is_initializer: false,
        member_spans,
        type_kind: None,
    }
}

/// Builds zero-copy [`BorrowedDagNode`] entries directly in sorted `DagNode::id` order.
fn build_borrowed_dag_nodes<'names>(
    index: &'names Workspace,
    components: &SccComponents,
    layers: &[u32],
    scc_ids: &'names [Cow<'names, str>],
    scc_order: &[u32],
) -> Vec<BorrowedDagNode<'names>> {
    let display_names = TypeDisplayTable::new(index);
    build_borrowed_dag_nodes_chunk(
        index,
        components,
        layers,
        scc_ids,
        scc_order,
        &display_names,
    )
}

/// Parallel version of [`build_borrowed_dag_nodes`] that splits `scc_order` across worker
/// threads and concatenates chunks in exact `scc_order` order.
fn build_borrowed_dag_nodes_parallel<'names>(
    index: &'names Workspace,
    components: &SccComponents,
    layers: &[u32],
    scc_ids: &'names [Cow<'names, str>],
    scc_order: &[u32],
) -> Vec<BorrowedDagNode<'names>> {
    let display_names = TypeDisplayTable::new(index);
    let workers = thread::available_parallelism()
        .map_or(1, NonZeroUsize::get)
        .min(4)
        .min(scc_order.len().checked_div(8192).unwrap_or(1).max(1));
    if workers <= 1 {
        return build_borrowed_dag_nodes_chunk(
            index,
            components,
            layers,
            scc_ids,
            scc_order,
            &display_names,
        );
    }

    let chunk_size = scc_order.len().div_ceil(workers);
    let chunks: Vec<&[u32]> = scc_order.chunks(chunk_size).collect();
    let Some((first_chunk, rest_chunks)) = chunks.split_first() else {
        return Vec::new();
    };
    let display_ref = &display_names;

    let mut parts: Vec<Vec<BorrowedDagNode<'names>>> = thread::scope(|scope| {
        let mut handles = Vec::with_capacity(rest_chunks.len());
        for &chunk in rest_chunks {
            handles.push(scope.spawn(move || {
                build_borrowed_dag_nodes_chunk(
                    index,
                    components,
                    layers,
                    scc_ids,
                    chunk,
                    display_ref,
                )
            }));
        }
        let first_part = build_borrowed_dag_nodes_chunk(
            index,
            components,
            layers,
            scc_ids,
            first_chunk,
            display_ref,
        );
        let mut collected = Vec::with_capacity(chunks.len());
        collected.push(first_part);
        for handle in handles {
            collected.push(
                handle
                    .join()
                    .unwrap_or_else(|payload| panic::resume_unwind(payload)),
            );
        }
        collected
    });

    let total: usize = parts.iter().map(Vec::len).sum();
    let mut merged = Vec::with_capacity(total);
    for part in &mut parts {
        merged.append(part);
    }
    merged
}

/// Tag kind bits packed into the high 32 bits of a `u64` origin tag during [`EdgeNames::new`].
const TAG_SCC: u64 = 0_u64 << 32_u32;
/// Origin tag for a deduplicated external boundary ID.
const TAG_EXT: u64 = 1_u64 << 32_u32;
/// Origin tag for a callable member qualified name.
const TAG_CALLABLE: u64 = 2_u64 << 32_u32;
/// Mask extracting the 32-bit payload index from an origin tag.
const TAG_INDEX_MASK: u64 = 0xFFFF_FFFF_u64;

/// Every name an edge key can hold (SCC ids, external ids, member qualified names), ranked by
/// string order, so edges keyed by compact `u32` rank merge and sort exactly as they would by
/// name.
struct EdgeNames<'names> {
    /// The distinct names, sorted: a rank indexes this.
    sorted: Vec<&'names str>,
    /// Rank of each SCC's id.
    scc: Vec<u32>,
    /// SCC indices ordered by `DagNode::id` string order (tie-broken by `scc_idx`).
    scc_order: Vec<u32>,
    /// Encoded rank (`0` = `None`, `rank + 1` = `Some(rank)`) of each callable's qualified name,
    /// for callables that can name an edge endpoint.
    callable: Vec<u32>,
    /// `(global_rank, ext_sorted_idx)` for each external hit, parallel to
    /// [`ResolutionOutput::externals`].
    external: Vec<(u32, u32)>,
    /// Exact number of distinct external boundary IDs observed.
    unique_externals: usize,
}

/// Sorts one contiguous per-file run of single-member SCCs in place (skipping the shared file
/// path prefix when every entry starts with it) and updates `single_sorted` at the run boundary.
fn finish_single_scc_file_run(
    single_sccs: &mut [(&str, u32)],
    file_start: usize,
    prefix_len: usize,
    all_match_prefix: bool,
    single_sorted: &mut bool,
) {
    if let Some(run) = single_sccs.get_mut(file_start..)
        && run.len() > 1
    {
        if all_match_prefix {
            run.sort_unstable_by(|left, right| {
                left.0
                    .as_bytes()
                    .get(prefix_len..)
                    .cmp(&right.0.as_bytes().get(prefix_len..))
                    .then_with(|| left.1.cmp(&right.1))
            });
        } else {
            run.sort_unstable_by(|left, right| {
                left.0.cmp(right.0).then_with(|| left.1.cmp(&right.1))
            });
        }
    }
    if *single_sorted
        && file_start > 0
        && let (Some(prev), Some(first)) = (
            single_sccs.get(file_start.saturating_sub(1)),
            single_sccs.get(file_start),
        )
        && prev
            .0
            .cmp(first.0)
            .then_with(|| prev.1.cmp(&first.1))
            .is_gt()
    {
        *single_sorted = false;
    }
}

/// Collects and sorts single-member SCCs by `(id, scc_idx)`.
///
/// Because callables arrive grouped by `FileId`, sorting each file's small run while skipping the
/// shared `rel_path` prefix leaves the full vector sorted whenever file boundaries stay ascending,
/// avoiding a global `O(N log N)` string sort.
fn collect_sorted_single_sccs<'names>(
    index: &'names Workspace,
    components: &SccComponents,
    callable_to_scc: &[u32],
    scc_ids: &'names [Cow<'names, str>],
) -> Vec<(&'names str, u32)> {
    let mut single_sccs: Vec<(&'names str, u32)> = Vec::with_capacity(scc_ids.len());
    let mut cur_file: Option<FileId> = None;
    let mut cur_rel_path = "";
    let mut file_start = 0_usize;
    let mut all_match_prefix = false;
    let mut single_sorted = true;

    for (cid, &scc_u32) in callable_to_scc.iter().enumerate() {
        let comp_idx = u32_to_usize(scc_u32);
        if components.len_of(comp_idx) != 1 {
            continue;
        }
        let Some(id) = scc_ids.get(comp_idx) else {
            continue;
        };
        let file_id = index.callables.get(cid).map(|callable| callable.file_id);
        if file_id != cur_file {
            if single_sccs.len() > file_start {
                finish_single_scc_file_run(
                    &mut single_sccs,
                    file_start,
                    cur_rel_path.len(),
                    all_match_prefix,
                    &mut single_sorted,
                );
            }
            cur_file = file_id;
            cur_rel_path = file_id
                .and_then(|fid| index.files.get(fid.idx()))
                .map_or("", |indexed| indexed.rel_path.as_str());
            file_start = single_sccs.len();
            all_match_prefix = !cur_rel_path.is_empty();
        }
        let name = id.as_ref();
        if all_match_prefix && !name.as_bytes().starts_with(cur_rel_path.as_bytes()) {
            all_match_prefix = false;
        }
        single_sccs.push((name, scc_u32));
    }
    if single_sccs.len() > file_start {
        finish_single_scc_file_run(
            &mut single_sccs,
            file_start,
            cur_rel_path.len(),
            all_match_prefix,
            &mut single_sorted,
        );
    }
    if !single_sorted {
        // `driftsort` exploits the already-sorted per-file runs in near-linear time.
        single_sccs.sort_by(|left, right| left.0.cmp(right.0).then_with(|| left.1.cmp(&right.1)));
    }
    single_sccs
}

/// Stateful accumulator assigning deduplicated string ranks across the two-way merge in
/// [`EdgeNames::new`].
struct RankAssigner<'names> {
    /// Distinct sorted names.
    sorted: Vec<&'names str>,
    /// Rank of each SCC's id.
    scc: Vec<u32>,
    /// SCC indices ordered by `DagNode::id` string order.
    scc_order: Vec<u32>,
    /// Encoded rank (`0` = `None`, `rank + 1` = `Some(rank)`) per callable.
    callable: Vec<u32>,
    /// `(global_rank, ext_sorted_idx)` per unique external ID.
    ext_info: Vec<(u32, u32)>,
    /// Next sequential external-boundary sort index.
    next_ext_sorted: u32,
    /// Rank of the most recently pushed distinct name.
    current_rank: u32,
    /// Most recently pushed distinct name.
    prev_name: Option<&'names str>,
}

impl<'names> RankAssigner<'names> {
    /// Returns the rank for `name`, appending it to `sorted` if distinct from the previous name.
    fn advance_name(&mut self, name: &'names str) -> u32 {
        if self.prev_name != Some(name) {
            self.current_rank = usize_to_u32(self.sorted.len());
            self.sorted.push(name);
            self.prev_name = Some(name);
        }
        self.current_rank
    }

    /// Records a single-member SCC entry from the pre-sorted `single_sccs` stream.
    fn push_single_scc(&mut self, name: &'names str, idx_u32: u32) {
        let rank = self.advance_name(name);
        if let Some(slot) = self.scc.get_mut(u32_to_usize(idx_u32)) {
            *slot = rank;
        }
        self.scc_order.push(idx_u32);
    }

    /// Records a tagged entry (multi-member SCC, external ID, or named callable).
    fn push_tagged(&mut self, name: &'names str, tag: u64) {
        let rank = self.advance_name(name);
        let kind = tag & !TAG_INDEX_MASK;
        let idx_u32 = u32::try_from(tag & TAG_INDEX_MASK).unwrap_or(u32::MAX);
        let idx = u32_to_usize(idx_u32);
        match kind {
            TAG_SCC => {
                if let Some(slot) = self.scc.get_mut(idx) {
                    *slot = rank;
                }
                self.scc_order.push(idx_u32);
            }
            TAG_EXT => {
                if let Some(slot) = self.ext_info.get_mut(idx) {
                    *slot = (rank, self.next_ext_sorted);
                }
                self.next_ext_sorted = self.next_ext_sorted.saturating_add(1);
            }
            _ => {
                if let Some(slot) = self.callable.get_mut(idx) {
                    *slot = encode_member(Some(rank));
                }
            }
        }
    }
}

/// Deduplicated external boundary IDs computed once from [`ResolutionOutput::externals`].
struct DedupedExternals<'names> {
    /// Dense unique-external index (`0..unique_names.len()`) parallel to `externals`.
    raw_indices: Vec<u32>,
    /// Distinct external boundary IDs in first-seen order.
    unique_names: Vec<&'names str>,
}

/// Deduplicates external hit IDs once, assigning dense temporary indices `0..unique_names.len()`.
fn dedup_externals<'names>(externals: &'names [ExternalHit]) -> DedupedExternals<'names> {
    let est_externals = externals.len() >> 2_u32;
    let mut seen_externals: HashMap<&'names str, u32> =
        HashMap::with_capacity_and_hasher(est_externals, FxBuildHasher::default());
    let mut raw_indices: Vec<u32> = Vec::with_capacity(externals.len());
    let mut unique_names: Vec<&'names str> = Vec::with_capacity(est_externals);
    for hit in externals {
        let ext_id = hit.id.as_str();
        let raw_idx = *seen_externals.entry(ext_id).or_insert_with(|| {
            let next = usize_to_u32(unique_names.len());
            unique_names.push(ext_id);
            next
        });
        raw_indices.push(raw_idx);
    }
    DedupedExternals {
        raw_indices,
        unique_names,
    }
}

/// Collects and sorts non-single-SCC tagged names (multi-member SCCs, unique externals, and
/// callables participating in multi-member SCCs or intra-SCC edges).
fn collect_and_sort_other_names<'names>(
    index: &'names Workspace,
    components: &SccComponents,
    callable_to_scc: &[u32],
    scc_ids: &'names [Cow<'names, str>],
    edges: &[ResolvedEdge],
    unique_ext_names: &[&'names str],
) -> Vec<(&'names str, u64)> {
    let num_callables = index.callables.len();
    let num_sccs = scc_ids.len();
    let mut named = vec![false; num_callables];
    let mut named_count: usize = 0;
    let mut multi_scc_count: usize = 0;
    for scc_idx in 0..num_sccs {
        let members = components.members(scc_idx);
        if members.len() > 1 {
            multi_scc_count = multi_scc_count.saturating_add(1);
            for &member in members {
                if let Some(slot) = named.get_mut(u32_to_usize(member))
                    && !*slot
                {
                    *slot = true;
                    named_count = named_count.saturating_add(1);
                }
            }
        }
    }
    for edge in edges {
        let (from, to) = (edge.from.idx(), edge.to.idx());
        if let (Some(&from_scc), Some(&to_scc)) =
            (callable_to_scc.get(from), callable_to_scc.get(to))
            && from_scc == to_scc
        {
            for endpoint in [from, to] {
                if let Some(slot) = named.get_mut(endpoint)
                    && !*slot
                {
                    *slot = true;
                    named_count = named_count.saturating_add(1);
                }
            }
        }
    }

    let other_cap = multi_scc_count
        .saturating_add(unique_ext_names.len())
        .saturating_add(named_count);
    let mut other: Vec<(&'names str, u64)> = Vec::with_capacity(other_cap);
    for (comp_idx, id) in scc_ids.iter().enumerate() {
        if components.len_of(comp_idx) != 1 {
            other.push((id.as_ref(), TAG_SCC | u64::from(usize_to_u32(comp_idx))));
        }
    }
    for (ext_idx, &ext_id) in unique_ext_names.iter().enumerate() {
        other.push((ext_id, TAG_EXT | u64::from(usize_to_u32(ext_idx))));
    }
    for (cid, &is_named) in named.iter().enumerate() {
        if is_named && let Some(callable) = index.callables.get(cid) {
            other.push((
                callable.qualified_name.as_str(),
                TAG_CALLABLE | u64::from(usize_to_u32(cid)),
            ));
        }
    }
    // Every tag in `other` is unique, so `(name, tag)` is a strict total order.
    other.sort_unstable_by(|left, right| left.0.cmp(right.0).then_with(|| left.1.cmp(&right.1)));
    other
}

impl<'names> EdgeNames<'names> {
    /// Ranks the SCC ids, external ids, and the qualified names of callables in a multi-member
    /// SCC or at either end of an intra-SCC edge, without building a reverse string hash map.
    fn new_with_externals(
        index: &'names Workspace,
        components: &SccComponents,
        callable_to_scc: &[u32],
        scc_ids: &'names [Cow<'names, str>],
        edges: &[ResolvedEdge],
        deduped: DedupedExternals<'names>,
        parallel: bool,
    ) -> Self {
        let num_callables = index.callables.len();
        let num_sccs = scc_ids.len();
        let DedupedExternals {
            raw_indices: external_raw,
            unique_names: unique_ext_names,
        } = deduped;
        let unique_externals = unique_ext_names.len();

        let (single_sccs, other) = if parallel {
            thread::scope(|scope| {
                let other_handle = scope.spawn(|| {
                    collect_and_sort_other_names(
                        index,
                        components,
                        callable_to_scc,
                        scc_ids,
                        edges,
                        &unique_ext_names,
                    )
                });
                let single =
                    collect_sorted_single_sccs(index, components, callable_to_scc, scc_ids);
                let built_other = other_handle
                    .join()
                    .unwrap_or_else(|payload| panic::resume_unwind(payload));
                (single, built_other)
            })
        } else {
            let single = collect_sorted_single_sccs(index, components, callable_to_scc, scc_ids);
            let built_other = collect_and_sort_other_names(
                index,
                components,
                callable_to_scc,
                scc_ids,
                edges,
                &unique_ext_names,
            );
            (single, built_other)
        };

        let total_tagged = single_sccs.len().saturating_add(other.len());
        let mut ranks = RankAssigner {
            sorted: Vec::with_capacity(total_tagged),
            scc: vec![u32::MAX; num_sccs],
            scc_order: Vec::with_capacity(num_sccs),
            callable: vec![0; num_callables],
            ext_info: vec![(u32::MAX, u32::MAX); unique_externals],
            next_ext_sorted: 0,
            current_rank: 0,
            prev_name: None,
        };

        let mut si = 0_usize;
        let mut oi = 0_usize;
        while let (Some(&(s_name, s_scc)), Some(&(o_name, o_tag))) =
            (single_sccs.get(si), other.get(oi))
        {
            if s_name
                .cmp(o_name)
                .then_with(|| (TAG_SCC | u64::from(s_scc)).cmp(&o_tag))
                .is_le()
            {
                si = si.saturating_add(1);
                ranks.push_single_scc(s_name, s_scc);
            } else {
                oi = oi.saturating_add(1);
                ranks.push_tagged(o_name, o_tag);
            }
        }
        for &(s_name, s_scc) in single_sccs.get(si..).unwrap_or(&[]) {
            ranks.push_single_scc(s_name, s_scc);
        }
        for &(o_name, o_tag) in other.get(oi..).unwrap_or(&[]) {
            ranks.push_tagged(o_name, o_tag);
        }

        let external: Vec<(u32, u32)> = external_raw
            .into_iter()
            .map(|raw_idx| {
                ranks
                    .ext_info
                    .get(u32_to_usize(raw_idx))
                    .copied()
                    .unwrap_or((u32::MAX, u32::MAX))
            })
            .collect();

        Self {
            sorted: ranks.sorted,
            scc: ranks.scc,
            scc_order: ranks.scc_order,
            callable: ranks.callable,
            external,
            unique_externals,
        }
    }

    /// The borrowed name at `rank`.
    fn str_at(&self, rank: u32) -> &'names str {
        self.sorted.get(u32_to_usize(rank)).copied().unwrap_or("")
    }

    /// The name at `rank`, owned.
    fn name(&self, rank: u32) -> String {
        self.str_at(rank).to_owned()
    }

    /// The encoded member rank (`0` = `None`, `rank + 1` = `Some(rank)`) of `callable`.
    fn encoded_callable(&self, callable: usize) -> u32 {
        self.callable.get(callable).copied().unwrap_or(0)
    }

    /// The ranked qualified name of `callable`, if it can name an edge endpoint.
    fn callable(&self, callable: usize) -> Option<u32> {
        decode_member(self.encoded_callable(callable))
    }
}

/// Encodes an optional member rank into a `u32` preserving `Option<u32>` order (`0` = `None`,
/// `rank + 1` = `Some(rank)`).
const fn encode_member(rank: Option<u32>) -> u32 {
    match rank {
        None => 0,
        Some(val) => val.saturating_add(1),
    }
}

/// Decodes a member rank previously encoded with [`encode_member`].
const fn decode_member(encoded: u32) -> Option<u32> {
    encoded.checked_sub(1)
}

/// Maps [`DispatchKind`] to its declaration-order discriminant for packed key comparison.
const fn dispatch_ord(kind: DispatchKind) -> u64 {
    match kind {
        DispatchKind::Direct => 0,
        DispatchKind::DynamicDispatch => 1,
        DispatchKind::NonVirtual => 2,
        DispatchKind::Override => 3,
        DispatchKind::Bridge => 4,
        DispatchKind::StructField => 5,
        DispatchKind::Embeds => 6,
        DispatchKind::Implements => 7,
        DispatchKind::TypeAlias => 8,
        DispatchKind::Generated => 9,
        DispatchKind::FunctionRef => 10,
    }
}

/// Compact `Copy` edge record scattered into per-`from_id` buckets before in-bucket sort & merge.
#[derive(Clone, Copy)]
struct RawBucketEdge {
    /// Destination node/external rank in [`EdgeNames::sorted`].
    to_id: u32,
    /// 1-based call-site line number.
    line: u32,
    /// Encoded `from_member` rank (`0` = `None`, `rank + 1` = `Some(rank)`).
    from_member: u32,
    /// Encoded `to_member` rank (`0` = `None`, `rank + 1` = `Some(rank)`).
    to_member: u32,
    /// Edge dispatch kind.
    dispatch: DispatchKind,
    /// Why the call site is only possible, or `None` if certain.
    possible: Option<PossibleReason>,
}

impl RawBucketEdge {
    /// Zero-cost placeholder for pre-allocating flat bucket buffers.
    const EMPTY: Self = Self {
        to_id: 0,
        line: 0,
        from_member: 0,
        to_member: 0,
        dispatch: DispatchKind::Direct,
        possible: None,
    };

    /// Packed sort/merge key order-equivalent to `(to, dispatch, from_member, to_member)`.
    fn sort_key(&self) -> (u64, u64) {
        let hi = (u64::from(self.to_id) << 8_u32) | dispatch_ord(self.dispatch);
        let lo = (u64::from(self.from_member) << 32_u32) | u64::from(self.to_member);
        (hi, lo)
    }
}

/// Stable sort for a single `from_id` bucket, using zero-allocation insertion sort for small
/// buckets (the vast majority) and `driftsort` for large buckets.
fn sort_bucket_stable(slice: &mut [RawBucketEdge]) {
    let len = slice.len();
    if len <= 1 {
        return;
    }
    if len == 2 {
        if let (Some(first), Some(second)) = (slice.first(), slice.get(1))
            && second.sort_key() < first.sort_key()
        {
            slice.swap(0, 1);
        }
        return;
    }
    if len <= 16 {
        for idx in 1..len {
            let Some(&val) = slice.get(idx) else {
                break;
            };
            let val_key = val.sort_key();
            let mut pos = idx;
            while pos > 0 {
                let prev = pos.saturating_sub(1);
                let Some(&prev_val) = slice.get(prev) else {
                    break;
                };
                if val_key >= prev_val.sort_key() {
                    break;
                }
                if let Some(slot) = slice.get_mut(pos) {
                    *slot = prev_val;
                }
                pos = prev;
            }
            if pos != idx
                && let Some(slot) = slice.get_mut(pos)
            {
                *slot = val;
            }
        }
        return;
    }
    slice.sort_by_key(RawBucketEdge::sort_key);
}

/// Sorts and merges all raw edges in a single `from_id` bucket and appends the resulting
/// [`DagEdge`]s to `out`.
fn emit_bucket_edges(
    from_str: &str,
    bucket: &mut [RawBucketEdge],
    names: &EdgeNames<'_>,
    out: &mut Vec<DagEdge>,
) {
    if bucket.is_empty() {
        return;
    }
    if bucket.len() == 1 {
        if let Some(edge) = bucket.first() {
            out.push(
                DagEdge::new(
                    from_str.to_owned(),
                    names.name(edge.to_id),
                    edge.dispatch,
                    vec![edge.line],
                )
                .with_possible(edge.possible)
                .with_members(
                    decode_member(edge.from_member).map(|rank| names.name(rank)),
                    decode_member(edge.to_member).map(|rank| names.name(rank)),
                ),
            );
        }
        return;
    }

    sort_bucket_stable(bucket);

    let len = bucket.len();
    let mut start = 0_usize;
    while start < len {
        let Some(&first) = bucket.get(start) else {
            break;
        };
        let key = first.sort_key();
        let mut end = start.saturating_add(1);
        while let Some(next) = bucket.get(end) {
            if next.sort_key() != key {
                break;
            }
            end = end.saturating_add(1);
        }

        let (lines, reason) = if end == start.saturating_add(1) {
            (vec![first.line], first.possible)
        } else {
            let mut certain = first.possible.is_none();
            let mut first_reason = first.possible;
            let mut extra_lines: Vec<u32> = Vec::new();
            for item in bucket.get(start.saturating_add(1)..end).unwrap_or(&[]) {
                if item.line != first.line {
                    extra_lines.push(item.line);
                }
                match item.possible {
                    None => certain = true,
                    Some(why) => {
                        let _first = first_reason.get_or_insert(why);
                    }
                }
            }
            let lines = if extra_lines.is_empty() {
                vec![first.line]
            } else {
                extra_lines.push(first.line);
                extra_lines.sort_unstable();
                extra_lines.dedup();
                extra_lines
            };
            let reason = if certain { None } else { first_reason };
            (lines, reason)
        };

        out.push(
            DagEdge::new(
                from_str.to_owned(),
                names.name(first.to_id),
                first.dispatch,
                lines,
            )
            .with_possible(reason)
            .with_members(
                decode_member(first.from_member).map(|rank| names.name(rank)),
                decode_member(first.to_member).map(|rank| names.name(rank)),
            ),
        );
        start = end;
    }
}

/// Sorts and merges all raw edges in a single `from_id` bucket and appends the resulting
/// zero-copy [`BorrowedDagEdge`]s to `out`.
fn emit_bucket_edges_borrowed<'names>(
    from_str: &'names str,
    bucket: &mut [RawBucketEdge],
    names: &EdgeNames<'names>,
    out: &mut Vec<BorrowedDagEdge<'names>>,
) {
    if bucket.is_empty() {
        return;
    }
    if bucket.len() == 1 {
        if let Some(edge) = bucket.first() {
            out.push(
                BorrowedDagEdge::new(
                    from_str,
                    names.str_at(edge.to_id),
                    edge.dispatch,
                    BorrowedLines::One([edge.line]),
                )
                .with_possible(edge.possible)
                .with_members(
                    decode_member(edge.from_member).map(|rank| names.str_at(rank)),
                    decode_member(edge.to_member).map(|rank| names.str_at(rank)),
                ),
            );
        }
        return;
    }

    sort_bucket_stable(bucket);

    let len = bucket.len();
    let mut start = 0_usize;
    while start < len {
        let Some(&first) = bucket.get(start) else {
            break;
        };
        let key = first.sort_key();
        let mut end = start.saturating_add(1);
        while let Some(next) = bucket.get(end) {
            if next.sort_key() != key {
                break;
            }
            end = end.saturating_add(1);
        }

        let (lines, reason) = if end == start.saturating_add(1) {
            (BorrowedLines::One([first.line]), first.possible)
        } else {
            let mut certain = first.possible.is_none();
            let mut first_reason = first.possible;
            let mut extra_lines: Vec<u32> = Vec::new();
            for item in bucket.get(start.saturating_add(1)..end).unwrap_or(&[]) {
                if item.line != first.line {
                    extra_lines.push(item.line);
                }
                match item.possible {
                    None => certain = true,
                    Some(why) => {
                        let _first = first_reason.get_or_insert(why);
                    }
                }
            }
            let lines = if extra_lines.is_empty() {
                BorrowedLines::One([first.line])
            } else {
                extra_lines.push(first.line);
                extra_lines.sort_unstable();
                extra_lines.dedup();
                BorrowedLines::Many(extra_lines)
            };
            let reason = if certain { None } else { first_reason };
            (lines, reason)
        };

        out.push(
            BorrowedDagEdge::new(from_str, names.str_at(first.to_id), first.dispatch, lines)
                .with_possible(reason)
                .with_members(
                    decode_member(first.from_member).map(|rank| names.str_at(rank)),
                    decode_member(first.to_member).map(|rank| names.str_at(rank)),
                ),
        );
        start = end;
    }
}

/// Output of the two-pass `from_id` bucket scatter shared by owned and borrowed edge builders.
struct ScatteredEdges {
    /// Prefix-sum bucket boundaries indexed by `from_id`.
    counts: Vec<u32>,
    /// Flat raw edge buffer partitioned by `from_id`.
    buf: Vec<RawBucketEdge>,
    /// First index into [`ResolutionOutput::externals`] for each sorted unique external slot.
    ext_hit_indices: Vec<Option<u32>>,
}

/// High bit marking a callable whose SCC has more than one member.
const MULTI_MEMBER_BIT: u32 = 1_u32 << 31_u32;

/// Packs `(scc_tagged, scc_rank)` per callable so both edge-scatter passes do a single cache-line
/// lookup per endpoint instead of chasing `callable_to_scc`, `names.scc`, and `components`.
fn build_callable_edge_info(
    names: &EdgeNames<'_>,
    components: &SccComponents,
    callable_to_scc: &[u32],
) -> Vec<(u32, u32)> {
    let mut callable_info: Vec<(u32, u32)> = Vec::with_capacity(callable_to_scc.len());
    for &scc_u32 in callable_to_scc {
        let scc_idx = u32_to_usize(scc_u32);
        let scc_rank = names.scc.get(scc_idx).copied().unwrap_or(u32::MAX);
        let tagged = if components.len_of(scc_idx) > 1 {
            scc_u32 | MULTI_MEMBER_BIT
        } else {
            scc_u32
        };
        callable_info.push((tagged, scc_rank));
    }
    callable_info
}

/// Two-pass bucket scatter of condensed internal + external edges by `from_id`.
fn scatter_dag_edges(
    names: &EdgeNames<'_>,
    components: &SccComponents,
    callable_to_scc: &[u32],
    resolution: &ResolutionOutput,
) -> ScatteredEdges {
    let callable_info = build_callable_edge_info(names, components, callable_to_scc);

    let num_buckets = names.sorted.len();
    let mut counts: Vec<u32> = vec![0; num_buckets.saturating_add(1)];

    for edge in &resolution.edges {
        if let (Some(&(from_scc, from_id)), Some(&(to_scc, to_id))) = (
            callable_info.get(edge.from.idx()),
            callable_info.get(edge.to.idx()),
        ) && from_scc != to_scc
            && from_id != u32::MAX
            && to_id != u32::MAX
            && let Some(slot) = counts.get_mut(u32_to_usize(from_id).saturating_add(1))
        {
            *slot = slot.saturating_add(1);
        }
    }
    for hit in &resolution.externals {
        if let Some(&(_, from_id)) = callable_info.get(hit.from.idx())
            && from_id != u32::MAX
            && let Some(slot) = counts.get_mut(u32_to_usize(from_id).saturating_add(1))
        {
            *slot = slot.saturating_add(1);
        }
    }

    let mut acc = 0_u32;
    for slot in &mut counts {
        acc = acc.saturating_add(*slot);
        *slot = acc;
    }
    let total_raw = u32_to_usize(acc);

    let mut buf: Vec<RawBucketEdge> = vec![RawBucketEdge::EMPTY; total_raw];

    let member_of = |scc_tagged: u32, callable_idx: usize| -> u32 {
        if (scc_tagged & MULTI_MEMBER_BIT) != 0 {
            names.encoded_callable(callable_idx)
        } else {
            0
        }
    };

    for edge in &resolution.edges {
        if let (Some(&(from_scc, from_id)), Some(&(to_scc, to_id))) = (
            callable_info.get(edge.from.idx()),
            callable_info.get(edge.to.idx()),
        ) && from_scc != to_scc
            && from_id != u32::MAX
            && to_id != u32::MAX
            && let Some(cursor) = counts.get_mut(u32_to_usize(from_id))
        {
            let pos = u32_to_usize(*cursor);
            *cursor = cursor.saturating_add(1);
            if let Some(slot) = buf.get_mut(pos) {
                *slot = RawBucketEdge {
                    to_id,
                    line: edge.line,
                    from_member: member_of(from_scc, edge.from.idx()),
                    to_member: member_of(to_scc, edge.to.idx()),
                    dispatch: edge.dispatch,
                    possible: edge.possible,
                };
            }
        }
    }

    let mut ext_hit_indices: Vec<Option<u32>> = vec![None; names.unique_externals];

    for (hit_idx, (hit, &(hit_id, ext_sorted_idx))) in
        resolution.externals.iter().zip(&names.external).enumerate()
    {
        let Some(&(from_scc, from_id)) = callable_info.get(hit.from.idx()) else {
            continue;
        };
        if from_id == u32::MAX {
            continue;
        }
        if let Some(slot) = ext_hit_indices.get_mut(u32_to_usize(ext_sorted_idx))
            && slot.is_none()
        {
            *slot = Some(usize_to_u32(hit_idx));
        }
        if let Some(cursor) = counts.get_mut(u32_to_usize(from_id)) {
            let pos = u32_to_usize(*cursor);
            *cursor = cursor.saturating_add(1);
            if let Some(slot) = buf.get_mut(pos) {
                *slot = RawBucketEdge {
                    to_id: hit_id,
                    line: hit.line,
                    from_member: member_of(from_scc, hit.from.idx()),
                    to_member: 0,
                    dispatch: hit.dispatch,
                    possible: hit.possible,
                };
            }
        }
    }

    // Restore bucket start offsets in place without cloning `counts`.
    counts.rotate_right(1);
    if let Some(first) = counts.first_mut() {
        *first = 0;
    }

    ScatteredEdges {
        counts,
        buf,
        ext_hit_indices,
    }
}

/// Deduplicates and merges condensed internal + external edges into owned [`DagEdge`]s and
/// [`ExternalBoundary`] entries.
fn build_dag_edges(
    names: &EdgeNames<'_>,
    components: &SccComponents,
    callable_to_scc: &[u32],
    resolution: &ResolutionOutput,
) -> (Vec<DagEdge>, Vec<ExternalBoundary>) {
    let mut scattered = scatter_dag_edges(names, components, callable_to_scc, resolution);
    let num_buckets = names.sorted.len();
    let mut edges = Vec::with_capacity(scattered.buf.len());
    for from_id in 0..num_buckets {
        let start = u32_to_usize(scattered.counts.get(from_id).copied().unwrap_or(0));
        let end = u32_to_usize(
            scattered
                .counts
                .get(from_id.saturating_add(1))
                .copied()
                .unwrap_or(0),
        );
        if end > start
            && let Some(bucket) = scattered.buf.get_mut(start..end)
        {
            let from_str = names.str_at(usize_to_u32(from_id));
            emit_bucket_edges(from_str, bucket, names, &mut edges);
        }
    }

    let external_boundaries: Vec<ExternalBoundary> = scattered
        .ext_hit_indices
        .into_iter()
        .flatten()
        .filter_map(|hit_idx| resolution.externals.get(u32_to_usize(hit_idx)))
        .map(|hit| ExternalBoundary {
            id: hit.id.clone(),
            kind: hit.kind,
            origin: hit.origin.clone(),
            target: hit.target.clone(),
            topo_layer: 0,
        })
        .collect();
    (edges, external_boundaries)
}

/// Deduplicates and merges condensed internal + external edges into zero-copy
/// [`BorrowedDagEdge`]s and [`BorrowedExternalBoundary`] entries.
fn build_borrowed_dag_edges<'names>(
    names: &EdgeNames<'names>,
    components: &SccComponents,
    callable_to_scc: &[u32],
    resolution: &'names ResolutionOutput,
) -> (
    Vec<BorrowedDagEdge<'names>>,
    Vec<BorrowedExternalBoundary<'names>>,
) {
    let mut scattered = scatter_dag_edges(names, components, callable_to_scc, resolution);
    let num_buckets = names.sorted.len();
    let mut edges = Vec::with_capacity(scattered.buf.len());
    for from_id in 0..num_buckets {
        let start = u32_to_usize(scattered.counts.get(from_id).copied().unwrap_or(0));
        let end = u32_to_usize(
            scattered
                .counts
                .get(from_id.saturating_add(1))
                .copied()
                .unwrap_or(0),
        );
        if end > start
            && let Some(bucket) = scattered.buf.get_mut(start..end)
        {
            let from_str = names.str_at(usize_to_u32(from_id));
            emit_bucket_edges_borrowed(from_str, bucket, names, &mut edges);
        }
    }

    let external_boundaries = build_borrowed_external_boundaries(
        scattered.ext_hit_indices,
        resolution.externals.as_slice(),
    );
    (edges, external_boundaries)
}

/// Parallel version of [`build_borrowed_dag_edges`] that fans out per-`from_id` bucket sorting
/// and merging across worker threads while preserving exact deterministic edge ordering.
fn build_borrowed_dag_edges_parallel<'names>(
    names: &EdgeNames<'names>,
    components: &SccComponents,
    callable_to_scc: &[u32],
    resolution: &'names ResolutionOutput,
) -> (
    Vec<BorrowedDagEdge<'names>>,
    Vec<BorrowedExternalBoundary<'names>>,
) {
    let mut scattered = scatter_dag_edges(names, components, callable_to_scc, resolution);
    let total_raw = scattered.buf.len();
    let num_buckets = names.sorted.len();
    let workers = thread::available_parallelism()
        .map_or(1, NonZeroUsize::get)
        .min(total_raw.checked_div(8192).unwrap_or(1).max(1));

    if workers <= 1 || num_buckets == 0 {
        let mut edges = Vec::with_capacity(total_raw);
        for from_id in 0..num_buckets {
            let start = u32_to_usize(scattered.counts.get(from_id).copied().unwrap_or(0));
            let end = u32_to_usize(
                scattered
                    .counts
                    .get(from_id.saturating_add(1))
                    .copied()
                    .unwrap_or(0),
            );
            if end > start
                && let Some(bucket) = scattered.buf.get_mut(start..end)
            {
                let from_str = names.str_at(usize_to_u32(from_id));
                emit_bucket_edges_borrowed(from_str, bucket, names, &mut edges);
            }
        }
        let external_boundaries = build_borrowed_external_boundaries(
            scattered.ext_hit_indices,
            resolution.externals.as_slice(),
        );
        return (edges, external_boundaries);
    }

    // Partition `0..num_buckets` into contiguous ranges balanced by raw edge count using
    // binary search on the monotonic `scattered.counts` prefix sums.
    let mut split_buckets: Vec<usize> = Vec::with_capacity(workers.saturating_add(1));
    split_buckets.push(0);
    for worker_idx in 1..workers {
        let target_edge = usize_to_u32(
            total_raw
                .saturating_mul(worker_idx)
                .checked_div(workers)
                .unwrap_or(total_raw),
        );
        let bucket_idx = scattered.counts.partition_point(|&off| off < target_edge);
        let clamped = bucket_idx.min(num_buckets);
        if split_buckets.last().copied().unwrap_or(0) < clamped {
            split_buckets.push(clamped);
        }
    }
    if split_buckets.last().copied().unwrap_or(0) < num_buckets {
        split_buckets.push(num_buckets);
    }

    // Split `scattered.buf` into disjoint mutable slices matching each bucket range.
    let mut tasks: Vec<(usize, usize, usize, &mut [RawBucketEdge])> =
        Vec::with_capacity(split_buckets.len().saturating_sub(1));
    let mut rem_buf = scattered.buf.as_mut_slice();
    let mut consumed = 0_usize;
    for pair in split_buckets.windows(2) {
        let (Some(&b_start), Some(&b_end)) = (pair.first(), pair.get(1)) else {
            continue;
        };
        let end_off = u32_to_usize(scattered.counts.get(b_end).copied().unwrap_or(0));
        let take = end_off.saturating_sub(consumed).min(rem_buf.len());
        let (chunk_buf, tail) = rem_buf.split_at_mut(take);
        tasks.push((b_start, b_end, consumed, chunk_buf));
        consumed = consumed.saturating_add(take);
        rem_buf = tail;
    }

    let counts_ref = scattered.counts.as_slice();
    let mut parts: Vec<Vec<BorrowedDagEdge<'names>>> = thread::scope(|scope| {
        let mut iter = tasks.into_iter();
        let Some(first_task) = iter.next() else {
            return Vec::new();
        };
        let mut handles = Vec::new();
        for (b_start, b_end, base_off, chunk_buf) in iter {
            handles.push(scope.spawn(move || {
                emit_bucket_range_borrowed(b_start, b_end, base_off, chunk_buf, counts_ref, names)
            }));
        }
        let (b_start, b_end, base_off, chunk_buf) = first_task;
        let first_part =
            emit_bucket_range_borrowed(b_start, b_end, base_off, chunk_buf, counts_ref, names);
        let mut collected = Vec::with_capacity(handles.len().saturating_add(1));
        collected.push(first_part);
        for handle in handles {
            collected.push(
                handle
                    .join()
                    .unwrap_or_else(|payload| panic::resume_unwind(payload)),
            );
        }
        collected
    });

    let total_edges: usize = parts.iter().map(Vec::len).sum();
    let mut edges = Vec::with_capacity(total_edges);
    for part in &mut parts {
        edges.append(part);
    }

    let external_boundaries = build_borrowed_external_boundaries(
        scattered.ext_hit_indices,
        resolution.externals.as_slice(),
    );
    (edges, external_boundaries)
}

/// Emits all merged [`BorrowedDagEdge`]s for buckets `b_start..b_end` from their disjoint slice.
fn emit_bucket_range_borrowed<'names>(
    b_start: usize,
    b_end: usize,
    base_off: usize,
    chunk_buf: &mut [RawBucketEdge],
    counts: &[u32],
    names: &EdgeNames<'names>,
) -> Vec<BorrowedDagEdge<'names>> {
    let mut out = Vec::with_capacity(chunk_buf.len());
    for from_id in b_start..b_end {
        let start =
            u32_to_usize(counts.get(from_id).copied().unwrap_or(0)).saturating_sub(base_off);
        let end = u32_to_usize(counts.get(from_id.saturating_add(1)).copied().unwrap_or(0))
            .saturating_sub(base_off);
        if end > start
            && let Some(bucket) = chunk_buf.get_mut(start..end)
        {
            let from_str = names.str_at(usize_to_u32(from_id));
            emit_bucket_edges_borrowed(from_str, bucket, names, &mut out);
        }
    }
    out
}

/// Materializes sorted zero-copy [`BorrowedExternalBoundary`] entries from first-seen hit indices.
fn build_borrowed_external_boundaries(
    ext_hit_indices: Vec<Option<u32>>,
    externals: &[ExternalHit],
) -> Vec<BorrowedExternalBoundary<'_>> {
    ext_hit_indices
        .into_iter()
        .flatten()
        .filter_map(|hit_idx| externals.get(u32_to_usize(hit_idx)))
        .map(|hit| BorrowedExternalBoundary {
            id: hit.id.as_str(),
            kind: hit.kind,
            origin: hit.origin.as_str(),
            target: hit.target.as_str(),
            topo_layer: 0,
        })
        .collect()
}

/// Call sites merged into one intra-SCC [`DagEdge`]: certain if any site is certain.
struct EdgeSites {
    /// Additional 1-based call-site lines beyond `first_line` (empty for single-site edges).
    extra_lines: Vec<u32>,
    /// First 1-based call-site line.
    first_line: u32,
    /// Whether some site is certain.
    certain: bool,
    /// The first reason a site is only possible.
    reason: Option<PossibleReason>,
}

impl EdgeSites {
    /// Starts an edge from its first call site without heap allocation.
    const fn single(line: u32, possible: Option<PossibleReason>) -> Self {
        Self {
            extra_lines: Vec::new(),
            first_line: line,
            certain: possible.is_none(),
            reason: possible,
        }
    }

    /// Adds a call site (`possible` = why it is not certain).
    fn add(&mut self, line: u32, possible: Option<PossibleReason>) {
        if line != self.first_line {
            self.extra_lines.push(line);
        }
        match possible {
            None => self.certain = true,
            Some(why) => {
                let _first = self.reason.get_or_insert(why);
            }
        }
    }

    /// The merged owned edge.
    fn into_edge(mut self, from: String, to: String, dispatch: DispatchKind) -> DagEdge {
        let lines = if self.extra_lines.is_empty() {
            vec![self.first_line]
        } else {
            self.extra_lines.push(self.first_line);
            self.extra_lines.sort_unstable();
            self.extra_lines.dedup();
            self.extra_lines
        };
        let reason = if self.certain { None } else { self.reason };
        DagEdge::new(from, to, dispatch, lines).with_possible(reason)
    }

    /// The merged zero-copy borrowed edge.
    fn into_borrowed_edge<'names>(
        mut self,
        from: &'names str,
        to: &'names str,
        dispatch: DispatchKind,
    ) -> BorrowedDagEdge<'names> {
        let lines = if self.extra_lines.is_empty() {
            BorrowedLines::One([self.first_line])
        } else {
            self.extra_lines.push(self.first_line);
            self.extra_lines.sort_unstable();
            self.extra_lines.dedup();
            BorrowedLines::Many(self.extra_lines)
        };
        let reason = if self.certain { None } else { self.reason };
        BorrowedDagEdge::new(from, to, dispatch, lines).with_possible(reason)
    }
}

/// Collects and sorts raw intra-SCC edge site groups shared by owned and borrowed builders.
fn collect_intra_scc_entries(
    names: &EdgeNames<'_>,
    callable_to_scc: &[u32],
    resolution: &ResolutionOutput,
) -> Vec<((u32, u32, DispatchKind), EdgeSites)> {
    let mut edge_map: HashMap<(u32, u32, DispatchKind), EdgeSites> = HashMap::default();
    for edge in &resolution.edges {
        if let (Some(&from_scc), Some(&to_scc)) = (
            callable_to_scc.get(edge.from.idx()),
            callable_to_scc.get(edge.to.idx()),
        ) && from_scc == to_scc
            && let (Some(from), Some(to)) = (
                names.callable(edge.from.idx()),
                names.callable(edge.to.idx()),
            )
        {
            let _: &mut EdgeSites = edge_map
                .entry((from, to, edge.dispatch))
                .and_modify(|sites| sites.add(edge.line, edge.possible))
                .or_insert_with(|| EdgeSites::single(edge.line, edge.possible));
        }
    }
    let mut entries: Vec<((u32, u32, DispatchKind), EdgeSites)> = edge_map.into_iter().collect();
    entries.sort_unstable_by_key(|(key, _)| *key);
    entries
}

/// Collects member-level edges whose endpoints share an SCC (self-recursion included).
fn build_intra_scc_edges(
    names: &EdgeNames<'_>,
    callable_to_scc: &[u32],
    resolution: &ResolutionOutput,
) -> Vec<DagEdge> {
    collect_intra_scc_entries(names, callable_to_scc, resolution)
        .into_iter()
        .map(|((from, to, dispatch), sites)| {
            sites.into_edge(names.name(from), names.name(to), dispatch)
        })
        .collect()
}

/// Collects zero-copy member-level edges whose endpoints share an SCC (self-recursion included).
fn build_borrowed_intra_scc_edges<'names>(
    names: &EdgeNames<'names>,
    callable_to_scc: &[u32],
    resolution: &ResolutionOutput,
) -> Vec<BorrowedDagEdge<'names>> {
    collect_intra_scc_entries(names, callable_to_scc, resolution)
        .into_iter()
        .map(|((from, to, dispatch), sites)| {
            sites.into_borrowed_edge(names.str_at(from), names.str_at(to), dispatch)
        })
        .collect()
}

/// Converts a `u32` graph index to `usize` without lossy `as` casts.
fn u32_to_usize(val: u32) -> usize {
    usize::try_from(val).unwrap_or(usize::MAX)
}

/// Converts a `usize` graph index to `u32`, saturating on overflow.
fn usize_to_u32(val: usize) -> u32 {
    u32::try_from(val).unwrap_or(u32::MAX)
}

/// Packed per-node Tarjan DFS state (8 bytes) so `index`, `on_stack`, and `lowlink` live on a
/// single cache line during random graph traversal.
#[derive(Clone, Copy)]
struct TarjanNode {
    /// `UNVISITED` before visit, `index | ON_STACK_BIT` while on the stack, `index` after pop.
    index_and_flag: u32,
    /// Current Tarjan lowlink value.
    lowlink: u32,
}

impl TarjanNode {
    /// Sentinel indicating the node has not been visited yet.
    const UNVISITED: u32 = u32::MAX;
    /// High bit set while the node is on Tarjan's active stack.
    const ON_STACK_BIT: u32 = 1_u32 << 31_u32;
    /// Mask extracting the 31-bit discovery index.
    const INDEX_MASK: u32 = !Self::ON_STACK_BIT;

    /// Initial unvisited node state.
    const EMPTY: Self = Self {
        index_and_flag: Self::UNVISITED,
        lowlink: 0,
    };
}

/// Iterative Tarjan SCC producing `(num_components, component_of)` in reverse topological order
/// without allocating per-component `Vec`s.
fn tarjan_scc_map(num_nodes: usize, adj: &CsrGraph) -> (usize, Vec<u32>) {
    let stack_cap = num_nodes.min(1024);
    let mut next_index = 0_u32;
    let mut num_components = 0_u32;
    let mut state: Vec<TarjanNode> = vec![TarjanNode::EMPTY; num_nodes];
    let mut component_of: Vec<u32> = vec![0; num_nodes];
    let mut stack: Vec<u32> = Vec::with_capacity(stack_cap);
    // `(node, next_target_pos, end_target_pos)` into `adj.targets`.
    let mut frames: Vec<(usize, u32, u32)> = Vec::with_capacity(stack_cap);

    for root in 0..num_nodes {
        if state
            .get(root)
            .map_or(TarjanNode::UNVISITED, |entry| entry.index_and_flag)
            != TarjanNode::UNVISITED
        {
            continue;
        }
        let idx = next_index;
        next_index = next_index.saturating_add(1);
        if let Some(slot) = state.get_mut(root) {
            slot.index_and_flag = idx | TarjanNode::ON_STACK_BIT;
            slot.lowlink = idx;
        }
        stack.push(usize_to_u32(root));
        let root_start = adj.offsets.get(root).copied().unwrap_or(0);
        let root_end = adj
            .offsets
            .get(root.saturating_add(1))
            .copied()
            .unwrap_or(root_start);
        frames.push((root, root_start, root_end));

        while let Some(frame) = frames.last_mut() {
            let (node, pos, end) = *frame;
            if pos < end {
                frame.1 = pos.saturating_add(1);
                let Some(&neighbor_u32) = adj.targets.get(u32_to_usize(pos)) else {
                    continue;
                };
                let neighbor = u32_to_usize(neighbor_u32);
                let neighbor_flag = state
                    .get(neighbor)
                    .map_or(TarjanNode::UNVISITED, |entry| entry.index_and_flag);
                if neighbor_flag == TarjanNode::UNVISITED {
                    let n_idx = next_index;
                    next_index = next_index.saturating_add(1);
                    if let Some(slot) = state.get_mut(neighbor) {
                        slot.index_and_flag = n_idx | TarjanNode::ON_STACK_BIT;
                        slot.lowlink = n_idx;
                    }
                    stack.push(neighbor_u32);
                    let n_start = adj.offsets.get(neighbor).copied().unwrap_or(0);
                    let n_end = adj
                        .offsets
                        .get(neighbor.saturating_add(1))
                        .copied()
                        .unwrap_or(n_start);
                    frames.push((neighbor, n_start, n_end));
                    continue;
                }
                if (neighbor_flag & TarjanNode::ON_STACK_BIT) != 0 {
                    let neighbor_idx = neighbor_flag & TarjanNode::INDEX_MASK;
                    if let Some(node_state) = state.get_mut(node) {
                        node_state.lowlink = node_state.lowlink.min(neighbor_idx);
                    }
                }
                continue;
            }

            let _: Option<(usize, u32, u32)> = frames.pop();
            let (node_idx, node_low) =
                state.get(node).map_or((TarjanNode::UNVISITED, 0), |entry| {
                    (entry.index_and_flag & TarjanNode::INDEX_MASK, entry.lowlink)
                });
            if node_low == node_idx {
                let comp_id = num_components;
                num_components = num_components.saturating_add(1);
                let node_u32 = usize_to_u32(node);
                while let Some(member_u32) = stack.pop() {
                    let member = u32_to_usize(member_u32);
                    if let Some(slot) = state.get_mut(member) {
                        slot.index_and_flag &= TarjanNode::INDEX_MASK;
                    }
                    if let Some(slot) = component_of.get_mut(member) {
                        *slot = comp_id;
                    }
                    if member_u32 == node_u32 {
                        break;
                    }
                }
            }
            if let Some(&(parent, _, _)) = frames.last()
                && let Some(parent_state) = state.get_mut(parent)
            {
                parent_state.lowlink = parent_state.lowlink.min(node_low);
            }
        }
    }

    (u32_to_usize(num_components), component_of)
}

/// Iterative Tarjan SCC over the union of two [`CsrGraph`]s without materializing a combined CSR.
fn tarjan_scc_map_combined(
    num_nodes: usize,
    primary: &CsrGraph,
    secondary: &CsrGraph,
) -> (usize, Vec<u32>) {
    tarjan_scc_map_with(num_nodes, |node, pos| {
        let first = primary.neighbors(node);
        if let Some(&neighbor) = first.get(pos) {
            Some(neighbor)
        } else {
            secondary
                .neighbors(node)
                .get(pos.saturating_sub(first.len()))
                .copied()
        }
    })
}

/// Core iterative Tarjan SCC returning `(num_components, component_of)` with zero per-SCC heap
/// allocations.
fn tarjan_scc_map_with<F>(num_nodes: usize, mut next_neighbor: F) -> (usize, Vec<u32>)
where
    F: FnMut(usize, usize) -> Option<u32>,
{
    const UNVISITED: u32 = u32::MAX;

    let stack_cap = num_nodes.min(1024);
    let mut next_index = 0_u32;
    let mut num_components = 0_u32;
    let mut indices: Vec<u32> = vec![UNVISITED; num_nodes];
    let mut lowlink: Vec<u32> = vec![0; num_nodes];
    let mut on_stack: Vec<bool> = vec![false; num_nodes];
    let mut component_of: Vec<u32> = vec![0; num_nodes];
    let mut stack: Vec<u32> = Vec::with_capacity(stack_cap);
    let mut frames: Vec<(usize, usize)> = Vec::with_capacity(stack_cap);

    for root in 0..num_nodes {
        if indices.get(root).copied().unwrap_or(UNVISITED) != UNVISITED {
            continue;
        }
        let idx = next_index;
        next_index = next_index.saturating_add(1);
        if let Some(slot) = indices.get_mut(root) {
            *slot = idx;
        }
        if let Some(slot) = lowlink.get_mut(root) {
            *slot = idx;
        }
        stack.push(usize_to_u32(root));
        if let Some(slot) = on_stack.get_mut(root) {
            *slot = true;
        }
        frames.push((root, 0));

        while let Some(frame) = frames.last_mut() {
            let (node, position) = *frame;
            if let Some(neighbor_u32) = next_neighbor(node, position) {
                let neighbor = u32_to_usize(neighbor_u32);
                frame.1 = position.saturating_add(1);
                let neighbor_idx = indices.get(neighbor).copied().unwrap_or(UNVISITED);
                if neighbor_idx == UNVISITED {
                    let n_idx = next_index;
                    next_index = next_index.saturating_add(1);
                    if let Some(slot) = indices.get_mut(neighbor) {
                        *slot = n_idx;
                    }
                    if let Some(slot) = lowlink.get_mut(neighbor) {
                        *slot = n_idx;
                    }
                    stack.push(neighbor_u32);
                    if let Some(slot) = on_stack.get_mut(neighbor) {
                        *slot = true;
                    }
                    frames.push((neighbor, 0));
                    continue;
                }
                if on_stack.get(neighbor).copied().unwrap_or(false)
                    && let Some(node_low) = lowlink.get_mut(node)
                {
                    *node_low = (*node_low).min(neighbor_idx);
                }
                continue;
            }

            let _: Option<(usize, usize)> = frames.pop();
            let node_low = lowlink.get(node).copied().unwrap_or(0);
            if node_low == indices.get(node).copied().unwrap_or(UNVISITED) {
                let comp_id = num_components;
                num_components = num_components.saturating_add(1);
                let node_u32 = usize_to_u32(node);
                while let Some(member_u32) = stack.pop() {
                    let member = u32_to_usize(member_u32);
                    if let Some(slot) = on_stack.get_mut(member) {
                        *slot = false;
                    }
                    if let Some(slot) = component_of.get_mut(member) {
                        *slot = comp_id;
                    }
                    if member_u32 == node_u32 {
                        break;
                    }
                }
            }
            if let Some(&(parent, _)) = frames.last()
                && let Some(parent_low) = lowlink.get_mut(parent)
            {
                *parent_low = (*parent_low).min(node_low);
            }
        }
    }

    (u32_to_usize(num_components), component_of)
}

/// Iterative post-order DFS returning a callees-first topological order over `call_adj` plus
/// acyclic edges of `static_adj` (those crossing `cycle_of` boundaries).
fn topo_order_filtered(
    num_nodes: usize,
    call_adj: &CsrGraph,
    static_adj: &CsrGraph,
    cycle_of: &[u32],
) -> Vec<u32> {
    let mut visited: Vec<bool> = vec![false; num_nodes];
    let mut order: Vec<u32> = Vec::with_capacity(num_nodes);
    let mut frames: Vec<(usize, usize)> = Vec::with_capacity(num_nodes.min(1024));

    for root in 0..num_nodes {
        if visited.get(root).copied().unwrap_or(true) {
            continue;
        }
        if let Some(slot) = visited.get_mut(root) {
            *slot = true;
        }
        frames.push((root, 0));

        while let Some(frame) = frames.last_mut() {
            let (node, position) = *frame;
            let call_neighbors = call_adj.neighbors(node);
            let next_neighbor = if let Some(&neighbor) = call_neighbors.get(position) {
                frame.1 = position.saturating_add(1);
                Some(neighbor)
            } else {
                let static_pos = position.saturating_sub(call_neighbors.len());
                let static_neighbors = static_adj.neighbors(node);
                let from_cycle = cycle_of.get(node).copied();
                let mut cursor = static_pos;
                let mut found = None;
                while let Some(&neighbor) = static_neighbors.get(cursor) {
                    cursor = cursor.saturating_add(1);
                    if cycle_of.get(u32_to_usize(neighbor)).copied() != from_cycle {
                        found = Some(neighbor);
                        break;
                    }
                }
                frame.1 = call_neighbors.len().saturating_add(cursor);
                found
            };

            if let Some(neighbor_u32) = next_neighbor {
                let neighbor = u32_to_usize(neighbor_u32);
                if !visited.get(neighbor).copied().unwrap_or(true) {
                    if let Some(slot) = visited.get_mut(neighbor) {
                        *slot = true;
                    }
                    frames.push((neighbor, 0));
                }
                continue;
            }

            let _: Option<(usize, usize)> = frames.pop();
            order.push(usize_to_u32(node));
        }
    }

    order
}

#[cfg(test)]
mod tests {
    use super::*;
    use uhdiff_hir::edge::ExternalKind;
    use uhdiff_hir::ids::CallableId;

    /// One opaque call site, as the resolver records it.
    fn opaque_step(file: &str, line: u32, expression: &str, head: &str) -> OpaqueChain {
        OpaqueChain {
            file: file.to_owned(),
            line,
            expression: expression.to_owned(),
            head: head.to_owned(),
            kind: ExternalKind::Dependency,
            calls: 1,
        }
    }

    #[test]
    fn opaque_call_sites_condense_into_one_entry_per_chain() {
        let mut steps = vec![
            // Java-style links (arguments dropped), given out of order.
            opaque_step(
                "T.java",
                9,
                "mvc.perform().andExpect().andExpect()",
                "ext::m.perform",
            ),
            opaque_step("T.java", 9, "mvc.perform().andExpect()", "ext::m.perform"),
            // Go-style links: an earlier link is written with its arguments in a later one.
            opaque_step("a.go", 4, "r.On(\"Find\", p).Return(p).Once()", "ext::t.On"),
            opaque_step("a.go", 4, "r.On(\"Find\", p).Return()", "ext::t.On"),
            // A second chain on the same line, and the same expression on another line.
            opaque_step("a.go", 4, "s.Get().Do()", "ext::t.Get"),
            opaque_step("a.go", 7, "r.On(\"Find\", p).Return()", "ext::t.On"),
            // A sibling call on the same root is no step of the other.
            opaque_step("b.py", 2, "made.go()", "ext::t.make"),
            opaque_step("b.py", 2, "made.gone()", "ext::t.make"),
        ];
        let mut expected = [
            ("T.java", 9, "mvc.perform().andExpect().andExpect()", 2_u32),
            ("a.go", 4, "r.On(\"Find\", p).Return(p).Once()", 2),
            ("a.go", 4, "s.Get().Do()", 1),
            ("a.go", 7, "r.On(\"Find\", p).Return()", 1),
            ("b.py", 2, "made.go()", 1),
            ("b.py", 2, "made.gone()", 1),
        ];
        expected.sort_unstable();
        condense_opaque_chains(&mut steps);
        let shape = |chains: &[OpaqueChain]| -> Vec<(String, u32, String, u32)> {
            chains
                .iter()
                .map(|chain| {
                    (
                        chain.file.clone(),
                        chain.line,
                        chain.expression.clone(),
                        chain.calls,
                    )
                })
                .collect()
        };
        let want: Vec<(String, u32, String, u32)> = expected
            .iter()
            .map(|&(file, line, expression, calls)| {
                (file.to_owned(), line, expression.to_owned(), calls)
            })
            .collect();
        assert_eq!(shape(&steps), want);
        // Condensing chains again changes nothing, and input order does not matter.
        let mut again = steps.clone();
        again.reverse();
        condense_opaque_chains(&mut again);
        assert_eq!(again, steps);
    }

    #[test]
    fn bucket_emit_dag_edges_sorts_merges_and_preserves_first_reason() {
        let owned_names: Vec<String> = (0_u32..40).map(|num| format!("node_{num:03}")).collect();
        let sorted: Vec<&str> = owned_names.iter().map(String::as_str).collect();
        let names = EdgeNames {
            sorted,
            scc: Vec::new(),
            scc_order: Vec::new(),
            callable: Vec::new(),
            external: Vec::new(),
            unique_externals: 0,
        };

        let mut bucket = vec![
            RawBucketEdge {
                to_id: 5,
                line: 10,
                from_member: 0,
                to_member: 0,
                dispatch: DispatchKind::Direct,
                possible: Some(PossibleReason::DispatchNoEvidence),
            },
            RawBucketEdge {
                to_id: 2,
                line: 20,
                from_member: 0,
                to_member: 0,
                dispatch: DispatchKind::DynamicDispatch,
                possible: Some(PossibleReason::DispatchNoEvidence),
            },
            RawBucketEdge {
                to_id: 5,
                line: 10,
                from_member: 0,
                to_member: 0,
                dispatch: DispatchKind::Direct,
                possible: Some(PossibleReason::DispatchNoEvidence),
            },
            RawBucketEdge {
                to_id: 5,
                line: 5,
                from_member: 0,
                to_member: 0,
                dispatch: DispatchKind::Direct,
                possible: None,
            },
            RawBucketEdge {
                to_id: 2,
                line: 15,
                from_member: 0,
                to_member: 0,
                dispatch: DispatchKind::DynamicDispatch,
                possible: Some(PossibleReason::FallbackNameMatch),
            },
        ];

        let mut borrowed_bucket = bucket.clone();
        let mut emitted = Vec::new();
        emit_bucket_edges("node_000", &mut bucket, &names, &mut emitted);

        assert_eq!(emitted.len(), 2);
        assert_eq!(emitted[0].from, "node_000");
        assert_eq!(emitted[0].to, "node_002");
        assert_eq!(emitted[0].dispatch, DispatchKind::DynamicDispatch);
        assert_eq!(emitted[0].call_lines, vec![15, 20]);
        assert_eq!(emitted[0].reason, Some(PossibleReason::DispatchNoEvidence));

        assert_eq!(emitted[1].from, "node_000");
        assert_eq!(emitted[1].to, "node_005");
        assert_eq!(emitted[1].dispatch, DispatchKind::Direct);
        assert_eq!(emitted[1].call_lines, vec![5, 10]);
        assert!(emitted[1].reason.is_none());

        let mut borrowed_emitted = Vec::new();
        emit_bucket_edges_borrowed(
            "node_000",
            &mut borrowed_bucket,
            &names,
            &mut borrowed_emitted,
        );
        let expected_from_owned = Dag {
            edges: emitted,
            ..Dag::default()
        };
        assert_eq!(
            borrowed_emitted,
            BorrowedDag::from_owned(&expected_from_owned).edges
        );
    }

    /// One call into an external boundary, as the resolver records it.
    fn hit(from: u32, target: &str, origin: &str, kind: ExternalKind) -> ExternalHit {
        ExternalHit {
            from: CallableId(from),
            id: format!("ext::{target}"),
            kind,
            origin: origin.to_owned(),
            target: target.to_owned(),
            line: 1,
            dispatch: DispatchKind::Direct,
            possible: None,
        }
    }

    /// PIPE3-R1: the origin and kind of a boundary do not depend on the order of the calls
    /// into it: the shortest origin any of them reports is the boundary's.
    #[test]
    fn a_boundary_has_one_origin_whatever_the_order_of_the_calls_into_it() {
        let calls = [
            hit(0, "time.Time.UTC", "time.Time", ExternalKind::Stdlib),
            hit(1, "time.Time.UTC", "time", ExternalKind::Stdlib),
            hit(2, "time.Unix", "time", ExternalKind::Stdlib),
            hit(
                3,
                "bytes.Buffer.String",
                "bytes.Buffer",
                ExternalKind::Stdlib,
            ),
            hit(4, "lib.run", "lib", ExternalKind::Dependency),
            hit(5, "lib.run", "lib", ExternalKind::Stdlib),
        ];
        let origins = |order: &[usize]| {
            let mut hits: Vec<ExternalHit> = order.iter().map(|&at| calls[at].clone()).collect();
            canonicalize_boundary_metadata(&mut hits);
            let mut seen: Vec<(String, String, ExternalKind)> = hits
                .into_iter()
                .map(|found| (found.id, found.origin, found.kind))
                .collect();
            seen.sort_by(|left, right| (&left.0, &left.1).cmp(&(&right.0, &right.1)));
            seen.dedup();
            seen
        };
        let forward = origins(&[0, 1, 2, 3, 4, 5]);
        assert_eq!(forward, origins(&[5, 4, 3, 2, 1, 0]));
        assert_eq!(forward, origins(&[1, 0, 5, 2, 4, 3]));
        assert_eq!(
            forward,
            vec![
                // Reported one way only: kept as reported.
                (
                    "ext::bytes.Buffer.String".to_owned(),
                    "bytes.Buffer".to_owned(),
                    ExternalKind::Stdlib
                ),
                (
                    "ext::lib.run".to_owned(),
                    "lib".to_owned(),
                    ExternalKind::Stdlib
                ),
                (
                    "ext::time.Time.UTC".to_owned(),
                    "time".to_owned(),
                    ExternalKind::Stdlib
                ),
                (
                    "ext::time.Unix".to_owned(),
                    "time".to_owned(),
                    ExternalKind::Stdlib
                ),
            ]
        );
    }

    /// PIPE3-3: a call target names a skipped file when it begins with the tail of the file's
    /// path or of its directory, and names more than that tail.
    #[test]
    fn a_target_names_a_skipped_file_by_the_tail_of_its_path() {
        let names = |target: &str, path: &str| {
            let tokens: Vec<&str> = target
                .split(['.', '/', ':'])
                .filter(|token| !token.is_empty())
                .collect();
            let stem: Vec<&str> = path.split('/').collect();
            target_begins_with_path_tail(&tokens, &stem)
        };
        assert!(names("gen.big.g0", "gen/big"));
        assert!(names("p.L.f", "src/main/java/p/L"));
        assert!(names("big.G0", "g/big/big"));
        assert!(names("crate::gen::big::g0", "src/crate/gen/big"));
        // Another module, another package, or the path itself with nothing called in it.
        assert!(!names("requests.get", "gen/big"));
        assert!(!names("gen.small.g0", "other/big"));
        assert!(!names("big", "gen/big"));
        assert!(!names("g0", "gen/big"));
        // `big` called in the package directory `gen`, one of whose files is skipped.
        assert!(names("gen.big", "gen/big"));
    }
}
