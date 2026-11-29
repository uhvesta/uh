//! 4-stage static call resolution over [`Workspace`].

#![expect(
    clippy::exhaustive_structs,
    reason = "internal workspace data types matched and constructed across uhdiff crates"
)]

use alloc::borrow::Cow;
use alloc::collections::{BTreeMap, BTreeSet};
use core::cell::{Cell, RefCell};
use core::iter;
use core::mem;
use core::num::NonZeroUsize;
use core::sync::atomic::{AtomicUsize, Ordering};
use std::panic;
use std::thread;

use crate::types::{
    LookupHint, ResolvedType, RootHints, declared_type_text, find_binding_in_scope,
    find_external_or_generated_prefix, find_function_values_in_scope, imports_item_as,
    marks_path_qualifiers, match_file_import, match_import_at_with_symbol, names_imported_item,
    nested_in_owner, owner_field, owner_methods, resolve_contextual_arg_type, resolve_expr_type,
    resolve_path_or_expr_type, resolve_path_or_expr_type_with_hints, substituted_embedded_bases,
    with_caller_owner,
};
use uhdiff_hir::edge::{DispatchKind, ExternalKind, PossibleReason, UnresolvedCall};
use uhdiff_hir::fx::{FxHashMap, FxHashSet};
use uhdiff_hir::hir::{
    BindingSource, CallableKind, ContextualArg, Import, MethodSig, TypeKind, Visibility,
};
use uhdiff_hir::ids::{CallableId, FileId, TypeId};
use uhdiff_hir::language::{Adapter, Registry};
use uhdiff_hir::parse::treesitter::Span;
use uhdiff_index::dep::{self, DepKey, TableTag};
use uhdiff_index::{
    ImportTarget, IndexedBinding, IndexedCall, IndexedCallable, IndexedFile, MethodLookup,
    TypeBaseEntry, TypeLookup, Workspace, clean_type_path, generic_name, import_local_name,
    normalize_type_name, param_type_overrides,
};

/// ASCII-first [`str::trim`] with exact Unicode fallback when either boundary is non-ASCII.
#[inline]
fn trim_fast(text: &str) -> &str {
    let ascii = text.trim_ascii();
    let bytes = ascii.as_bytes();
    if let (Some(&first), Some(&last)) = (bytes.first(), bytes.last())
        && (first >= 0x7f || last >= 0x7f)
    {
        return ascii.trim();
    }
    ascii
}

/// Fast byte-scan check for `"::"` without `StrSearcher` setup.
#[inline]
fn contains_double_colon(text: &str) -> bool {
    let bytes = text.as_bytes();
    let mut idx = 0_usize;
    while idx.saturating_add(1) < bytes.len() {
        if bytes.get(idx) == Some(&b':') && bytes.get(idx.saturating_add(1)) == Some(&b':') {
            return true;
        }
        idx = idx.saturating_add(1);
    }
    false
}

/// Precomputed per-file import scoping table cached per worker thread.
struct FileImportScopes {
    /// Whether the file contains any glob import.
    has_glob: bool,
    /// Spans of inline modules (`mod m { .. }`).
    inline_mods: Vec<Span>,
    /// Precomputed `(inline_mod_at(import.span), innermost_fn_at(import.span))` for each import
    /// in `file.imports`, index-aligned with `file.imports`.
    per_import: Vec<(Option<Span>, Option<Span>)>,
}

/// Per-thread cache of [`FileImportScopes`] keyed by `Workspace::lookup_memo_epoch`.
struct ImportScopesMemo {
    /// Epoch of the [`Workspace`] this cache belongs to.
    epoch: u64,
    /// Cached per-file import scopes, indexed by `FileId::idx`.
    by_file: Vec<Option<FileImportScopes>>,
}

impl ImportScopesMemo {
    /// Creates an empty [`ImportScopesMemo`].
    const fn new() -> Self {
        Self {
            epoch: 0,
            by_file: Vec::new(),
        }
    }
}

/// Per-thread cache for `with_inherited_overloads` / `base_overloads` BFS and transitive bases.
struct OverloadBfsCache {
    /// Epoch of the [`Workspace`] this cache belongs to.
    epoch: u64,
    /// Transitive workspace bases reachable from a `TypeId` within 16 hops.
    transitive_bases: FxHashMap<TypeId, Vec<TypeId>>,
    /// Reusable visited set for base-hierarchy BFS.
    seen: FxHashSet<TypeId>,
    /// Reusable current BFS frontier.
    level: Vec<TypeId>,
    /// Reusable next BFS frontier.
    next: Vec<TypeId>,
    /// Reusable per-level matched overloads scratch buffer.
    joined: Vec<CallableId>,
}

impl OverloadBfsCache {
    /// Creates an empty [`OverloadBfsCache`].
    fn new() -> Self {
        Self {
            epoch: 0,
            transitive_bases: FxHashMap::default(),
            seen: FxHashSet::default(),
            level: Vec::new(),
            next: Vec::new(),
            joined: Vec::new(),
        }
    }

    /// Clears cached transitive bases when `epoch` changes.
    fn sync_epoch(&mut self, epoch: u64) {
        if self.epoch != epoch {
            self.epoch = epoch;
            self.transitive_bases.clear();
        }
    }
}

thread_local! {
    static IMPORT_SCOPES_MEMO: RefCell<ImportScopesMemo> =
        const { RefCell::new(ImportScopesMemo::new()) };
    static OVERLOAD_BFS_CACHE: RefCell<OverloadBfsCache> =
        RefCell::new(OverloadBfsCache::new());
}

/// A resolved internal call edge between two workspace callables.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedEdge {
    /// Calling callable.
    pub from: CallableId,
    /// Target callable.
    pub to: CallableId,
    /// Direct or dynamic dispatch.
    pub dispatch: DispatchKind,
    /// 1-based line number of the call site.
    pub line: u32,
    /// Why the edge is only possible (`None` = certain).
    pub possible: Option<PossibleReason>,
}

/// A resolved call crossing out of the workspace into stdlib or third-party code.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExternalHit {
    /// Calling workspace callable.
    pub from: CallableId,
    /// Stable external boundary node ID (e.g. `"ext::fmt.Println"`).
    pub id: String,
    /// Stdlib or dependency.
    pub kind: ExternalKind,
    /// Package or library origin (e.g. `"fmt"`).
    pub origin: String,
    /// Target symbol expression (e.g. `"fmt.Println"`).
    pub target: String,
    /// 1-based line number of the call site.
    pub line: u32,
    /// Why the call only possibly crosses here (`None` = certain).
    pub possible: Option<PossibleReason>,
}
/// A callable's overrides, each paired with why the dispatch to it is only possible.
type Overrides = Vec<(CallableId, Option<PossibleReason>)>;

/// Package-level function-value bindings by name, as indices into [`Workspace::bindings`].
type PackageValues<'idx> = FxHashMap<&'idx str, Vec<usize>>;

/// Combined output of [`resolve_all`].
#[derive(Debug, Default)]
#[expect(
    clippy::partial_pub_fields,
    reason = "`narrowed` is per-call scratch, empty between calls"
)]
pub struct ResolutionOutput {
    /// Resolved internal call edges.
    pub edges: Vec<ResolvedEdge>,
    /// Resolved external boundary calls.
    pub externals: Vec<ExternalHit>,
    /// Unresolved internal call sites.
    pub unresolved: Vec<UnresolvedCall>,
    /// Overrides the current call reaches below its receiver's static type. They join `edges`
    /// after the call's overload passes, and only if the inherited target they override kept
    /// its edge.
    narrowed: Vec<Narrowed>,
}

/// An override a call reaches below its receiver's static type; see
/// [`ResolutionOutput::narrowed`].
#[derive(Debug)]
struct Narrowed {
    /// The inherited target the override overrides.
    base: CallableId,
    /// Whether `base` is bodyless: its edge only stands in for it during the overload passes.
    placeholder: bool,
    /// The edge to the override.
    edge: ResolvedEdge,
}

/// Returns `true` if `edge` passes OS-compatibility, body/declaration, and file-visibility checks.
#[inline]
fn keep_resolved_edge(index: &Workspace, edge: &ResolvedEdge) -> bool {
    match (
        index.callables.get(edge.from.idx()),
        index.callables.get(edge.to.idx()),
    ) {
        // A dispatch target is reached through the visible declaration it overrides. A
        // bodyless overload signature is not a node: its sibling definition runs.
        (Some(from), Some(to)) => {
            (to.has_body || to.is_declaration)
                && index.os_compatible(from.file_id, to.file_id)
                && (matches!(
                    edge.dispatch,
                    DispatchKind::DynamicDispatch | DispatchKind::Override
                ) || to.visible_from_file(from.file_id))
        }
        _ => true,
    }
}

/// Runs 4-stage resolution over every call site in `index`.
#[must_use]
/// Resolves every call site, generated service, and override edge in `index`.
pub fn resolve_all(index: &Workspace, registry: &Registry) -> ResolutionOutput {
    resolve_inner(index, registry, true)
}

/// Resolves only `index.calls` without running global override or generated-service passes.
///
/// Used by body-only incremental runs where override and generated-service edges are reused
/// from the cached overrides archive.
#[must_use]
pub fn resolve_calls_only(index: &Workspace, registry: &Registry) -> ResolutionOutput {
    resolve_inner(index, registry, false)
}

/// Shared resolution driver for [`resolve_all`] and [`resolve_calls_only`].
#[expect(
    clippy::too_many_lines,
    reason = "orchestrates parallel per-file resolution, fused filtering, and override/generated edge merging"
)]
fn resolve_inner(
    index: &Workspace,
    registry: &Registry,
    include_global_passes: bool,
) -> ResolutionOutput {
    let mut out = ResolutionOutput::default();
    // Package-level function-value bindings by name, as indices into `index.bindings`.
    let mut package_values: PackageValues<'_> = FxHashMap::default();
    for (at, binding) in index.bindings.iter().enumerate() {
        if binding.enclosing_callable.is_none()
            && matches!(
                binding.source,
                BindingSource::FunctionValue { target: _ } | BindingSource::FieldAccess { expr: _ }
            )
        {
            package_values
                .entry(binding.name.as_str())
                .or_default()
                .push(at);
        }
    }
    if include_global_passes {
        link_generated_services(index, &mut out);
        out.edges.retain(|edge| keep_resolved_edge(index, edge));
    }

    // Call sites resolve independently (each reads only what it pushed itself), so chunks of
    // them resolve on all cores and filter edges while hot in L1/L2 cache before merging.
    let chunks: Vec<&[IndexedCall]> = index.calls.chunks(RESOLVE_CHUNK).collect();
    let next = AtomicUsize::new(0);
    let workers = thread::available_parallelism()
        .map_or(1, NonZeroUsize::get)
        .min(chunks.len().max(1));
    let mut resolved: Vec<(usize, ResolutionOutput)> = thread::scope(|scope| {
        let handles: Vec<_> = iter::repeat_with(|| {
            scope.spawn(|| {
                let mut done = Vec::new();
                loop {
                    let at = next.fetch_add(1, Ordering::Relaxed);
                    let Some(chunk) = chunks.get(at) else {
                        break;
                    };
                    let mut part = ResolutionOutput {
                        edges: Vec::with_capacity(chunk.len()),
                        externals: Vec::new(),
                        unresolved: Vec::new(),
                        narrowed: Vec::new(),
                    };
                    for call in *chunk {
                        resolve_call(index, registry, call, &package_values, &mut part);
                    }
                    part.edges.retain(|edge| keep_resolved_edge(index, edge));
                    done.push((at, part));
                }
                done
            })
        })
        .take(workers)
        .collect();
        handles
            .into_iter()
            .flat_map(|handle| {
                handle
                    .join()
                    .unwrap_or_else(|panic| panic::resume_unwind(panic))
            })
            .collect()
    });
    resolved.sort_unstable_by_key(|(at, _)| *at);

    // Split per-chunk outputs and merge edges/externals/unresolved in parallel while computing
    // override edges concurrently.
    let part_count = resolved.len();
    let mut edge_parts = Vec::with_capacity(part_count);
    let mut ext_parts = Vec::with_capacity(part_count);
    let mut unres_parts = Vec::with_capacity(part_count);
    let (mut extra_edges, mut extra_externals, mut extra_unresolved) = (0_usize, 0_usize, 0_usize);
    for (_, part) in resolved {
        extra_edges = extra_edges.saturating_add(part.edges.len());
        extra_externals = extra_externals.saturating_add(part.externals.len());
        extra_unresolved = extra_unresolved.saturating_add(part.unresolved.len());
        edge_parts.push(part.edges);
        ext_parts.push(part.externals);
        unres_parts.push(part.unresolved);
    }

    let (mut merged_edges, merged_externals, merged_unresolved, override_edges) =
        thread::scope(|scope| {
            let h_ovr = include_global_passes.then(|| {
                scope.spawn(|| {
                    let found = compute_all_overrides(index, registry);
                    let mut ovr = chain_override_edges(index, &found);
                    ovr.retain(|edge| keep_resolved_edge(index, edge));
                    ovr
                })
            });
            let h_ext = scope.spawn(move || {
                let mut exts = Vec::with_capacity(extra_externals);
                for part in ext_parts {
                    exts.extend(part);
                }
                exts
            });
            let h_unres = scope.spawn(move || {
                let mut unres = Vec::with_capacity(extra_unresolved);
                for part in unres_parts {
                    unres.extend(part);
                }
                unres
            });
            let mut edges = mem::take(&mut out.edges);
            edges.reserve(extra_edges);
            for part in edge_parts {
                edges.extend(part);
            }
            let exts = h_ext
                .join()
                .unwrap_or_else(|payload| panic::resume_unwind(payload));
            let unres = h_unres
                .join()
                .unwrap_or_else(|payload| panic::resume_unwind(payload));
            let ovr = h_ovr.map_or_else(Vec::new, |handle| {
                handle
                    .join()
                    .unwrap_or_else(|payload| panic::resume_unwind(payload))
            });
            (edges, exts, unres, ovr)
        });
    merged_edges.extend(override_edges);
    out.edges = merged_edges;
    out.externals = merged_externals;
    out.unresolved = merged_unresolved;

    out
}

/// Per-file call-site resolution output and its recorded [`DepKey`] set for push-driven
/// incremental invalidation.
#[derive(Debug, Default)]
pub struct RecordedFileResolution {
    /// Call-site outputs emitted for this file (before global override/generated-service passes).
    pub output: ResolutionOutput,
    /// Sorted, deduplicated [`DepKey`]s read while resolving this file's call sites.
    pub deps: Vec<DepKey>,
}

/// Runs 4-stage resolution over every call site in `index`, recording per-file [`DepKey`]
/// dependency sets so subsequent edits can invalidate only affected files.
#[must_use]
pub fn resolve_all_recording(
    index: &Workspace,
    registry: &Registry,
) -> (ResolutionOutput, Vec<RecordedFileResolution>) {
    let package_values = collect_package_values(index);
    let file_ranges = call_ranges_by_file(index);
    let mut order: Vec<usize> = (0..file_ranges.len()).collect();
    order.sort_unstable_by(|&left, &right| {
        let len_left = file_ranges
            .get(left)
            .map_or(0, |&(start, end)| end.saturating_sub(start));
        let len_right = file_ranges
            .get(right)
            .map_or(0, |&(start, end)| end.saturating_sub(start));
        len_right.cmp(&len_left)
    });
    let next = AtomicUsize::new(0);
    let workers = thread::available_parallelism()
        .map_or(1, NonZeroUsize::get)
        .min(file_ranges.len().max(1));

    let mut per_file: Vec<(usize, RecordedFileResolution)> = thread::scope(|scope| {
        let handles: Vec<_> = iter::repeat_with(|| {
            scope.spawn(|| {
                let mut done = Vec::new();
                loop {
                    let pos = next.fetch_add(1, Ordering::Relaxed);
                    let Some(&fidx) = order.get(pos) else {
                        break;
                    };
                    let (start, end) = file_ranges.get(fidx).copied().unwrap_or((0, 0));
                    let slice = index.calls.get(start..end).unwrap_or(&[]);
                    let recorded = resolve_file_calls_recording(
                        index,
                        registry,
                        FileId(u32::try_from(fidx).unwrap_or(u32::MAX)),
                        slice,
                        &package_values,
                    );
                    done.push((fidx, recorded));
                }
                done
            })
        })
        .take(workers)
        .collect();
        handles
            .into_iter()
            .flat_map(|handle| {
                handle
                    .join()
                    .unwrap_or_else(|panic| panic::resume_unwind(panic))
            })
            .collect()
    });
    per_file.sort_unstable_by_key(|(fidx, _)| *fidx);
    let recorded: Vec<RecordedFileResolution> = per_file.into_iter().map(|(_, rec)| rec).collect();
    let out = finalize_recorded_resolution(index, registry, &recorded);
    (out, recorded)
}

/// Re-resolves only `dirty_files` (indices into `index.files`) with dependency recording,
/// combining their fresh outputs with `cached` (already remapped into `index`'s ID space) for
/// untouched files.
#[must_use]
pub fn resolve_dirty_files_recording(
    index: &Workspace,
    registry: &Registry,
    dirty_files: &[usize],
    cached: &mut [RecordedFileResolution],
) -> ResolutionOutput {
    resolve_dirty_files_in_place(index, registry, dirty_files, cached);
    finalize_recorded_resolution(index, registry, cached)
}

/// Builds the package-level function-value binding index once per resolution pass.
fn collect_package_values(index: &Workspace) -> PackageValues<'_> {
    let mut package_values: PackageValues<'_> = FxHashMap::default();
    for (at, binding) in index.bindings.iter().enumerate() {
        if binding.enclosing_callable.is_none()
            && matches!(
                binding.source,
                BindingSource::FunctionValue { target: _ } | BindingSource::FieldAccess { expr: _ }
            )
        {
            package_values
                .entry(binding.name.as_str())
                .or_default()
                .push(at);
        }
    }
    package_values
}

/// Computes contiguous `(start, end)` slices of `index.calls` per `FileId`.
fn call_ranges_by_file(index: &Workspace) -> Vec<(usize, usize)> {
    let mut ranges = vec![(0_usize, 0_usize); index.files.len()];
    let mut idx = 0_usize;
    while let Some(call) = index.calls.get(idx) {
        let fid = call.file_id.idx();
        let start = idx;
        while index
            .calls
            .get(idx)
            .is_some_and(|next| next.file_id.idx() == fid)
        {
            idx = idx.saturating_add(1);
        }
        if let Some(slot) = ranges.get_mut(fid) {
            *slot = (start, idx);
        }
    }
    ranges
}

/// Resolves all call sites in a single file under [`dep::record_scope`].
fn resolve_file_calls_recording(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    calls: &[IndexedCall],
    package_values: &PackageValues<'_>,
) -> RecordedFileResolution {
    let (output, deps) = dep::record_scope(|| {
        dep::record_u32(TableTag::File, file_id.0);
        let mut part = ResolutionOutput {
            edges: Vec::with_capacity(calls.len()),
            externals: Vec::new(),
            unresolved: Vec::new(),
            narrowed: Vec::new(),
        };
        for call in calls {
            resolve_call(index, registry, call, package_values, &mut part);
        }
        // Record every resolved target callable (and its declaring file) so signature,
        // visibility, return-type, or OS-tag changes on a callee invalidate this file.
        for edge in &part.edges {
            dep::record_u32(TableTag::Callable, edge.to.0);
            if let Some(target) = index.callables.get(edge.to.idx()) {
                dep::record_u32(TableTag::File, target.file_id.0);
            }
        }
        // Pre-filter per-file edges once on resolution (so assembly never rescans all untouched
        // edges on every incremental edit).
        part.edges.retain(|edge| {
            match (
                index.callables.get(edge.from.idx()),
                index.callables.get(edge.to.idx()),
            ) {
                (Some(from), Some(to)) => {
                    (to.has_body || to.is_declaration)
                        && index.os_compatible(from.file_id, to.file_id)
                        && (matches!(
                            edge.dispatch,
                            DispatchKind::DynamicDispatch | DispatchKind::Override
                        ) || to.visible_from_file(from.file_id))
                }
                _ => true,
            }
        });
        part
    });
    RecordedFileResolution { output, deps }
}

/// Assembles per-file recorded outputs into a finalized [`ResolutionOutput`] matching
/// [`resolve_all`] exactly.
fn finalize_recorded_resolution(
    index: &Workspace,
    registry: &Registry,
    recorded: &[RecordedFileResolution],
) -> ResolutionOutput {
    let generated_edges = compute_generated_service_edges(index);
    let found = compute_all_overrides(index, registry);
    let override_edges = chain_override_edges(index, &found);
    assemble_resolution_output(index, recorded, &generated_edges, &override_edges)
}

/// Call sites per unit of parallel resolution work.
const RESOLVE_CHUNK: usize = 256;

/// Resolves one call site into `out`.
fn resolve_call(
    index: &Workspace,
    registry: &Registry,
    call: &IndexedCall,
    package_values: &PackageValues<'_>,
    out: &mut ResolutionOutput,
) {
    let Some(caller_id) = call.enclosing_callable else {
        return;
    };
    if call.is_property_access {
        resolve_property_access(index, registry, caller_id, call, package_values, out);
    } else if call.function_reference {
        resolve_function_reference(index, registry, caller_id, call, package_values, out);
    } else {
        resolve_one(index, registry, caller_id, call, package_values, out);
    }
}

/// Retains elements in `vec[start..]` satisfying `keep`, preserving order without scanning `..start`.
fn retain_from<T, F>(vec: &mut Vec<T>, start: usize, mut keep: F)
where
    F: FnMut(&T) -> bool,
{
    let mut write = start;
    let mut read = start;
    while let Some(item) = vec.get(read) {
        if keep(item) {
            if write != read {
                vec.swap(write, read);
            }
            write = write.saturating_add(1);
        }
        read = read.saturating_add(1);
    }
    vec.truncate(write);
}

/// Resolves a property read (`obj.prop`): only edges to property callables are kept, and a
/// read that reaches none is dropped (a stored field or external member is not a call).
fn resolve_property_access(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    package_values: &PackageValues<'_>,
    out: &mut ResolutionOutput,
) {
    let edge_start = out.edges.len();
    let ext_start = out.externals.len();
    let unres_start = out.unresolved.len();
    resolve_one(index, registry, caller_id, call, package_values, out);
    out.externals.truncate(ext_start);
    out.unresolved.truncate(unres_start);
    retain_from(&mut out.edges, edge_start, |edge| {
        index
            .callables
            .get(edge.to.idx())
            .is_some_and(|callable| callable.is_property)
    });
}

/// Resolves a function value that is not called (`w.tick`, `pkg.F`, `NoArgs`): it keeps the
/// edges to the workspace callables the name resolves to, with their labels, and drops
/// everything else silently. A stored field, an external value or an unknown name is not a
/// call, and a target found only by a name match outside the site's scope may be a field. A
/// bare name bound in scope to anything but a function value names that variable, not a
/// same-named function (`urfave_cli` `help.go:526` `func wrap(input string, offset int, ..)`
/// passes its `offset` parameter, not the function `offset` at `help.go:582`).
fn resolve_function_reference(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    package_values: &PackageValues<'_>,
    out: &mut ResolutionOutput,
) {
    if call.qualifier.is_none()
        && find_binding_in_scope(
            index,
            call.file_id,
            Some(caller_id),
            call.span,
            &call.callee,
        )
        .is_some_and(|binding| {
            !matches!(binding.source, BindingSource::FunctionValue { target: _ })
        })
    {
        return;
    }
    let edge_start = out.edges.len();
    let ext_start = out.externals.len();
    let unres_start = out.unresolved.len();
    resolve_one(index, registry, caller_id, call, package_values, out);
    out.externals.truncate(ext_start);
    out.unresolved.truncate(unres_start);
    retain_from(&mut out.edges, edge_start, |edge| {
        edge.possible != Some(PossibleReason::FallbackNameMatch)
            && !index
                .callables
                .get(edge.to.idx())
                .is_some_and(|callable| callable.is_property)
    });
}

/// A function value a bare call goes through: `target` is the bound name or member path.
struct FunctionValue {
    /// The bound function name or member path.
    target: String,
    /// The file the binding is declared in, whose imports and scope resolve `target`.
    file_id: FileId,
    /// Bound at package level, so possibly reassigned.
    package_level: bool,
    /// Bound from a member read (`v.ToString`, `os.Exit`), which may also be a stored field.
    member: bool,
}

/// The function values named like a bare call that are visible from it: the caller's
/// in-scope locals and its file's package-level ones, then (for directory packages) package-level
/// ones of sibling files.
fn function_value_bindings(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    package_values: &PackageValues<'_>,
    scoped_binding: Option<&IndexedBinding>,
) -> Vec<FunctionValue> {
    let Some(file) = index.files.get(call.file_id.idx()) else {
        return Vec::new();
    };
    let package_named = || {
        if package_values.is_empty() {
            None
        } else {
            package_values.get(call.callee.as_str())
        }
        .into_iter()
        .flatten()
        .filter_map(|at| index.bindings.get(*at))
    };
    let mut found: Vec<FunctionValue> = find_function_values_in_scope(
        index,
        call.file_id,
        Some(caller_id),
        call.span,
        &call.callee,
    )
    .into_iter()
    .map(|target| FunctionValue {
        package_level: package_named().any(|binding| {
            binding.file_id == call.file_id
                && matches!(&binding.source, BindingSource::FunctionValue { target: bound } if *bound == target)
        }),
        target,
        file_id: call.file_id,
        member: false,
    })
    .collect();
    if found.is_empty()
        && let Some(binding) = scoped_binding
        && let BindingSource::FieldAccess { expr } = &binding.source
    {
        found.push(FunctionValue {
            target: expr.clone(),
            file_id: call.file_id,
            package_level: binding.enclosing_callable.is_none(),
            member: true,
        });
    }
    if !found.is_empty()
        || !registry
            .by_id(file.language_id)
            .is_none_or(Adapter::bare_call_dir_fallback)
    {
        return found;
    }
    for binding in package_named() {
        let sibling = binding.file_id != call.file_id
            && index.files.get(binding.file_id.idx()).is_some_and(|other| {
                other.dir_path == file.dir_path && other.language_id == file.language_id
            });
        let (target, member) = match &binding.source {
            BindingSource::FunctionValue { target } => (target, false),
            BindingSource::FieldAccess { expr } => (expr, true),
            BindingSource::ExplicitType { type_name: _ }
            | BindingSource::CallReturn {
                expr: _,
                return_index: _,
            }
            | BindingSource::CollectionElem { collection: _ }
            | BindingSource::CollectionKey { collection: _ }
            | BindingSource::Alias { target: _ }
            | BindingSource::Merged { targets: _ }
            | BindingSource::OrFallback {
                declared: _,
                fallback: _,
            }
            | BindingSource::LambdaParam {
                call: _,
                arg_index: _,
                param_index: _,
                declared: _,
            } => continue,
        };
        if sibling {
            found.push(FunctionValue {
                target: target.clone(),
                file_id: binding.file_id,
                package_level: true,
                member,
            });
        }
    }
    found
}

/// Collects adapter-declared [`PossibleReason`]s on function-value bindings named `call.callee`
/// visible at `call`.
fn declared_binding_reasons<'idx>(
    index: &'idx Workspace,
    caller_id: CallableId,
    call: &IndexedCall,
) -> Vec<(&'idx str, PossibleReason)> {
    index
        .file_bindings_named(call.file_id, &call.callee)
        .filter(|binding| {
            binding.enclosing_callable.is_none()
                || binding.enclosing_callable == Some(caller_id)
                    && call.span.start_byte >= binding.scope_span.start_byte
                    && call.span.end_byte <= binding.scope_span.end_byte
        })
        .filter_map(|binding| {
            let BindingSource::FunctionValue { target } = &binding.source else {
                return None;
            };
            binding.possible.map(|reason| (target.as_str(), reason))
        })
        .collect()
}

/// Calls through function values (`fn := handleReq`, `forward = runtime.ForwardResponseMessage`,
/// `ts := v.ToString`) reach the bound function, method or external boundary; through a
/// reassignable package-level value only possibly; an imported name its module both binds
/// and defines, to each ([`emit_alias_or_def`]). Returns `true` if any binding resolved.
fn emit_function_values(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    package_values: &PackageValues<'_>,
    scoped_binding: Option<&IndexedBinding>,
    out: &mut ResolutionOutput,
) -> bool {
    if emit_alias_or_def(index, registry, caller_id, call, out) {
        return true;
    }
    let values = function_value_bindings(
        index,
        registry,
        caller_id,
        call,
        package_values,
        scoped_binding,
    );
    if values.is_empty() {
        return false;
    }
    let reassignable = call_adapter(index, registry, call)
        .is_some_and(Adapter::package_function_values_reassignable);
    let mut resolved_any = false;
    // Several bindings (`hash = md5` / `hash = sha1` in branches, a function table): one runs.
    let alternatives = values.len() > 1
        && values
            .iter()
            .map(|value| (&value.target, value.file_id))
            .collect::<FxHashSet<_>>()
            .len()
            > 1;
    // The adapter may declare why a binding reaching the call only possibly runs its target.
    let declared = declared_binding_reasons(index, caller_id, call);
    for FunctionValue {
        target,
        file_id: binding_file,
        package_level,
        member,
    } in values
    {
        if target == "<closure>" {
            resolved_any = true;
            continue;
        }
        let start = out.edges.len();
        let (externals, unresolved) = (out.externals.len(), out.unresolved.len());
        // Adapters pre-qualify nested defs (Python `outer.inner`), so try the lexical scope first.
        let lexical = !member
            && emit_lexical_scope_call(
                index,
                caller_id,
                binding_file,
                &target,
                call.span.start_line,
                false,
                out,
            );
        let resolved = lexical
            || match target.rsplit_once('.') {
                Some((qualifier, name)) if !qualifier.is_empty() && !name.is_empty() => {
                    let mut via = call.clone();
                    via.file_id = binding_file;
                    via.qualifier = Some(qualifier.to_owned());
                    name.clone_into(&mut via.callee);
                    via.arg_count = None;
                    if let Some(extra) = via.extra.as_deref_mut() {
                        extra.arg_labels = None;
                    }
                    resolve_qualified_or_method(index, registry, caller_id, &via, qualifier, out);
                    // A member of a builtin value (`append = parts.append`) resolves to nothing.
                    let quiet = member && out.unresolved.len() == unresolved;
                    out.unresolved.truncate(unresolved);
                    if member {
                        // Reading a property runs it; calling the result does not call it again.
                        retain_from(&mut out.edges, start, |edge| {
                            index
                                .callables
                                .get(edge.to.idx())
                                .is_some_and(|callable| !callable.is_property)
                        });
                    }
                    quiet || out.edges.len() > start || out.externals.len() > externals
                }
                _ => emit_same_package_or_global(
                    index,
                    registry,
                    caller_id,
                    binding_file,
                    &target,
                    call.span.start_line,
                    out,
                ),
            };
        let reason = declared
            .iter()
            .find(|(bound, _)| *bound == target)
            .map(|(_, reason)| *reason)
            .or_else(|| {
                (alternatives || package_level && reassignable)
                    .then_some(PossibleReason::ReassignableBinding)
            });
        if reason.is_some() {
            for edge in out.edges.get_mut(start..).into_iter().flatten() {
                edge.possible = edge.possible.or(reason);
            }
        }
        resolved_any |= resolved;
    }
    resolved_any
}

/// Resolves a single [`IndexedCall`] through the 4 stages.
fn resolve_one(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    package_values: &PackageValues<'_>,
    out: &mut ResolutionOutput,
) {
    let start = out.edges.len();
    let unresolved_start = out.unresolved.len();
    if let Some(qualifier) = call.qualifier.as_deref() {
        resolve_qualified_or_method(index, registry, caller_id, call, qualifier, out);
    } else if let Some(ctx) = call.contextual_arg() {
        resolve_contextual_member_call(index, registry, caller_id, call, ctx, out);
    } else if call.is_macro_invocation() {
        resolve_macro(index, registry, caller_id, call, out);
    } else {
        resolve_bare(index, registry, caller_id, call, package_values, out);
    }
    if out.unresolved.len() > unresolved_start
        && out.edges.len() == start
        && let Some((is_stdlib, origin, member)) =
            module_scoped_external(index, registry, caller_id, call)
    {
        out.unresolved.truncate(unresolved_start);
        push_external(index, call, caller_id, is_stdlib, &origin, &member, out);
    }
    if let Some(labels) = call.arg_labels() {
        // Labels name the overload exactly: a labelled target that does not match is dropped
        // even if nothing else remains.
        retain_from(&mut out.edges, start, |edge| {
            index
                .callables
                .get(edge.to.idx())
                .is_none_or(|callable| callable.accepts_arg_labels(labels))
        });
    }
    if let Some(arg_count) = call.arg_count
        && !retain_arity_compatible(index, arg_count, out, start)
    {
        push_unresolved(index, call, "no overload accepts the argument count", out);
    }
    if !call.arg_types().is_empty() {
        retain_type_compatible(index, call, out, start);
    }
    mark_ambiguous_overloads(index, out, start);
    join_narrowed(out, start);

    // Emit direct edges for higher-order function arguments (`f.getFlagType(name, "bool", boolConv)`).
    if !call.callback_args().is_empty()
        && let Some(dir) = index
            .files
            .get(call.file_id.idx())
            .map(|file| file.dir_path.as_str())
    {
        for cb_name in call.callback_args() {
            if find_binding_in_scope(index, call.file_id, Some(caller_id), call.span, cb_name)
                .is_none()
            {
                let _matched =
                    emit_package_call(index, caller_id, dir, cb_name, call.span.start_line, out);
            }
        }
    }
}

/// Resolves an implicit member call (`.foo(...)`, `.prop`) whose receiver type comes from an
/// enclosing call's parameter type ([`ContextualArg`]).
///
/// When the contextual type cannot be resolved or names an external/builtin type without a
/// matching workspace extension method, the site is dropped silently.
fn resolve_contextual_member_call(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    ctx: ContextualArg,
    out: &mut ResolutionOutput,
) {
    let Some((_, param_text, recv_type)) =
        resolve_contextual_arg_type(index, registry, call.file_id, ctx, 0)
    else {
        return;
    };
    match recv_type {
        ResolvedType::Internal(inner) => {
            emit_internal_method_call(
                index,
                registry,
                caller_id,
                call,
                (&inner.name, &inner.ids, &inner.type_args),
                out,
            );
        }
        ResolvedType::Union(members) => {
            emit_union_method_call(index, registry, caller_id, call, &members, out);
        }
        ResolvedType::External {
            is_stdlib: _,
            origin,
        } => {
            let _matched =
                emit_extension_methods(index, registry, caller_id, call, "", Some(&origin), out);
        }
        ResolvedType::Builtin => {
            let _matched = emit_extension_methods(
                index,
                registry,
                caller_id,
                call,
                "",
                Some(&param_text),
                out,
            );
        }
        ResolvedType::Package(_) | ResolvedType::InterfaceLiteral(_) | ResolvedType::Unknown => {}
    }
}

/// For an unresolved call in a language whose whole-module imports scope unqualified names
/// ([`Adapter::module_imports_scope_unknown_types`]): if the call's root is a capitalized
/// name the workspace does not know (no type, callable, or binding of that name), returns the
/// external boundary `(is_stdlib, origin, member)` it belongs to — `origin` lists the file's
/// whole-module imports the workspace does not provide (`SwiftUI`, `Foundation|SwiftUI`).
fn module_scoped_external(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
) -> Option<(bool, String, String)> {
    let adapter = call_adapter(index, registry, call)?;
    if !adapter.module_imports_scope_unknown_types() {
        return None;
    }
    let (root, member) = match call.qualifier.as_deref() {
        Some(qualifier) => {
            let end = qualifier
                .find(['.', ':', '(', '<', '[', '?', '!'])
                .unwrap_or(qualifier.len());
            let root = qualifier.get(..end)?.trim();
            let rest = qualifier.get(end..).unwrap_or_default();
            let member = format!("{root}{}.{}", strip_call_args(rest), call.callee);
            (root, member)
        }
        None => (call.callee.as_str(), call.callee.clone()),
    };
    if !root.chars().next().is_some_and(char::is_uppercase)
        || matches!(root, "Self" | "Super")
        || !matches!(index.lookup_type(call.file_id, root), TypeLookup::NotFound)
        || find_binding_in_scope(index, call.file_id, Some(caller_id), call.span, root).is_some()
    {
        return None;
    }
    let lang = index
        .files
        .get(call.file_id.idx())
        .map(|file| file.language_id);
    // Any same-language type of that simple name, even an ambiguous or private one.
    let workspace_type = index.types_short_named(root).is_some_and(|ids| {
        ids.iter().any(|id| {
            index
                .types
                .get(id.idx())
                .and_then(|decl| index.files.get(decl.file_id.idx()))
                .map(|file| file.language_id)
                == lang
        })
    });
    let workspace_callable = workspace_type
        || index.callables_named(root).is_some_and(|ids| {
            ids.iter().any(|id| {
                index
                    .callables
                    .get(id.idx())
                    .and_then(|callable| index.files.get(callable.file_id.idx()))
                    .map(|file| file.language_id)
                    == lang
            })
        });
    if workspace_callable {
        return None;
    }
    let file = index.files.get(call.file_id.idx())?;
    let modules: BTreeSet<&str> = file
        .imports
        .iter()
        .enumerate()
        .filter(|(idx, import)| {
            (import.symbol.is_none() || import.is_glob)
                && matches!(
                    index.import_target(call.file_id, *idx),
                    ImportTarget::External
                )
        })
        .map(|(_, import)| import.path.as_str())
        .collect();
    if modules.is_empty() {
        return None;
    }
    let is_stdlib = modules
        .iter()
        .all(|module| adapter.is_stdlib_import(module));
    let origin = modules.into_iter().collect::<Vec<_>>().join("|");
    Some((is_stdlib, origin, member))
}

/// Drops call argument lists from a member chain: `().decode(x).items` -> `.decode.items`.
fn strip_call_args(chain: &str) -> Cow<'_, str> {
    let bytes = chain.as_bytes();
    let mut needs_strip = false;
    let mut scan = 0_usize;
    while let Some(&byte) = bytes.get(scan) {
        if matches!(byte, b'(' | b'[' | b'<' | b')' | b']' | b'>' | b'?' | b'!')
            || (byte == b':' && bytes.get(scan.saturating_add(1)) == Some(&b':'))
        {
            needs_strip = true;
            break;
        }
        scan = scan.saturating_add(1);
    }
    if !needs_strip {
        return Cow::Borrowed(chain);
    }
    let mut out = String::with_capacity(chain.len());
    let mut depth = 0_u32;
    let mut quote: Option<u8> = None;
    let mut escaped = false;
    let mut pending_colon = false;
    let mut run_start: Option<usize> = None;
    for (idx, &byte) in bytes.iter().enumerate() {
        if let Some(delim) = quote {
            if escaped {
                escaped = false;
            } else if byte == b'\\' && delim != b'`' {
                escaped = true;
            } else if byte == delim {
                quote = None;
            } else {
                // Keep skipping bytes inside the quoted literal.
            }
            continue;
        }
        match byte {
            b'"' | b'\'' | b'`' if depth > 0 => {
                quote = Some(byte);
            }
            b'(' | b'[' | b'<' => {
                if let Some(start) = run_start.take()
                    && let Some(slice) = chain.get(start..idx)
                {
                    out.push_str(slice);
                }
                depth = depth.saturating_add(1);
            }
            b')' | b']' | b'>' => {
                if let Some(start) = run_start.take()
                    && let Some(slice) = chain.get(start..idx)
                {
                    out.push_str(slice);
                }
                depth = depth.saturating_sub(1);
            }
            b'?' | b'!' => {
                if let Some(start) = run_start.take()
                    && let Some(slice) = chain.get(start..idx)
                {
                    out.push_str(slice);
                }
            }
            b':' if depth == 0 => {
                if let Some(start) = run_start.take()
                    && let Some(slice) = chain.get(start..idx)
                {
                    out.push_str(slice);
                }
                if pending_colon {
                    out.push('.');
                    pending_colon = false;
                } else {
                    pending_colon = true;
                }
            }
            _ if depth == 0 => {
                if pending_colon {
                    out.push(':');
                    pending_colon = false;
                }
                if run_start.is_none() {
                    run_start = Some(idx);
                }
            }
            _ => {}
        }
    }
    if let Some(start) = run_start
        && let Some(slice) = chain.get(start..)
    {
        out.push_str(slice);
    }
    if pending_colon {
        out.push(':');
    }
    Cow::Owned(out)
}

/// Overload selection: among the edges emitted for one call (from `start`), keeps only targets
/// whose parameters accept `arg_count` arguments. When targets were emitted but none accepts
/// that many arguments, every one is dropped and `false` is returned (a wrong overload is never
/// linked).
fn retain_arity_compatible(
    index: &Workspace,
    arg_count: u32,
    out: &mut ResolutionOutput,
    start: usize,
) -> bool {
    let Some(emitted) = out.edges.get(start..) else {
        return true;
    };
    if emitted.is_empty() {
        return true;
    }
    let accepts = |edge: &ResolvedEdge| {
        index
            .callables
            .get(edge.to.idx())
            .is_some_and(|callable| callable.accepts_arg_count(arg_count))
    };
    // Common single-edge fast path: one target can never outrank itself, so no scratch Vec needed.
    if let [single] = emitted {
        if accepts(single) {
            return true;
        }
        out.edges.truncate(start);
        return false;
    }
    let mut compatible = 0_usize;
    let mut has_variadic = false;
    for edge in emitted {
        if let Some(target) = index.callables.get(edge.to.idx()) {
            if target.accepts_arg_count(arg_count) {
                compatible = compatible.saturating_add(1);
            }
            if target.is_variadic {
                has_variadic = true;
            }
        }
    }
    if compatible == emitted.len() && !has_variadic {
        return true;
    }
    if !has_variadic {
        retain_from(&mut out.edges, start, accepts);
        return compatible > 0;
    }
    // Overload resolution ranks a candidate that binds the arguments without its variadic
    // parameter above one that needs it (Java's phase 3, C++ ellipsis and parameter packs,
    // Swift), but only if the arguments' types fit it. Within one owner's overload set, a
    // fixed-arity match drops a variadic one when it surely binds whatever the variadic one
    // binds ([`fixed_outranks_variadic`]). Otherwise the argument types, which call sites do
    // not carry, decide, and the variadic one stays for `mark_ambiguous_overloads` to make
    // possible: CLI builder `OptionSpec.builder("-c", "--count")`
    // (`ExecutionStrategyWithExecutionResult.java:35`) runs `builder(String, String...)`
    // (`CommandLine.java:10005`), not the fixed `builder(IAnnotatedElement, IFactory)` (:10012).
    let callable = |edge: &ResolvedEdge| index.callables.get(edge.to.idx());
    let fixed: Vec<&IndexedCallable> = emitted
        .iter()
        .filter_map(callable)
        .filter(|target| !target.is_variadic && target.accepts_arg_count(arg_count))
        .collect();
    let outranked = |edge: &ResolvedEdge| {
        callable(edge).is_some_and(|target| {
            target.is_variadic
                && fixed.iter().any(|candidate| {
                    candidate.name == target.name
                        && candidate.owner_type == target.owner_type
                        && fixed_outranks_variadic(candidate, target, arg_count)
                })
        })
    };
    if compatible == emitted.len() && !emitted.iter().any(outranked) {
        return true;
    }
    retain_from(&mut out.edges, start, |edge| {
        accepts(edge) && !outranked(edge)
    });
    compatible > 0
}

/// Narrows overload candidates in `out.edges[start..]` using call-site inferred
/// [`IndexedCall::arg_types`] (`None` entries act as wildcards).
///
/// Only drops candidates when an argument type is provably incompatible with the parameter
/// type; if every candidate would be dropped on a normal call, keeps the pre-filter set so
/// unknown external supertypes never reduce recall. For `super.m(...)` (`non_virtual`) with
/// a foreign base, an incompatible single candidate is dropped so the call does not falsely
/// bind to a wrong-typed overload (`super.write(byte[])` vs `WriteOutputStream.write(int)`).
#[expect(
    clippy::too_many_lines,
    reason = "overload compatibility filtering, JLS varargs phase, and exact-match tie-breaking"
)]
fn retain_type_compatible(
    index: &Workspace,
    call: &IndexedCall,
    out: &mut ResolutionOutput,
    start: usize,
) {
    let Some(emitted) = out.edges.get(start..) else {
        return;
    };
    let direct_count = emitted
        .iter()
        .filter(|edge| {
            matches!(
                edge.dispatch,
                DispatchKind::Direct | DispatchKind::NonVirtual
            )
        })
        .count();
    if direct_count == 0 {
        return;
    }
    if direct_count == 1 && !call.non_virtual {
        return;
    }
    let all_known = call.arg_types().iter().all(Option::is_some);
    let compat_of = |edge: &ResolvedEdge| -> Option<(bool, bool, bool)> {
        if !matches!(
            edge.dispatch,
            DispatchKind::Direct | DispatchKind::NonVirtual
        ) {
            return None;
        }
        let callable = index.callables.get(edge.to.idx())?;
        let mut all_exact = all_known;
        let mut has_known = false;
        let last_idx = callable.param_types.len().saturating_sub(1);
        for (pos, arg_opt) in call.arg_types().iter().enumerate() {
            let Some(arg_ty) = arg_opt.as_deref() else {
                all_exact = false;
                continue;
            };
            has_known = true;
            let raw_param = if callable.is_variadic && pos >= last_idx {
                callable.param_types.get(last_idx).map(|ty| {
                    if pos == last_idx && arg_ty.ends_with("[]") {
                        ty.as_str()
                    } else {
                        variadic_element(ty)
                    }
                })
            } else {
                callable.param_types.get(pos).map(String::as_str)
            };
            let Some(param_ty) = raw_param else {
                return Some((false, false, callable.is_variadic));
            };
            match arg_param_compat(index, call.file_id, callable, arg_ty, param_ty) {
                ArgCompat::Incompatible => return Some((false, false, callable.is_variadic)),
                ArgCompat::Compatible => all_exact = false,
                ArgCompat::Exact => {}
            }
        }
        Some((true, has_known && all_exact, callable.is_variadic))
    };

    let mut compatible_any = false;
    let mut non_variadic_compat = false;
    let mut exact_non_variadic = false;
    let mut exact_any = false;
    let mut results: Vec<Option<(bool, bool, bool)>> = Vec::with_capacity(emitted.len());
    for edge in emitted {
        let res = compat_of(edge);
        if let Some((true, exact, is_var)) = res {
            compatible_any = true;
            if !is_var {
                non_variadic_compat = true;
                if exact {
                    exact_non_variadic = true;
                }
            }
            if exact {
                exact_any = true;
            }
        }
        results.push(res);
    }
    if !compatible_any {
        if call.non_virtual && direct_count == 1 {
            let has_foreign = emitted
                .iter()
                .filter_map(|edge| index.callables.get(edge.to.idx()))
                .filter_map(|callable| {
                    let owner = callable.owner_type.as_deref()?;
                    Some(owner_type_ids(index, callable.file_id, owner))
                })
                .any(|ids| has_foreign_base(index, &ids, 0));
            if has_foreign {
                out.edges.truncate(start);
            }
        }
        return;
    }

    let keeps_res = |res: Option<(bool, bool, bool)>| match res {
        None => true,
        Some((false, _, _)) => false,
        Some((true, exact, is_var)) => {
            if all_known && non_variadic_compat && is_var {
                false
            } else if all_known
                && ((non_variadic_compat && exact_non_variadic)
                    || (!non_variadic_compat && exact_any))
            {
                exact
            } else {
                true
            }
        }
    };
    let keeps_any_direct = emitted.iter().zip(&results).any(|(edge, &res)| {
        keeps_res(res)
            && matches!(
                edge.dispatch,
                DispatchKind::Direct | DispatchKind::NonVirtual
            )
    });
    if keeps_any_direct {
        let mut idx = 0_usize;
        retain_from(&mut out.edges, start, |_| {
            let keep = results.get(idx).copied().is_none_or(keeps_res);
            idx = idx.saturating_add(1);
            keep
        });
    }
}

/// Compatibility of a single inferred call-site argument type with a declared parameter type.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ArgCompat {
    /// Exact type match (preferred over widening/boxing/supertype).
    Exact,
    /// Valid via widening, boxing/unboxing, null, supertype, or unknown hierarchy.
    Compatible,
    /// Provably disjoint types (e.g. `byte[]` vs `int`, `String` vs `boolean`).
    Incompatible,
}

/// Whether `raw` names a Java primitive type.
fn is_java_primitive(raw: &str) -> bool {
    matches!(
        trim_fast(raw),
        "boolean" | "byte" | "short" | "char" | "int" | "long" | "float" | "double"
    )
}

/// Boxed `java.lang` wrapper name for a Java primitive.
fn java_boxed_wrapper(prim: &str) -> Option<&'static str> {
    match trim_fast(prim) {
        "boolean" => Some("Boolean"),
        "byte" => Some("Byte"),
        "short" => Some("Short"),
        "char" => Some("Character"),
        "int" => Some("Integer"),
        "long" => Some("Long"),
        "float" => Some("Float"),
        "double" => Some("Double"),
        _ => None,
    }
}

/// Strips generic `<...>` arguments and leading package path (`java/lang/` or `java.lang.`)
/// from a Java/JVM type name while preserving any trailing `[]` array dimensions.
fn short_arg_type(raw: &str) -> Cow<'_, str> {
    let trimmed = trim_fast(trim_fast(raw).trim_end_matches("..."));
    let mut dims = 0_usize;
    let mut base = trimmed;
    while let Some(stripped) = base.strip_suffix("[]") {
        dims = dims.saturating_add(1);
        base = trim_fast(stripped);
    }
    let no_generics = trim_fast(base.split('<').next().unwrap_or(base));
    let short = trim_fast(no_generics.rsplit(['/', '.']).next().unwrap_or(no_generics));
    if dims == 0 {
        return Cow::Borrowed(short);
    }
    let mut out = String::with_capacity(short.len().saturating_add(dims.saturating_mul(2)));
    out.push_str(short);
    for _ in 0..dims {
        out.push_str("[]");
    }
    Cow::Owned(out)
}

/// Evaluates whether a call-site argument of type `arg_raw` can pass to parameter `param_raw`.
#[expect(
    clippy::too_many_lines,
    clippy::cognitive_complexity,
    reason = "sound Java primitive, array, String, null, and nominal compatibility rules"
)]
fn arg_param_compat(
    index: &Workspace,
    call_file: FileId,
    callable: &IndexedCallable,
    arg_raw: &str,
    param_raw: &str,
) -> ArgCompat {
    let arg = arg_raw.trim();
    let param = param_raw.trim().trim_end_matches("...").trim();
    if param.is_empty() || param == "_" {
        return ArgCompat::Compatible;
    }
    // `<null>` never matches a primitive parameter, always matches any reference parameter.
    if arg == "<null>" {
        return if is_java_primitive(param) {
            ArgCompat::Incompatible
        } else {
            ArgCompat::Compatible
        };
    }
    // Exact string match (ignoring package prefix and generic arguments).
    let arg_norm = short_arg_type(arg);
    let param_norm = short_arg_type(param);
    let arg_short = arg_norm.as_ref();
    let param_short = param_norm.as_ref();
    if arg == param || arg_short == param_short {
        return ArgCompat::Exact;
    }
    // Unbounded method/owner type parameter accepts any reference (or boxed primitive).
    if callable
        .type_params
        .iter()
        .any(|tp| generic_name(tp) == param)
    {
        return ArgCompat::Compatible;
    }
    if matches!(param_short, "Object") {
        return ArgCompat::Compatible;
    }
    // Array arguments (`T[]`) only match `Object`, `Cloneable`, `Serializable`, or compatible arrays.
    let arg_is_arr = arg.ends_with("[]");
    let param_is_arr = param.ends_with("[]");
    if arg_is_arr || param_is_arr {
        if arg_is_arr && param_is_arr {
            let arg_elem = arg.trim_end_matches("[]").trim();
            let param_elem = param.trim_end_matches("[]").trim();
            if is_java_primitive(arg_elem) || is_java_primitive(param_elem) {
                return if arg_elem == param_elem {
                    ArgCompat::Exact
                } else {
                    ArgCompat::Incompatible
                };
            }
            return if arg_elem == param_elem
                || normalize_type_name(arg_elem) == normalize_type_name(param_elem)
            {
                ArgCompat::Exact
            } else {
                ArgCompat::Compatible
            };
        }
        return if arg_is_arr && matches!(param_short, "Cloneable" | "Serializable") {
            ArgCompat::Compatible
        } else {
            ArgCompat::Incompatible
        };
    }
    // Primitive argument compatibility (widening + boxing).
    if is_java_primitive(arg) {
        if is_java_primitive(param) {
            return if java_primitive_widens(arg, param) {
                ArgCompat::Compatible
            } else {
                ArgCompat::Incompatible
            };
        }
        if java_boxed_wrapper(arg) == Some(param_short) {
            return ArgCompat::Compatible;
        }
        if arg != "boolean" && arg != "char" && param_short == "Number" {
            return ArgCompat::Compatible;
        }
        if matches!(param_short, "Comparable" | "Serializable" | "Constable") {
            return ArgCompat::Compatible;
        }
        return ArgCompat::Incompatible;
    }
    // Boxed reference passed to primitive parameter (unboxing + widening).
    if is_java_primitive(param) {
        let unboxed = match arg_short {
            "Boolean" => Some("boolean"),
            "Byte" => Some("byte"),
            "Short" => Some("short"),
            "Character" => Some("char"),
            "Integer" => Some("int"),
            "Long" => Some("long"),
            "Float" => Some("float"),
            "Double" => Some("double"),
            _ => None,
        };
        return match unboxed {
            Some(prim) if prim == param || java_primitive_widens(prim, param) => {
                ArgCompat::Compatible
            }
            _ => ArgCompat::Incompatible,
        };
    }
    // `String` is final: only matches `String`, `CharSequence`, `Comparable`, `Serializable`, `Object`.
    if arg_short == "String" {
        return if matches!(
            param_short,
            "CharSequence" | "Comparable" | "Serializable" | "Constable" | "ConstantDesc"
        ) {
            ArgCompat::Compatible
        } else {
            ArgCompat::Incompatible
        };
    }
    // `Class` is final: only matches `Class`, `Type`, `AnnotatedElement`, `GenericDeclaration`, `Serializable`.
    if arg_short == "Class" {
        return if matches!(
            param_short,
            "Type" | "AnnotatedElement" | "GenericDeclaration" | "Serializable"
        ) {
            ArgCompat::Compatible
        } else {
            ArgCompat::Incompatible
        };
    }
    // Two distinct workspace types where neither is a subtype/supertype of the other.
    if let TypeLookup::Found(arg_ids) = index.lookup_type(call_file, arg)
        && let TypeLookup::Found(param_ids) = index.lookup_type(callable.file_id, param)
        && !arg_ids.is_empty()
        && !param_ids.is_empty()
    {
        let related = arg_ids.iter().any(|aid| {
            param_ids
                .iter()
                .any(|pid| aid == pid || is_workspace_subtype(index, *aid, *pid, 0))
        });
        if !related {
            let arg_has_foreign = has_foreign_base(index, &arg_ids, 0);
            let param_is_iface = param_ids.iter().any(|pid| {
                index
                    .types
                    .get(pid.idx())
                    .is_some_and(|decl| decl.kind == TypeKind::Interface)
            });
            if !arg_has_foreign && !param_is_iface {
                return ArgCompat::Incompatible;
            }
        }
    }
    ArgCompat::Compatible
}

/// Whether Java primitive `from` widens to primitive `to` (JLS 5.1.2).
fn java_primitive_widens(from: &str, to: &str) -> bool {
    match from {
        "byte" => matches!(to, "short" | "int" | "long" | "float" | "double"),
        "short" | "char" => matches!(to, "int" | "long" | "float" | "double"),
        "int" => matches!(to, "long" | "float" | "double"),
        "long" => matches!(to, "float" | "double"),
        "float" => to == "double",
        _ => false,
    }
}

/// Whether `sub` is a direct or transitive subtype of `sup` in `index.subtypes`.
fn is_workspace_subtype(index: &Workspace, sub: TypeId, sup: TypeId, depth: u8) -> bool {
    if depth >= 8 {
        return false;
    }
    index.subtypes_of(sup).iter().any(|child| {
        *child == sub || is_workspace_subtype(index, sub, *child, depth.saturating_add(1))
    })
}

/// Whether the fixed-arity overload `fixed` binds a call of `arg_count` arguments whenever
/// the variadic `variadic` does, so it is chosen: each of its parameters takes an argument of
/// any type (`Object`, an unbounded type parameter of its own; a primitive boxes, which Java
/// still prefers to a variadic call), or is the variadic one's parameter at that position
/// (its element type past the last fixed one). `consumeToAny(char, char)`
/// (`Reader.java`) outranks `consumeToAny(char...)` for two arguments.
fn fixed_outranks_variadic(
    fixed: &IndexedCallable,
    variadic: &IndexedCallable,
    arg_count: u32,
) -> bool {
    let count = usize::try_from(arg_count).unwrap_or(usize::MAX);
    let last = variadic.param_types.len().saturating_sub(1);
    fixed
        .param_types
        .iter()
        .take(count)
        .enumerate()
        .all(|(at, raw)| {
            let param = raw.trim();
            let same_position = if at < last {
                variadic.param_types.get(at).map(|ty| ty.trim())
            } else {
                variadic
                    .param_types
                    .get(last)
                    .map(|ty| variadic_element(ty))
            };
            matches!(param, "Object" | "java.lang.Object")
                || fixed
                    .type_params
                    .iter()
                    .any(|type_param| type_param.trim() == param)
                || same_position == Some(param)
        })
}

/// The element type of a variadic parameter's type: Java `char[]` (`char...`), Swift
/// `Int...`, Go `...int`.
fn variadic_element(raw: &str) -> &str {
    let ty = raw.trim();
    ty.strip_suffix("...")
        .or_else(|| ty.strip_prefix("..."))
        .or_else(|| ty.strip_suffix("[]"))
        .unwrap_or(ty)
        .trim()
}

/// Appends the call's [`ResolutionOutput::narrowed`] overrides whose inherited target kept its
/// edge, as certain as that edge, then drops the edges that stood in for bodyless targets.
fn join_narrowed(out: &mut ResolutionOutput, start: usize) {
    if out.narrowed.is_empty() {
        return;
    }
    let narrowed = mem::take(&mut out.narrowed);
    let mut placeholders = FxHashSet::default();
    for Narrowed {
        base,
        placeholder,
        mut edge,
    } in narrowed
    {
        if placeholder {
            let _new = placeholders.insert(base);
        }
        let Some(kept) = out
            .edges
            .get(start..)
            .into_iter()
            .flatten()
            .find(|kept| kept.to == base && kept.dispatch != DispatchKind::Override)
        else {
            continue;
        };
        edge.possible = kept.possible.or(edge.possible);
        out.edges.push(edge);
    }
    if !placeholders.is_empty() {
        retain_from(&mut out.edges, start, |edge| {
            !placeholders.contains(&edge.to)
        });
    }
}

/// Overload ambiguity: when the direct targets of one call (from `start`) still include two
/// methods (or two free functions) of the same name with different parameter types, bodied or
/// abstract ones of one owner, the arguments' types would pick one, so every edge of the call
/// (dispatch fan-out included) is only possible. Two targets with the same owner, name and
/// parameter types are alternative definitions; when those types are erased (`_`, as Rust
/// spells trait-method parameters) they are overloads.
fn mark_ambiguous_overloads(index: &Workspace, out: &mut ResolutionOutput, start: usize) {
    let Some(emitted) = out.edges.get_mut(start..) else {
        return;
    };
    if emitted.len() < 2 {
        return;
    }
    let mut signatures: FxHashMap<(Option<&str>, &str, &[String]), CallableId> =
        FxHashMap::default();
    let mut names: FxHashMap<(bool, &str), &[String]> = FxHashMap::default();
    let mut declared: FxHashMap<(Option<&str>, &str), &[String]> = FxHashMap::default();
    let mut reason = None;
    for edge in emitted.iter() {
        let Some(target) = index.callables.get(edge.to.idx()) else {
            continue;
        };
        // Dispatch fan-out (`a.append(x)` on `java.lang.Appendable` reaching an implementer's
        // `append(char)` and `append(CharSequence)`) is ambiguous only within one owner: across
        // owners it is the same member overridden, whatever each spells its parameters.
        let dynamic = matches!(edge.dispatch, DispatchKind::DynamicDispatch);
        if !dynamic
            && !matches!(
                edge.dispatch,
                DispatchKind::Direct | DispatchKind::NonVirtual
            )
        {
            continue;
        }
        // An abstract or interface overload is a node as much as a bodied one: the arguments
        // pick among one owner's `write(int)` and `write(String)` either way. Erased
        // parameters (`_`) do not tell overloads apart.
        let params = target.param_types.as_slice();
        if (target.has_body || target.is_declaration)
            && !params.iter().any(|ty| ty == "_")
            && *declared
                .entry((target.owner_type.as_deref(), target.name.as_str()))
                .or_insert(params)
                != params
        {
            reason = Some(PossibleReason::AmbiguousOverload);
        }
        if dynamic || !target.has_body {
            continue;
        }
        let key = (
            target.owner_type.as_deref(),
            target.name.as_str(),
            target.param_types.as_slice(),
        );
        match signatures.get(&key) {
            Some(seen) if *seen != edge.to => {
                let erased = target.param_types.iter().any(|ty| ty == "_");
                reason = Some(if erased {
                    PossibleReason::AmbiguousOverload
                } else {
                    PossibleReason::AlternativeDefinition
                });
            }
            Some(_) => {}
            None => {
                let _previous = signatures.insert(key, edge.to);
                if *names
                    .entry((target.owner_type.is_some(), target.name.as_str()))
                    .or_insert(params)
                    != params
                {
                    reason = Some(PossibleReason::AmbiguousOverload);
                }
            }
        }
    }
    if let Some(found) = reason {
        for edge in emitted {
            edge.possible = Some(found);
        }
    }
}

/// Stages 1–3: external imports, workspace package-qualified calls, and receiver methods.
#[expect(
    clippy::too_many_lines,
    reason = "one linear dispatch over every receiver resolution outcome"
)]
fn resolve_qualified_or_method(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    qualifier: &str,
    out: &mut ResolutionOutput,
) {
    // Stage 1 & 2: Direct import match (`fmt.Println`, `util.Helper`), unless shadowed by a local binding.
    let has_double_colon = contains_double_colon(qualifier);
    let is_path = call.qualifier_is_path || has_double_colon;
    let scoped_binding = (!is_path)
        .then(|| find_binding_in_scope(index, call.file_id, Some(caller_id), call.span, qualifier))
        .flatten();
    let shadowed_by_local =
        scoped_binding.is_some_and(|binding| binding.enclosing_callable.is_some());
    // In a language that spells every module access as a path (`io::stdin()`), `io.read(..)`
    // is a method on a value named `io` (a binding the adapter did not record), never a
    // function of the external module `use std::io` imports; only the adapter's spelling of
    // a bare imported call (`service_fn.service_fn`) or a macro (`ptr::addr_of!`) reaches it.
    let marks_paths = marks_path_qualifiers(index, call.file_id);
    let path_like = is_path
        || marks_paths
            && (call.callee.ends_with('!')
                || names_imported_item(
                    index,
                    call.file_id,
                    qualifier,
                    call.callee.trim_end_matches('!'),
                ));
    let value_qualifier =
        !path_like && marks_paths && imports_item_as(index, call.file_id, qualifier);
    let mut import_hint = LookupHint::Unknown;
    if !shadowed_by_local {
        let matched = match_file_import(index, registry, call.file_id, qualifier);
        match matched {
            Some(ResolvedType::External { is_stdlib, origin }) if !value_qualifier => {
                let is_stdlib_inherent = is_stdlib
                    && matches!(
                        call.callee.as_str(),
                        "new"
                            | "with_capacity"
                            | "from_raw"
                            | "into_raw"
                            | "from"
                            | "default"
                            | "from_utf8"
                            | "from_utf8_lossy"
                            | "from_bytes"
                            | "clone"
                            | "as_str"
                            | "as_ref"
                    );
                if !is_stdlib_inherent
                    && emit_extension_methods(
                        index,
                        registry,
                        caller_id,
                        call,
                        qualifier,
                        Some(&origin),
                        out,
                    )
                {
                    return;
                }
                push_external(
                    index,
                    call,
                    caller_id,
                    is_stdlib,
                    &origin,
                    &call.callee,
                    out,
                );
                return;
            }
            Some(ResolvedType::Package(dir)) => {
                if emit_package_call(
                    index,
                    caller_id,
                    &dir,
                    &call.callee,
                    call.span.start_line,
                    out,
                ) || is_qualified_conversion(index, caller_id, call, qualifier, out)
                    || emit_scope_construction(index, caller_id, call, &dir, out)
                    || has_double_colon
                        && emit_path_type_fallback(index, registry, caller_id, call, qualifier, out)
                {
                    return;
                }
                import_hint = LookupHint::Known(Some(ResolvedType::Package(dir)));
            }
            // `proto::h1::dispatch::Server::new(..)`: an import of the type from the module
            // its path names (and that module's re-exports), never a same-named type elsewhere.
            Some(ResolvedType::Internal(inner)) if has_double_colon => {
                emit_internal_method_call(
                    index,
                    registry,
                    caller_id,
                    call,
                    (&inner.name, &inner.ids, &inner.type_args),
                    out,
                );
                return;
            }
            other => {
                import_hint = LookupHint::Known(other);
            }
        }
    }

    if emit_static_field_call(index, registry, caller_id, call, qualifier, out)
        || !shadowed_by_local
            && emit_default_export_member_call(index, caller_id, call, qualifier, out)
        || emit_merged_binding_call(
            index,
            registry,
            caller_id,
            call,
            qualifier,
            scoped_binding,
            out,
        )
    {
        return;
    }

    // Stage 3: Receiver type propagation (`s.Run()`, `s.store.Save()`, `r.Run()`).
    let binding_hint = if is_path {
        LookupHint::Unknown
    } else {
        LookupHint::Known(scoped_binding)
    };
    let recv_type = resolve_path_or_expr_type_with_hints(
        index,
        registry,
        call.file_id,
        Some(caller_id),
        call.span,
        qualifier,
        is_path || path_like && !shadowed_by_local,
        RootHints::new(binding_hint, import_hint),
    );

    if call.callee == "#deref" {
        if let ResolvedType::Internal(inner) = recv_type
            && !inner.ids.is_empty()
            && let MethodLookup::Found(found) = index.find_type_methods(&inner.ids, "deref", 0)
        {
            let direct = prefer_trait_members(index, found);
            if !direct.is_empty() {
                emit_overload_set(index, registry, caller_id, call, &inner.ids, &direct, out);
            }
        }
        return;
    }

    match recv_type {
        ResolvedType::External { is_stdlib, origin } => {
            let ext_type_hint = qualifier
                .strip_suffix("#ext")
                .and_then(|base| base.rsplit('.').next())
                .filter(|seg| !seg.is_empty())
                .or_else(|| {
                    (qualifier == "self")
                        .then(|| {
                            let caller = index.callables.get(caller_id.idx())?;
                            caller.owner_type.as_deref()
                        })
                        .flatten()
                });
            if emit_extension_methods(
                index,
                registry,
                caller_id,
                call,
                qualifier,
                ext_type_hint.or(Some(&origin)),
                out,
            ) || emit_unconstrained_blanket_method_call(index, registry, caller_id, call, out)
                || emit_wrapper_extension_methods(index, registry, caller_id, call, qualifier, out)
                || emit_fallible_ext_trait_method(index, registry, caller_id, call, out)
            {
                return;
            }
            push_external(
                index,
                call,
                caller_id,
                is_stdlib,
                &origin,
                &call.callee,
                out,
            );
        }
        ResolvedType::Package(dir) => {
            if !emit_package_call(
                index,
                caller_id,
                &dir,
                &call.callee,
                call.span.start_line,
                out,
            ) && !is_qualified_conversion(index, caller_id, call, qualifier, out)
                && !emit_scope_construction(index, caller_id, call, &dir, out)
            {
                push_unresolved(index, call, "unresolved package call", out);
            }
        }
        ResolvedType::Internal(inner) => {
            let before_edges = out.edges.len();
            let before_ext = out.externals.len();
            let before_unres = out.unresolved.len();
            emit_internal_method_call(
                index,
                registry,
                caller_id,
                call,
                (&inner.name, &inner.ids, &inner.type_args),
                out,
            );
            // If the inner type had no matching method (only fell through to external embed or
            // unresolved), check trait impls on any smart-pointer wrapper (`Arc<T>`, `Rc<T>`,
            // `Box<T>`, `Pin<T>`) that wrapped this receiver.
            if out.edges.len() == before_edges
                && (!inner.wrappers.is_empty()
                    || index
                        .files
                        .get(call.file_id.idx())
                        .is_some_and(|file| file.language_id == "rust"))
            {
                let mut wrapper_names: Vec<String> = inner.wrappers.clone();
                if index
                    .files
                    .get(call.file_id.idx())
                    .is_some_and(|file| file.language_id == "rust")
                    && let Some((_, raw_wrap)) = declared_type_text(
                        index,
                        registry,
                        (call.file_id, Some(caller_id), call.span),
                        &format!("{qualifier}#wrapper"),
                        0,
                    )
                    && !wrapper_names.contains(&raw_wrap)
                {
                    wrapper_names.push(raw_wrap);
                }
                for wrapper in &wrapper_names {
                    let ext_saved = out.externals.len();
                    let unres_saved = out.unresolved.len();
                    if emit_extension_methods(
                        index,
                        registry,
                        caller_id,
                        call,
                        "",
                        Some(wrapper),
                        out,
                    ) {
                        out.externals.truncate(before_ext);
                        out.unresolved.truncate(before_unres);
                        break;
                    }
                    out.externals.truncate(ext_saved);
                    out.unresolved.truncate(unres_saved);
                }
            }
        }
        ResolvedType::Union(members) => {
            emit_union_method_call(index, registry, caller_id, call, &members, out);
        }
        ResolvedType::InterfaceLiteral(literal)
            if literal.methods.iter().any(|sig| sig.name == call.callee) =>
        {
            emit_literal_interface_dispatch(
                index,
                caller_id,
                call,
                literal.file_id,
                &literal.methods,
                out,
            );
        }
        ResolvedType::Builtin | ResolvedType::InterfaceLiteral(_) => {
            // A builtin receiver's own methods are not in the workspace; any other callee
            // (no extension method declares it) is reported, not dropped. A callee that is
            // also its own callback argument is resolved as a function value below (the Rust
            // adapter routes a bare call that a method name shadows that way, e.g. `stats(&low)`).
            if !emit_extension_methods(index, registry, caller_id, call, qualifier, None, out)
                && !emit_unconstrained_blanket_method_call(index, registry, caller_id, call, out)
                && !emit_wrapper_extension_methods(index, registry, caller_id, call, qualifier, out)
                && !is_builtin_method_call(index, registry, call)
                && !call.callback_args().contains(&call.callee)
            {
                push_unresolved(index, call, "method not found on receiver type", out);
            }
        }
        ResolvedType::Unknown => {
            // `be_u8.map(..)` on a Rust fn item (`src/number/complete.rs`).
            if marks_paths
                && !is_path
                && let Some((owner, id)) = fn_item_trait(
                    index,
                    (call.file_id, Some(caller_id), call.span),
                    qualifier,
                    &call.callee,
                )
            {
                emit_internal_method_call(
                    index,
                    registry,
                    caller_id,
                    call,
                    (&owner, &[id], &[]),
                    out,
                );
                return;
            }
            // Namespace-qualified calls (e.g. C++ `sample::info`, `details::fmt_helper::...`).
            let ns_tail = qualifier.rsplit("::").next().unwrap_or(qualifier).trim();
            if emit_namespace_call(
                index,
                caller_id,
                ns_tail,
                &call.callee,
                call.span.start_line,
                out,
            ) {
                return;
            }
            if !is_path
                && (emit_unconstrained_blanket_method_call(index, registry, caller_id, call, out)
                    || emit_wrapper_extension_methods(
                        index, registry, caller_id, call, qualifier, out,
                    )
                    || emit_fallible_ext_trait_method(index, registry, caller_id, call, out))
            {
                return;
            }
            if is_builtin_method_call(index, registry, call) {
                return;
            }
            let ctx = (call.file_id, Some(caller_id), call.span);
            // A module-scoped language's boundary keeps its module origin
            // ([`module_scoped_external`], applied to this unresolved call in `resolve_one`).
            if !index.extends_external_type(&call.callee)
                && !index.runs_workspace_trait_method(&call.callee)
                && module_scoped_external(index, registry, caller_id, call).is_none()
                && let Some((is_stdlib, origin, tail)) =
                    external_chain_head(index, registry, ctx, qualifier, 0)
            {
                // Named by the chain it runs on (`re.compile.match.span`), never as the
                // origin's own function (`re.span`).
                let member = format!("{}.{}", tail.trim_start_matches('.'), call.callee);
                push_external(
                    index,
                    call,
                    caller_id,
                    is_stdlib,
                    &origin,
                    member.trim_start_matches('.'),
                    out,
                );
            } else {
                push_unresolved(index, call, "unknown receiver type", out);
            }
        }
    }
}

/// Checks `{qualifier}#wrapper` (recorded for `Arc::new(..)` / `Rc::new(..)` / `Box::new(..)` /
/// `Pin::new(..)`) for trait extension methods implemented on the smart-pointer wrapper itself.
fn emit_wrapper_extension_methods(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    qualifier: &str,
    out: &mut ResolutionOutput,
) -> bool {
    if qualifier.is_empty()
        || index
            .files
            .get(call.file_id.idx())
            .is_none_or(|file| file.language_id != "rust")
    {
        return false;
    }
    let Some((_, raw_wrap)) = declared_type_text(
        index,
        registry,
        (call.file_id, Some(caller_id), call.span),
        &format!("{qualifier}#wrapper"),
        0,
    ) else {
        return false;
    };
    let ext_saved = out.externals.len();
    let unres_saved = out.unresolved.len();
    if emit_extension_methods(index, registry, caller_id, call, "", Some(&raw_wrap), out) {
        return true;
    }
    out.externals.truncate(ext_saved);
    out.unresolved.truncate(unres_saved);
    false
}

/// Dispatches a Rust method call on an `Unknown` or `External` receiver (e.g. `.await` on an
/// external future or combinator) to a unique in-scope workspace `Result`/`Option` extension
/// trait (`stdlib_blanket_traits["Result"]` / `["Option"]`) when the method is not a builtin.
fn emit_fallible_ext_trait_method(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    out: &mut ResolutionOutput,
) -> bool {
    if call.qualifier_is_path
        || index.stdlib_blanket_traits.is_empty()
        || index
            .files
            .get(call.file_id.idx())
            .is_none_or(|file| file.language_id != "rust")
        || is_builtin_method_call(index, registry, call)
    {
        return false;
    }
    // When the receiver expression clearly produces an `Option` (e.g. `Option.to_str()`,
    // `x.get()`, `x.first()`, `x.ok()`), try `Option`-only extension traits first so a
    // same-named `Result` extension trait in scope does not cause ambiguity.
    let qual = call.qualifier.as_deref().unwrap_or("");
    let looks_option = qual.starts_with("Option.")
        || [
            ".to_str()",
            ".get()",
            ".first()",
            ".last()",
            ".next()",
            ".pop()",
            ".ok()",
            ".find()",
            ".strip_prefix()",
            ".strip_suffix()",
            ".parent()",
            ".file_name()",
            ".from_value()",
            ".downcast_ref()",
        ]
        .iter()
        .any(|suffix| qual.ends_with(suffix));
    if looks_option {
        let opt_traits = index.stdlib_blankets_of("Option");
        if !opt_traits.is_empty() {
            let opt_only: Vec<TypeId> = opt_traits
                .iter()
                .copied()
                .filter(|&id| super::types::is_fallible_only_trait(index, id))
                .collect();
            if !opt_only.is_empty()
                && emit_in_scope_blanket_trait_method(
                    index,
                    registry,
                    caller_id,
                    call,
                    |id| opt_only.contains(&id),
                    out,
                )
            {
                return true;
            }
        }
    }
    let mut candidate_traits: Vec<TypeId> = Vec::new();
    for stdlib_ty in ["Result", "Option"] {
        for &trait_id in index.stdlib_blankets_of(stdlib_ty) {
            if super::types::is_fallible_only_trait(index, trait_id)
                && !candidate_traits.contains(&trait_id)
            {
                candidate_traits.push(trait_id);
            }
        }
    }
    if !candidate_traits.is_empty()
        && emit_in_scope_blanket_trait_method(
            index,
            registry,
            caller_id,
            call,
            |id| candidate_traits.contains(&id),
            out,
        )
    {
        return true;
    }
    // Slice-only extension traits (`impl<T> SliceExt<T> for [T]`, e.g. `v.try_map(...)`):
    // dispatch when the trait is exclusively registered on `slice`/`Vec` and in scope.
    let mut slice_traits: Vec<TypeId> = Vec::new();
    for stdlib_ty in ["slice", "Vec"] {
        for &trait_id in index.stdlib_blankets_of(stdlib_ty) {
            let slice_only = index.stdlib_blanket_traits.iter().all(|(ty, list)| {
                matches!(ty.as_str(), "slice" | "Vec") || !list.contains(&trait_id)
            });
            if slice_only && !slice_traits.contains(&trait_id) {
                slice_traits.push(trait_id);
            }
        }
    }
    if !slice_traits.is_empty() {
        return emit_in_scope_blanket_trait_method(
            index,
            registry,
            caller_id,
            call,
            |id| slice_traits.contains(&id),
            out,
        );
    }
    false
}

/// Whether `name` is a method through which a container or wrapper hands back a value it holds,
/// or an identity-like helper returning its argument: an external chain passing one may yield a
/// workspace value (`Optional.of(ws).get().run()`).
#[expect(
    clippy::too_many_lines,
    reason = "O(1) match table of element-accessor method names"
)]
fn is_element_accessor(name: &str) -> bool {
    matches!(
        name,
        "get"
            | "getOrDefault"
            | "orElse"
            | "orElseGet"
            | "orElseThrow"
            | "getValue"
            | "getKey"
            | "unwrap"
            | "unwrap_or"
            | "unwrap_or_default"
            | "unwrap_or_else"
            | "expect"
            | "next"
            | "previous"
            | "peek"
            | "poll"
            | "pop"
            | "take"
            | "first"
            | "last"
            | "iter"
            | "iter_mut"
            | "into_iter"
            | "values"
            | "items"
            | "keys"
            | "entrySet"
            | "stream"
            | "map"
            | "flatMap"
            | "and_then"
            | "filter"
            | "find"
            | "collect"
            | "reduce"
            | "fold"
            | "join"
            | "result"
            | "borrow"
            | "borrow_mut"
            | "lock"
            | "read"
            | "write"
            | "load"
            | "deref"
            | "as_ref"
            | "as_mut"
            | "clone"
            | "cloned"
            | "copied"
            | "apply"
            | "call"
            | "invoke"
            | "__getitem__"
            | "__call__"
            | "__enter__"
            | "__aenter__"
            | "Load"
            | "Value"
            | "Get"
            | "Elem"
            | "Interface"
            | "Pointer"
            | "Pop"
            | "Front"
            | "Back"
            | "Next"
            | "Prev"
            | "checkNotNull"
            | "requireNonNull"
            | "requireNonNullElse"
            | "verifyNotNull"
            | "firstNonNull"
            | "getOnlyElement"
            | "getFirst"
            | "getLast"
            | "getUnchecked"
            | "getUninterruptibly"
            | "getDone"
            | "cast"
            | "identity"
            | "orNull"
            | "partial"
            | "copy"
            | "deepcopy"
            | "replace"
            | "swap"
            | "gather"
            | "wait_for"
            | "as_deref"
            | "as_deref_mut"
            | "as_pin_mut"
            | "get_mut"
            | "get_ref"
            | "into_inner"
            | "inner"
            | "downcast"
            | "downcast_ref"
            | "downcast_mut"
            | "body"
            | "body_mut"
            | "into_body"
            | "into_parts"
            | "data"
            | "extensions"
            | "extensions_mut"
            | "getData"
            | "getResult"
            | "getSource"
            | "getAttachment"
            | "unpack"
    )
}

/// Whether `name` is a generic wrapper whose value is the one it was built from, reached through
/// it (`Pin::new(&mut self.conn).poll_catch(cx)` in `src/proto/h1/dispatch.rs` runs the
/// workspace `Dispatcher::poll_catch` by auto-deref), or a helper returning its argument
/// (`Preconditions.checkNotNull(x)`): an external chain rooted at one may yield a workspace
/// value.
fn is_generic_wrapper(name: &str) -> bool {
    matches!(
        name,
        "Pin"
            | "Box"
            | "Rc"
            | "Arc"
            | "Weak"
            | "Cow"
            | "Cell"
            | "RefCell"
            | "Mutex"
            | "RwLock"
            | "Option"
            | "Some"
            | "Ok"
            | "Err"
            | "Result"
            | "Vec"
            | "VecDeque"
            | "HashMap"
            | "BTreeMap"
            | "HashSet"
            | "BTreeSet"
            | "ManuallyDrop"
            | "MaybeUninit"
            | "NonNull"
            | "Wrapping"
            | "AssertUnwindSafe"
            | "Reverse"
            | "OnceCell"
            | "OnceLock"
            | "LazyLock"
            | "Lazy"
            | "mem"
            | "ptr"
            | "Optional"
            | "AtomicReference"
            | "Objects"
            | "Preconditions"
            | "Verify"
            | "MoreObjects"
            | "Iterables"
            | "Iterators"
            | "Lists"
            | "Sets"
            | "Maps"
            | "Futures"
            | "Collections"
            | "Arrays"
            | "Stream"
            | "ImmutableList"
            | "ImmutableMap"
            | "ImmutableSet"
            | "List"
            | "Map"
            | "Set"
            | "CompletableFuture"
            | "ThreadLocal"
            | "SoftReference"
            | "WeakReference"
            | "functools"
            | "copy"
            | "typing"
            | "weakref"
            | "itertools"
            | "operator"
            | "asyncio"
            | "contextlib"
            | "reflect"
            | "atomic"
            | "unsafe"
            | "slices"
    )
}

/// The external origin a call's untyped receiver chain starts from: `logging.getLogger(..)`
/// for `logger.error()` after `logger = logging.getLogger(__name__)` (e.g.
/// `pkg/dependencies/utils.py`), or `Command` for `Command::new("rustc").arg(..)`
/// (`build.rs`). The chain's root resolves to an external import or type, directly
/// or (up to three assignments deep) as a binding assigned from such a chain. `None`, leaving
/// the call unresolved, when the chain names a workspace type, indexes, is a collection's
/// element (`bytes#elem`), starts at an [`is_generic_wrapper`] name or passes through an
/// [`is_element_accessor`] method, any of which may hand back a workspace value.
#[expect(
    clippy::too_many_lines,
    reason = "handles direct external/generated roots, prefix peeling, and binding/import recursion"
)]
fn external_chain_head(
    index: &Workspace,
    registry: &Registry,
    (file_id, caller, span): (FileId, Option<CallableId>, Span),
    raw_chain: &str,
    depth: u8,
) -> Option<(bool, String, String)> {
    let chain = trim_fast(raw_chain);
    let root_len = chain
        .find(|ch: char| !(ch.is_alphanumeric() || matches!(ch, '_' | '/' | '$')))
        .unwrap_or(chain.len());
    let (root, rest) = chain.split_at(root_len);
    let root_name = root.rsplit(['/', '$']).next().unwrap_or(root);
    let stripped = strip_call_args(rest);
    if root.is_empty()
        || depth > 5
        || stripped.contains(['[', '#'])
        || stripped.contains("=>")
        || is_generic_wrapper(root_name)
    {
        return None;
    }
    let has_blocking_tail = |tail: &str| -> bool {
        let accessor = strip_call_args(tail)
            .split('(')
            .filter_map(|before| {
                before
                    .rsplit(|ch: char| !(ch.is_alphanumeric() || ch == '_'))
                    .next()
            })
            .any(|name| is_element_accessor(name) || index.runs_workspace_trait_method(name));
        let workspace_type = tail
            .split(|ch: char| !(ch.is_alphanumeric() || ch == '_'))
            .filter(|token| {
                !token.is_empty() && !token.as_bytes().first().is_some_and(u8::is_ascii_digit)
            })
            .any(|token| {
                matches!(
                    index.lookup_type(file_id, token),
                    TypeLookup::Found(ids)
                        if !ids.is_empty() && !index.is_generated_reference(file_id, &ids)
                )
            });
        accessor || workspace_type
    };
    let root_type = resolve_path_or_expr_type(index, registry, file_id, caller, span, root, false);
    if let ResolvedType::External { is_stdlib, origin } = root_type {
        if has_blocking_tail(chain) {
            return None;
        }
        // `io/metrics/client/Counter` spells the origin itself, and a binding (`b` of type
        // `Directory.Builder`) is named by its origin type; any other root (`Command`, from
        // `std::process`) is a member of the origin.
        let spelled = root.replace(['/', '$'], ".");
        let tail = if spelled == origin
            || find_binding_in_scope(index, file_id, caller, span, root).is_some()
        {
            stripped.into_owned()
        } else {
            format!(".{root}{stripped}")
        };
        return Some((is_stdlib, origin, tail));
    }
    if let ResolvedType::Internal(inner) = &root_type {
        if index.is_generated_reference(file_id, &inner.ids) {
            if has_blocking_tail(chain) {
                return None;
            }
            return Some((
                false,
                format!("generated::{}", inner.name),
                stripped.into_owned(),
            ));
        }
        // A workspace object/class prefix whose field or method returns an external or generated
        // type (`this.executionContext.metadata.getBuilder()`, `this.deadlined().withInterceptors()`,
        // `ResourceParser.parseDownloadBlobRequest().getBlob()`).
        if !rest.is_empty() {
            return external_chain_prefix(
                index,
                registry,
                (file_id, caller, span),
                chain,
                root_type,
                &has_blocking_tail,
            );
        }
        return None;
    }
    if !matches!(root_type, ResolvedType::Unknown) || has_blocking_tail(chain) {
        return None;
    }
    if let Some(binding) = find_binding_in_scope(index, file_id, caller, span, root) {
        let (BindingSource::CallReturn {
            expr,
            return_index: _,
        }
        | BindingSource::FieldAccess { expr }
        | BindingSource::CollectionElem { collection: expr }
        | BindingSource::Alias { target: expr }) = &binding.source
        else {
            return None;
        };
        let (is_stdlib, origin, tail) = external_chain_head(
            index,
            registry,
            (file_id, caller, span),
            expr,
            depth.saturating_add(1),
        )?;
        return Some((is_stdlib, origin, format!("{tail}{stripped}")));
    }
    // An imported workspace module-level binding (`from pkg.logger import logger` where
    // `pkg/logger.py` defines `logger = logging.getLogger("pkg")`).
    let (target_file, target_span, target_expr) =
        imported_module_binding_expr(index, file_id, root)?;
    let (is_stdlib, origin, tail) = external_chain_head(
        index,
        registry,
        (target_file, None, target_span),
        &target_expr,
        depth.saturating_add(1),
    )?;
    Some((is_stdlib, origin, format!("{tail}{stripped}")))
}

/// Walks top-level dot prefixes of `chain` (outside parentheses) in a single `O(K)` pass to
/// find the first prefix whose resolved type is external or a generated reference, provided
/// the remaining suffix is clean.
fn external_chain_prefix(
    index: &Workspace,
    registry: &Registry,
    (file_id, caller, span): (FileId, Option<CallableId>, Span),
    chain: &str,
    root_type: ResolvedType,
    has_blocking_tail: &dyn Fn(&str) -> bool,
) -> Option<(bool, String, String)> {
    let (is_stdlib, origin, dot_idx) = find_external_or_generated_prefix(
        index,
        registry,
        (file_id, caller, span),
        chain,
        root_type,
        has_blocking_tail,
    )?;
    let suffix = chain.get(dot_idx..)?;
    Some((is_stdlib, origin, strip_call_args(suffix).into_owned()))
}

/// If `name` is explicitly imported from a workspace file that declares a module-level binding
/// for that symbol, returns `(target_file_id, scope_span, expr)` for `CallReturn`/`FieldAccess`/`Alias`.
fn imported_module_binding_expr(
    index: &Workspace,
    file_id: FileId,
    name: &str,
) -> Option<(FileId, Span, String)> {
    let file = index.files.get(file_id.idx())?;
    for (import_idx, import) in file.imports.iter().enumerate() {
        if import.is_glob {
            continue;
        }
        let local = import.alias.as_deref().or(import.symbol.as_deref());
        if local != Some(name) {
            continue;
        }
        let symbol = import.symbol.as_deref().unwrap_or(name);
        let ImportTarget::File(target_id) = index.import_target(file_id, import_idx) else {
            continue;
        };
        for binding in index.file_bindings_named(target_id, symbol) {
            if binding.enclosing_callable.is_some() {
                continue;
            }
            let (BindingSource::CallReturn {
                expr,
                return_index: _,
            }
            | BindingSource::FieldAccess { expr }
            | BindingSource::Alias { target: expr }) = &binding.source
            else {
                continue;
            };
            return Some((target_id, binding.scope_span, expr.clone()));
        }
    }
    None
}

/// Whether the call's adapter names its callee a ubiquitous builtin method
/// (`is_builtin_method`), which is never reported unresolved.
fn is_builtin_method_call(index: &Workspace, registry: &Registry, call: &IndexedCall) -> bool {
    index
        .files
        .get(call.file_id.idx())
        .and_then(|file| registry.by_id(file.language_id))
        .is_some_and(|adapter| adapter.is_builtin_method(&call.callee))
}

/// `Type.FIELD.m()`, which the adapter spells `pkg/Type$FIELD.m()`, where `Type` is a
/// workspace type declaring no nested `FIELD`: a field of `Type` (or of a supertype) names the
/// receiver, whose declared type owns the call. `SimpleBufferedInput.BufferPool.borrow()`
/// (`ControllableInputStream.java`) calls `SoftPool.borrow` through
/// `static final SoftPool<byte[]> BufferPool` (`SimpleBufferedInput.java`). A field takes
/// precedence over an inherited member type of the same name (JLS 6.5.2). Returns `false`
/// when the qualifier is not such a field.
fn emit_static_field_call(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    qualifier: &str,
    out: &mut ResolutionOutput,
) -> bool {
    if !qualifier.contains('$') {
        return false;
    }
    let Some((outer, member)) = index.workspace_type_member(call.file_id, qualifier) else {
        return false;
    };
    let Some((field_file, field_type)) = index
        .find_type_field(&[outer], member, 0)
        .filter(|(_, ty)| !ty.is_empty())
    else {
        return false;
    };
    if let TypeLookup::Found(ids) = index.lookup_type(field_file, &field_type) {
        let owner = normalize_type_name(&field_type);
        emit_internal_method_call(index, registry, caller_id, call, (owner, &ids, &[]), out);
    } else if let Some(ResolvedType::External { is_stdlib, origin }) =
        match_file_import(index, registry, field_file, &clean_type_path(&field_type))
    {
        // `static final String NamespaceXml` (`Parser.java`): `java.lang.String`.
        push_external(
            index,
            call,
            caller_id,
            is_stdlib,
            &origin,
            &call.callee,
            out,
        );
    } else {
        push_unresolved(index, call, "unresolved static field type", out);
    }
    true
}

/// `crate::proto::h2::Server::new(..)` whose module shows no `Server` (one declared inside
/// an unexpanded macro, or re-exported in a way the index does not follow): the same-named
/// types the bare name reaches possibly own the call.
fn emit_path_type_fallback(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    qualifier: &str,
    out: &mut ResolutionOutput,
) -> bool {
    let Some(tail) = qualifier.rsplit_once("::").map(|(_, tail)| tail.trim()) else {
        return false;
    };
    let (name, ids) = match resolve_path_or_expr_type(
        index,
        registry,
        call.file_id,
        Some(caller_id),
        call.span,
        tail,
        true,
    ) {
        ResolvedType::Internal(inner) => (inner.name, inner.ids),
        // Several same-named types and no scope to choose by: each one.
        ResolvedType::External {
            is_stdlib: _,
            origin: _,
        }
        | ResolvedType::Package(_)
        | ResolvedType::Union(_)
        | ResolvedType::Builtin
        | ResolvedType::InterfaceLiteral(_)
        | ResolvedType::Unknown => (
            tail.to_owned(),
            index.same_language_types_named(call.file_id, tail),
        ),
    };
    if ids.is_empty() {
        return false;
    }
    let start = out.edges.len();
    emit_internal_method_call(index, registry, caller_id, call, (&name, &ids, &[]), out);
    for edge in out.edges.get_mut(start..).into_iter().flatten() {
        edge.possible = edge.possible.or(Some(PossibleReason::FallbackNameMatch));
    }
    true
}

/// Emits direct edges for calls qualified by a workspace namespace/package name (e.g. `sample::info`).
fn emit_namespace_call(
    index: &Workspace,
    caller_id: CallableId,
    namespace: &str,
    callee: &str,
    line: u32,
    out: &mut ResolutionOutput,
) -> bool {
    let Some(cids) = index.callables_named(callee) else {
        return false;
    };
    let mut matched = false;
    for &cid in cids {
        if let Some(callable) = index.callables.get(cid.idx())
            && callable.owner_type.is_none()
            && index
                .files
                .get(callable.file_id.idx())
                .and_then(|file| file.package.as_deref())
                == Some(namespace)
        {
            out.edges.push(ResolvedEdge {
                from: caller_id,
                to: cid,
                dispatch: DispatchKind::Direct,
                line,
                possible: None,
            });
            matched = true;
        }
    }
    matched
}

/// A method call on a union receiver (`x: A | B`; `x.m()`): each member that has the method
/// is a target. An edge is possible unless every member reaches its target (a method they
/// share through a common base). A member lacking the method adds no unresolved site when
/// another member resolves the call.
fn emit_union_method_call(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    members: &[ResolvedType],
    out: &mut ResolutionOutput,
) {
    let (edges, narrowed, unresolved) = (out.edges.len(), out.narrowed.len(), out.unresolved.len());
    let externals = out.externals.len();
    let mut reached: Vec<FxHashSet<CallableId>> = Vec::new();
    for member in members {
        let ResolvedType::Internal(inner) = member else {
            // `verify: ssl.SSLContext | str | bool`: an external member's method is a target,
            // never reached by the other members. An alternative the workspace cannot type
            // reaches no target for certain.
            if let ResolvedType::External { is_stdlib, origin } = member {
                let start = out.externals.len();
                push_external(
                    index,
                    call,
                    caller_id,
                    *is_stdlib,
                    origin,
                    &call.callee,
                    out,
                );
                for hit in out.externals.get_mut(start..).into_iter().flatten() {
                    hit.possible = Some(PossibleReason::UnionMember);
                }
            }
            reached.push(FxHashSet::default());
            continue;
        };
        let (start, narrowed_start) = (out.edges.len(), out.narrowed.len());
        emit_internal_method_call(
            index,
            registry,
            caller_id,
            call,
            (&inner.name, &inner.ids, &inner.type_args),
            out,
        );
        let targets = out
            .edges
            .get(start..)
            .into_iter()
            .flatten()
            .map(|edge| edge.to);
        let narrowed_targets = out
            .narrowed
            .get(narrowed_start..)
            .into_iter()
            .flatten()
            .map(|entry| entry.edge.to);
        reached.push(targets.chain(narrowed_targets).collect());
    }
    if out.edges.len() == edges && out.externals.len() == externals {
        // No member resolved the call: keep the first member's unresolved site only.
        let first = out
            .unresolved
            .get(unresolved..)
            .and_then(|added| added.first())
            .is_some();
        out.unresolved
            .truncate(unresolved.saturating_add(usize::from(first)));
        return;
    }
    out.unresolved.truncate(unresolved);
    let mut seen = FxHashSet::default();
    retain_from(&mut out.edges, edges, |edge| {
        seen.insert((edge.to, edge.dispatch))
    });
    let every = |to: CallableId| reached.iter().all(|targets| targets.contains(&to));
    for edge in out.edges.get_mut(edges..).into_iter().flatten() {
        if !every(edge.to) {
            edge.possible = edge.possible.or(Some(PossibleReason::UnionMember));
        }
    }
    for entry in out.narrowed.get_mut(narrowed..).into_iter().flatten() {
        if !every(entry.edge.to) {
            entry.edge.possible = entry.edge.possible.or(Some(PossibleReason::UnionMember));
        }
    }
}

/// Whether `target` is a trait's member: declared in a trait impl
/// ([`crate::hir::Callable::implements`]) or by an interface itself (a provided method).
fn is_trait_member(index: &Workspace, target: CallableId) -> bool {
    index.callables.get(target.idx()).is_none_or(|callable| {
        callable.implements.is_some()
            || callable.owner_type.as_deref().is_some_and(|owner| {
                let owners = owner_type_ids(index, callable.file_id, owner);
                !owners.is_empty() && all_interfaces(index, &owners)
            })
    })
}

/// Whether `target` is declared in an impl of a trait outside the workspace
/// (`impl external_io::AsyncWrite for Compat<T> { fn is_write_vectored }`). Such a method
/// never runs through a workspace trait that declares the name itself: a receiver bounded by
/// both would make the call ambiguous.
fn implements_external(index: &Workspace, target: CallableId) -> bool {
    index.callables.get(target.idx()).is_some_and(|callable| {
        callable.implements.as_deref().is_some_and(|implements| {
            matches!(
                index.lookup_type(callable.file_id, implements),
                TypeLookup::External { import_path: _ }
            )
        })
    })
}

/// Whether the interface `iface` declares (or inherits) a method named like `call`'s callee,
/// as a requirement or as a provided method with a body (Rust `fn is_write_vectored(&self)
/// -> bool { false }` in `trait Write`, which the trait's requirement list leaves out).
fn declares(index: &Workspace, iface: TypeId, call: &IndexedCall) -> bool {
    index
        .interface_method_set_ref(iface)
        .iter()
        .any(|(_, sig)| sig.name == call.callee)
        || !owner_methods(index, "", &[iface], &call.callee).is_empty()
}

/// Whether `iface` (or its workspace superinterfaces) declares a constructor compatible with `call`.
fn iface_declares_compatible_ctor(index: &Workspace, iface: TypeId, call: &IndexedCall) -> bool {
    let methods = match index.find_type_methods(&[iface], &call.callee, 0) {
        MethodLookup::Found(found) => found,
        MethodLookup::ExternalEmbed {
            import_path: _,
            type_name: _,
        }
        | MethodLookup::NotFound => Vec::new(),
    };
    methods.into_iter().any(|cid| {
        index.callables.get(cid.idx()).is_some_and(|callable| {
            callable.kind == CallableKind::Constructor
                && call
                    .arg_count
                    .is_none_or(|count| callable.accepts_arg_count(count))
                && call
                    .arg_labels()
                    .is_none_or(|labels| callable.accepts_arg_labels(labels))
        })
    })
}

/// Resolves a binary operator call (`==`, `!=`, `<`, ...) on an internal type `ids` to a
/// workspace free-function operator (`func ==(lhs: P, rhs: P) -> Bool`) whose first parameter
/// resolves to one of `ids`.
fn emit_operator_free_function(
    index: &Workspace,
    caller_id: CallableId,
    call: &IndexedCall,
    ids: &[TypeId],
    out: &mut ResolutionOutput,
) -> bool {
    if !matches!(
        call.callee.as_str(),
        "==" | "!=" | "<" | "<=" | ">" | ">=" | "+" | "-" | "*" | "/"
    ) {
        return false;
    }
    let Some(cids) = index.callables_named(&call.callee) else {
        return false;
    };
    let mut matched: Vec<CallableId> = Vec::new();
    for &cid in cids {
        let Some(callable) = index.callables.get(cid.idx()) else {
            continue;
        };
        if callable.owner_type.is_some()
            || callable.kind != CallableKind::Function
            || callable.visibility == Visibility::File
        {
            continue;
        }
        let Some(first_param) = callable.param_types.first() else {
            continue;
        };
        if let TypeLookup::Found(param_ids) = index.lookup_type(callable.file_id, first_param)
            && param_ids.iter().any(|pid| ids.contains(pid))
        {
            matched.push(cid);
        }
    }
    if matched.is_empty() {
        return false;
    }
    let possible = (matched.len() > 1).then_some(PossibleReason::AmbiguousOverload);
    for to in matched {
        out.edges.push(ResolvedEdge {
            from: caller_id,
            to,
            dispatch: DispatchKind::Direct,
            line: call.span.start_line,
            possible,
        });
    }
    true
}

/// The interfaces among the recorded bounds of `call`'s receiver binding that declare the
/// callee: `io` in `fn new(io: T)` with `T: Read + Write` is typed by its first bound
/// `Read`, but `io.is_write_vectored()` is `Write`'s
/// ([`crate::hir::Binding::bounds`]). Empty when the binding records no bounds or none of
/// them is a workspace interface declaring the callee.
fn declaring_bounds(index: &Workspace, call: &IndexedCall) -> Vec<TypeId> {
    let Some(binding) = call.qualifier.as_deref().and_then(|qualifier| {
        find_binding_in_scope(
            index,
            call.file_id,
            call.enclosing_callable,
            call.span,
            qualifier,
        )
    }) else {
        return Vec::new();
    };
    let mut declaring: Vec<TypeId> = Vec::new();
    for bound in binding.bounds() {
        let TypeLookup::Found(ids) = index.lookup_type(binding.file_id, bound) else {
            continue;
        };
        if !all_interfaces(index, &ids) {
            continue;
        }
        for iface in index.expand_aliases(&ids) {
            if declares(index, iface, call) && !declaring.contains(&iface) {
                declaring.push(iface);
            }
        }
    }
    declaring
}

/// Dispatches a call on an interface receiver of static type `ids` to each implementer's
/// method of its name, returning whether any edge was emitted. Each edge is labeled by the
/// implementer's evidence ([`Workspace::dispatch_possible`]): a requirement the interface
/// declares by signature (Go `Run()`), or a member every interface has implicitly (Java
/// `equals`). Where the language records the trait of every trait member
/// ([`Adapter::trait_members_record_implements`], Rust), a trait-typed receiver offers only
/// its bounds' members, so a callee no recorded bound declares comes from a bound the
/// receiver's type does not record (`B: Buf + Other`, typed `Buf`): its edges are possible.
/// An inherent method never runs through a binding the body itself types by a bound (`b` in
/// `fn f<B: Buf>(b: B)`), so it gets none there; a field chain (`job.latch`, field
/// `latch: L`) is typed by its bound only for want of the instantiation, so it stays possible.
/// A binding typed by its first bound whose other recorded bounds declare the callee
/// dispatches through those ([`declaring_bounds`]), and a declared callee never reaches a
/// method of an external trait's impl ([`implements_external`]).
fn emit_implementer_dispatch(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    ids: &[TypeId],
    out: &mut ResolutionOutput,
) -> bool {
    let bounds_only =
        call_adapter(index, registry, call).is_some_and(Adapter::trait_members_record_implements);
    let own_binding = call
        .qualifier
        .as_deref()
        .is_some_and(|qualifier| !qualifier.contains('.'));
    let mut ifaces = index.expand_aliases(ids);
    if bounds_only && own_binding && !ifaces.iter().any(|iface| declares(index, *iface, call)) {
        let declaring = declaring_bounds(index, call);
        if !declaring.is_empty() {
            ifaces = declaring;
        }
    }
    let mut matched_any = false;
    for iface in &ifaces {
        let impls = index.interface_impls_of(*iface);
        if impls.is_empty() {
            continue;
        }
        let unrecorded_bound = bounds_only && !declares(index, *iface, call);
        for impl_type in impls {
            let possible = if unrecorded_bound {
                Some(PossibleReason::DispatchNoEvidence)
            } else {
                index.dispatch_possible(*iface, *impl_type)
            };
            for target in owner_methods(index, "", &[*impl_type], &call.callee)
                .into_iter()
                .filter(|cid| {
                    let member = if unrecorded_bound {
                        !own_binding || is_trait_member(index, *cid)
                    } else {
                        !bounds_only || !implements_external(index, *cid)
                    };
                    let visible = index.callables.get(cid.idx()).is_some_and(|callable| {
                        callable.visible_from_module(index, call.file_id)
                            && (callable.kind != CallableKind::Constructor
                                || call
                                    .arg_labels()
                                    .is_none_or(|labels| callable.accepts_arg_labels(labels)))
                    });
                    member && visible && !is_static_callable(index, *cid)
                })
            {
                let is_ctor = index
                    .callables
                    .get(target.idx())
                    .is_some_and(|callable| callable.kind == CallableKind::Constructor);
                if is_ctor && !iface_declares_compatible_ctor(index, *iface, call) {
                    continue;
                }
                out.edges.push(ResolvedEdge {
                    from: caller_id,
                    to: target,
                    dispatch: DispatchKind::DynamicDispatch,
                    line: call.span.start_line,
                    possible,
                });
                matched_any = true;
            }
        }
    }
    matched_any
}

/// Dispatches a call to a method an anonymous interface lists (`t.testEmbeddedByValue()` after
/// `t, ok := srv.(interface{ testEmbeddedByValue() })` in `grpc_gateway`
/// `helloworld_grpc.pb.go:81`)
/// to that method of each workspace type with every listed one
/// ([`Workspace::literal_interface_impls`]). No declaration evidences an implementer of a
/// literal, so each edge is possible, as for a declared interface without evidence. With no
/// workspace implementer the value holds an external type, whose method is not reported.
fn emit_literal_interface_dispatch(
    index: &Workspace,
    caller_id: CallableId,
    call: &IndexedCall,
    file_id: FileId,
    methods: &[MethodSig],
    out: &mut ResolutionOutput,
) {
    for impl_type in index.literal_interface_impls(file_id, methods) {
        for target in owner_methods(index, "", &[impl_type], &call.callee)
            .into_iter()
            .filter(|cid| !is_static_callable(index, *cid))
        {
            out.edges.push(ResolvedEdge {
                from: caller_id,
                to: target,
                dispatch: DispatchKind::DynamicDispatch,
                line: call.span.start_line,
                possible: Some(PossibleReason::DispatchNoEvidence),
            });
        }
    }
}

/// Resolves a method call on an internal struct/class or interface receiver.
#[expect(
    clippy::too_many_lines,
    reason = "sequential fallback chain for internal receiver method resolution"
)]
fn emit_internal_method_call(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    (owner, ids, owner_type_args): (&str, &[TypeId], &[(FileId, String)]),
    out: &mut ResolutionOutput,
) {
    if index.is_generated_reference(call.file_id, ids) {
        emit_generated_member(index, caller_id, call, ids, out);
        return;
    }
    let (mut found_direct, external_embed) = if ids.is_empty() {
        (owner_methods(index, owner, ids, &call.callee), None)
    } else {
        match index.find_type_methods(ids, &call.callee, 0) {
            MethodLookup::Found(found) => (found, None),
            MethodLookup::ExternalEmbed {
                import_path,
                type_name,
            } => (Vec::new(), Some((import_path, type_name))),
            MethodLookup::NotFound => (Vec::new(), None),
        }
    };
    // Rust `impl ExtTrait for dyn Trait + '_`: trait-object receivers (`&dyn Trait`) resolve
    // to `Trait`'s `TypeId`, while the extension impl's methods are owned by `dyn Trait`.
    if found_direct.is_empty()
        && !ids.is_empty()
        && index
            .files
            .get(call.file_id.idx())
            .is_some_and(|file| file.language_id == "rust")
    {
        for &tid in ids {
            if let Some(decl) = index.types.get(tid.idx())
                && decl.kind == TypeKind::Interface
            {
                let dyn_methods =
                    index.find_owner_methods(&format!("dyn {}", decl.name), &call.callee, 0);
                if !dyn_methods.is_empty() {
                    found_direct = dyn_methods;
                    break;
                }
            }
        }
    }
    let compatible = prefer_compatible_overloads(index, registry, ids, call, found_direct);
    let direct = prefer_trait_members(index, compatible);
    if !direct.is_empty() {
        emit_overload_set(index, registry, caller_id, call, ids, &direct, out);
        return;
    }

    let mut matched_any = false;
    if ids.is_empty() {
        // The interface is known only by name, so no implementer is evidenced.
        if let Some(impls) = index.interface_impls.get(owner) {
            for impl_type in impls {
                for target in index
                    .find_owner_methods(impl_type, &call.callee, 0)
                    .into_iter()
                    .filter(|cid| !is_static_callable(index, *cid))
                {
                    out.edges.push(ResolvedEdge {
                        from: caller_id,
                        to: target,
                        dispatch: DispatchKind::DynamicDispatch,
                        line: call.span.start_line,
                        possible: Some(PossibleReason::DispatchNoEvidence),
                    });
                    matched_any = true;
                }
            }
        }
    } else {
        matched_any = emit_implementer_dispatch(index, registry, caller_id, call, ids, out);
    }
    if matched_any {
        return;
    }
    if emit_operator_free_function(index, caller_id, call, ids, out) {
        return;
    }
    // `i.compare(1)` in `fn tag<I: Input + Compare<u8>>(i: I)`: `i` is typed by its first bound
    // `Input`, which (with its workspace supertraits) declares no `compare`, while the recorded
    // bound `Compare` does ([`crate::hir::Binding::bounds`]). When no implementer of it is
    // dispatched to above, the one bound declaring it binds the call as a receiver of that
    // bound would; several (which rustc rejects unqualified)
    // bind nothing. Either way `Input`'s external supertrait (`Input: Clone`) is not the owner.
    if !ids.is_empty() && !ids.iter().any(|id| declares(index, *id, call)) {
        match declaring_bounds(index, call).as_slice() {
            [bound] if !ids.contains(bound) => {
                if let Some(decl) = index.types.get(bound.idx()) {
                    emit_internal_method_call(
                        index,
                        registry,
                        caller_id,
                        call,
                        (&decl.name, &[*bound], &[]),
                        out,
                    );
                    return;
                }
            }
            [_, _, ..] => return,
            [] | [_] => {}
        }
    }

    // Generic deref / type-parameter supertype substitution (`Wrap<Inner>.foo()` where
    // `impl<T> Deref for Wrap<T> { type Target = T; }`): check substituted embedded bases
    // before falling through to external supertraits or `#elem`.
    if !owner_type_args.is_empty()
        && try_emit_substituted_base_method_call(
            index,
            registry,
            caller_id,
            call,
            ids,
            owner_type_args,
            0,
            out,
        )
    {
        return;
    }

    // Rust auto-deref through a generic wrapper (`bytecode_lambda: Gc<ByteCodeLambda>` calling
    // `bytecode_lambda.body_exp()`): when the wrapper itself declares no such method, check its
    // `#elem` type before falling through to external supertraits (`Gc -> ShareableMut -> Clone`).
    // Like `Deref` coercion, this can only dispatch to non-consuming (`&self` / `&mut self`)
    // methods on the dereferenced target.
    if index
        .files
        .get(call.file_id.idx())
        .is_some_and(|file| file.language_id == "rust")
        && let Some(qualifier) = call.qualifier.as_deref()
        && !qualifier.ends_with("#elem")
        && let ResolvedType::Internal(elem_inner) = resolve_path_or_expr_type(
            index,
            registry,
            call.file_id,
            Some(caller_id),
            call.span,
            &format!("{qualifier}#elem"),
            false,
        )
        && !elem_inner.ids.is_empty()
        && elem_inner.ids != ids
    {
        if let MethodLookup::Found(found) =
            index.find_type_methods(&elem_inner.ids, &call.callee, 0)
        {
            let non_consuming: Vec<CallableId> = found
                .into_iter()
                .filter(|cid| {
                    index
                        .callables
                        .get(cid.idx())
                        .is_none_or(|callable| !callable.consumes_self)
                })
                .collect();
            let elem_compatible =
                prefer_compatible_overloads(index, registry, &elem_inner.ids, call, non_consuming);
            let elem_direct = prefer_trait_members(index, elem_compatible);
            if !elem_direct.is_empty() {
                emit_overload_set(
                    index,
                    registry,
                    caller_id,
                    call,
                    &elem_inner.ids,
                    &elem_direct,
                    out,
                );
                return;
            }
        }
        if emit_implementer_dispatch(index, registry, caller_id, call, &elem_inner.ids, out) {
            return;
        }
    }

    // Unconstrained blanket trait in scope (`impl<T> Trait for T {}`): any receiver without an
    // inherent method of the same name dispatches to the unique in-scope blanket trait's method.
    if emit_unconstrained_blanket_method_call(index, registry, caller_id, call, out) {
        return;
    }

    // Method promoted from an embedded external type (`sync.Mutex` -> `mu.Lock()`).
    if let Some((import_path, type_name)) = external_embed {
        let is_stdlib = call_adapter(index, registry, call)
            .is_some_and(|adapter| adapter.is_stdlib_import(&import_path));
        let cleaned = clean_type_path(&type_name);
        let short = cleaned.rsplit('.').next().unwrap_or(&cleaned);
        push_external(
            index,
            call,
            caller_id,
            is_stdlib,
            &import_path,
            &format!("{short}.{}", call.callee),
            out,
        );
        return;
    }

    // Go builtin `error` interface promotion: a struct embedding `error` satisfies `.Error()`.
    if call.callee == "Error" && type_embeds_builtin_error(index, owner, ids) {
        return;
    }

    // Abstract interface method with no workspace implementation: a labelled boundary.
    if push_interface_boundary(index, caller_id, call, ids, out) {
        return;
    }

    // Function-valued struct field invocation (`f.Usage()`, `w.wrap(err)`, `el.cancel()` where
    // `cancel` has external type `context.CancelFunc`).
    if let Some((field_file, field_ty)) = owner_field(index, owner, ids, &call.callee, call.file_id)
        && (is_function_type_str(index, &field_ty)
            || matches!(
                index.lookup_type(field_file, &field_ty),
                TypeLookup::External { import_path: _ }
            ))
    {
        return;
    }

    if emit_constructor_or_inherited(index, registry, caller_id, call, (owner, ids), out) {
        return;
    }

    push_unresolved(index, call, "method not found on receiver type", out);
}

/// Tries to resolve `call` on a type-parameter embedded supertype of `ids` substituted with
/// `owner_type_args` (e.g., `Wrap<Inner>.foo()` where `Wrap<T>` has an anonymous base `T`
/// from `impl<T> Deref for Wrap<T> { type Target = T; }`). Returns `true` if resolved.
#[expect(
    clippy::too_many_arguments,
    reason = "method dispatch context plus type arguments and recursion depth"
)]
fn try_emit_substituted_base_method_call(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    ids: &[TypeId],
    owner_type_args: &[(FileId, String)],
    depth: u8,
    out: &mut ResolutionOutput,
) -> bool {
    if depth >= 4 || owner_type_args.is_empty() {
        return false;
    }
    let is_rust = index
        .files
        .get(call.file_id.idx())
        .is_some_and(|file| file.language_id == "rust");
    for base in substituted_embedded_bases(index, registry, ids, owner_type_args) {
        if let MethodLookup::Found(found) = index.find_type_methods(&base.ids, &call.callee, 0) {
            let filtered: Vec<CallableId> = if is_rust {
                // Rust `Deref` coercion yields `&T` / `&mut T` and can never dispatch to a
                // by-value `self` method.
                found
                    .into_iter()
                    .filter(|cid| {
                        index
                            .callables
                            .get(cid.idx())
                            .is_none_or(|callable| !callable.consumes_self)
                    })
                    .collect()
            } else {
                found
            };
            let compatible =
                prefer_compatible_overloads(index, registry, &base.ids, call, filtered);
            let direct = prefer_trait_members(index, compatible);
            if !direct.is_empty() {
                emit_overload_set(index, registry, caller_id, call, &base.ids, &direct, out);
                return true;
            }
        }
        if emit_implementer_dispatch(index, registry, caller_id, call, &base.ids, out) {
            return true;
        }
        if !base.type_args.is_empty()
            && try_emit_substituted_base_method_call(
                index,
                registry,
                caller_id,
                call,
                &base.ids,
                &base.type_args,
                depth.saturating_add(1),
                out,
            )
        {
            return true;
        }
    }
    false
}

/// A member call on a generated type (a proto message or gRPC stub seen from another
/// language): a [`DispatchKind::Generated`] edge to the rpc a stub method invokes, else a
/// labelled [`ExternalKind::Generated`] boundary; never unresolved.
fn emit_generated_member(
    index: &Workspace,
    caller_id: CallableId,
    call: &IndexedCall,
    ids: &[TypeId],
    out: &mut ResolutionOutput,
) {
    if !index.generated_rpcs.is_empty() {
        let lang = index
            .files
            .get(call.file_id.idx())
            .map_or_default(|file| file.language_id.to_owned());
        let mut matched = false;
        for id in ids {
            for &rpc in index
                .generated_rpcs
                .get(&(*id, lang.clone(), call.callee.clone()))
                .map_or(&[][..], Vec::as_slice)
            {
                out.edges.push(ResolvedEdge {
                    from: caller_id,
                    to: rpc,
                    dispatch: DispatchKind::Generated,
                    line: call.span.start_line,
                    possible: None,
                });
                matched = true;
            }
        }
        if matched {
            return;
        }
    }
    let Some(decl) = ids.first().and_then(|id| index.types.get(id.idx())) else {
        return;
    };
    let target = format!("{}.{}", decl.qualified_name, call.callee);
    out.externals.push(ExternalHit {
        from: caller_id,
        id: format!("ext::generated::{target}"),
        kind: ExternalKind::Generated,
        origin: decl.qualified_name.clone(),
        target,
        line: call.span.start_line,
        possible: None,
    });
}

/// Links each proto rpc to the workspace methods implementing it: methods of a type whose
/// base is a generated service base (Java `FooGrpc.FooImplBase`, Go
/// `UnimplementedFooServer`) named like one of that base's generated rpc methods.
fn link_generated_services(index: &Workspace, out: &mut ResolutionOutput) {
    if index.generated_rpcs.is_empty() {
        return;
    }
    for decl in &index.types {
        let Some(file) = index.files.get(decl.file_id.idx()) else {
            continue;
        };
        let services: Vec<TypeId> = decl
            .fields
            .iter()
            .filter(|field| field.name.is_none())
            .flat_map(|base| index.lookup_generated(decl.file_id, &base.type_name))
            .collect();
        if services.is_empty() {
            continue;
        }
        for &method in index
            .callables_by_file
            .get(decl.file_id.idx())
            .map_or(&[][..], Vec::as_slice)
        {
            let Some(callable) = index.callables.get(method.idx()) else {
                continue;
            };
            if callable.owner_type.as_deref() != Some(decl.name.as_str()) {
                continue;
            }
            for service in &services {
                let key = (*service, file.language_id.to_owned(), callable.name.clone());
                for &rpc in index
                    .generated_rpcs
                    .get(&key)
                    .map_or(&[][..], Vec::as_slice)
                {
                    out.edges.push(ResolvedEdge {
                        from: rpc,
                        to: method,
                        dispatch: DispatchKind::Generated,
                        line: callable.span.start_line,
                        possible: None,
                    });
                }
            }
        }
    }
}

/// When a call's argument count rules out every method found on the receiver type itself,
/// returns the compatible overloads declared on its bases instead (if any). Where overloads
/// accumulate across the hierarchy ([`Adapter::overloads_accumulate_across_bases`]), the
/// bases' other arity-compatible overloads join the ones found.
fn prefer_compatible_overloads(
    index: &Workspace,
    registry: &Registry,
    ids: &[TypeId],
    call: &IndexedCall,
    found: Vec<CallableId>,
) -> Vec<CallableId> {
    let Some(arg_count) = call.arg_count else {
        return found;
    };
    if found.is_empty() {
        return found;
    }
    if found.iter().any(|cid| {
        index
            .callables
            .get(cid.idx())
            .is_some_and(|callable| callable.accepts_arg_count(arg_count))
    }) {
        if call_adapter(index, registry, call)
            .is_some_and(Adapter::overloads_accumulate_across_bases)
        {
            return with_inherited_overloads(index, ids, &call.callee, arg_count, found);
        }
        return found;
    }
    let inherited = base_overloads(index, ids, &call.callee, arg_count);
    if inherited.is_empty() {
        found
    } else {
        inherited
    }
}

/// [`emit_bound_on`] for the overloads `targets` found on `ids`, then
/// [`mark_inherited_overloads`] over the edges it emitted.
fn emit_overload_set(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    ids: &[TypeId],
    targets: &[CallableId],
    out: &mut ResolutionOutput,
) {
    let start = out.edges.len();
    emit_bound_on(index, registry, caller_id, call, ids, targets, out);
    mark_inherited_overloads(index, registry, call, targets, out, start);
}

/// Demotes the edges from `start` to [`PossibleReason::AmbiguousOverload`] when `targets`
/// holds overloads of different owners whose parameter types differ: where overloads
/// accumulate across bases, the argument types pick one of them, and nothing here types the
/// arguments. (One owner's overloads are [`mark_ambiguous_overloads`]'s; erased `_`
/// parameters tell nothing apart.) Commons Lang `rule.appendTo(buffer, value)` on a
/// `NumberRule` picks between its own `appendTo(Appendable, int)` and the inherited
/// `Rule.appendTo(Appendable, Calendar)` by the type of `value`.
fn mark_inherited_overloads(
    index: &Workspace,
    registry: &Registry,
    call: &IndexedCall,
    targets: &[CallableId],
    out: &mut ResolutionOutput,
    start: usize,
) {
    if !call_adapter(index, registry, call).is_some_and(Adapter::overloads_accumulate_across_bases)
    {
        return;
    }
    let mut seen: Option<(&Option<String>, &[String])> = None;
    let mut differs = false;
    for callable in targets
        .iter()
        .filter_map(|id| index.callables.get(id.idx()))
    {
        let params = callable.param_types.as_slice();
        if params.iter().any(|ty| ty == "_") {
            return;
        }
        match seen {
            None => seen = Some((&callable.owner_type, params)),
            Some((owner, first)) => {
                if first != params && *owner != callable.owner_type {
                    differs = true;
                }
            }
        }
    }
    if differs {
        for edge in out.edges.get_mut(start..).into_iter().flatten() {
            edge.possible = Some(PossibleReason::AmbiguousOverload);
        }
    }
}

/// Whether any type in `ids` has a workspace base type (non-alias types consult precomputed
/// [`Workspace::type_bases`] in O(1); alias types check anonymous fields).
fn has_any_workspace_base(index: &Workspace, ids: &[TypeId]) -> bool {
    ids.iter().any(|id| {
        index.types.get(id.idx()).is_some_and(|decl| {
            if decl.alias_target.is_none() {
                index
                    .type_bases_of(*id)
                    .iter()
                    .any(|entry| matches!(entry, TypeBaseEntry::Workspace(_)))
            } else {
                decl.fields.iter().any(|field| field.name.is_none())
            }
        })
    })
}

/// Appends unseen direct workspace base types of `id` into `next`, using precomputed
/// [`Workspace::type_bases`] when `decl.alias_target` is absent.
fn push_unseen_bases(
    index: &Workspace,
    id: TypeId,
    seen: &mut FxHashSet<TypeId>,
    next: &mut Vec<TypeId>,
) {
    let Some(decl) = index.types.get(id.idx()) else {
        return;
    };
    if decl.alias_target.is_none() {
        for entry in index.type_bases_of(id) {
            if let TypeBaseEntry::Workspace(bases) = entry {
                for &base in bases {
                    if seen.insert(base) {
                        next.push(base);
                    }
                }
            }
        }
    } else {
        for field in decl.fields.iter().filter(|field| field.name.is_none()) {
            if let TypeLookup::Found(bases) = index.lookup_type(decl.file_id, &field.type_name) {
                next.extend(bases.into_iter().filter(|base| seen.insert(*base)));
            }
        }
    }
}

/// Returns the cached transitive workspace base types of `root` (up to 16 hops) into `cache`.
fn cached_transitive_bases<'cache>(
    cache: &'cache mut OverloadBfsCache,
    index: &Workspace,
    root: TypeId,
) -> &'cache [TypeId] {
    if !cache.transitive_bases.contains_key(&root) {
        let mut bases = Vec::new();
        if has_any_workspace_base(index, &[root]) {
            cache.seen.clear();
            cache.level.clear();
            let _: bool = cache.seen.insert(root);
            cache.level.push(root);
            for _ in 0..16_u8 {
                cache.next.clear();
                for &id in &cache.level {
                    push_unseen_bases(index, id, &mut cache.seen, &mut cache.next);
                }
                if cache.next.is_empty() {
                    break;
                }
                bases.extend_from_slice(&cache.next);
                mem::swap(&mut cache.level, &mut cache.next);
            }
        }
        drop(cache.transitive_bases.insert(root, bases));
    }
    let slice = cache
        .transitive_bases
        .get(&root)
        .map_or(&[][..], Vec::as_slice);
    if dep::is_recording() {
        dep::record_u32(TableTag::TypeBases, root.0);
        for &base in slice {
            dep::record_u32(TableTag::TypeBases, base.0);
        }
    }
    slice
}

/// `found` plus every overload of `method_name` accepting `arg_count` arguments that a
/// workspace base of `ids` declares and no more-derived candidate overrides. Java
/// `JsonParserBase.isEnabled(JsonParser.Feature)` leaves `ParserMinimalBase`'s
/// `isEnabled(StreamReadFeature)` callable on a `JsonParserBase` receiver (JLS 15.12.2.1).
/// A base overload is overridden when its parameter types equal a candidate's, or when
/// either has an erased (`_`) parameter, so an override never joins its own base method.
fn with_inherited_overloads(
    index: &Workspace,
    ids: &[TypeId],
    method_name: &str,
    arg_count: u32,
    found: Vec<CallableId>,
) -> Vec<CallableId> {
    let Some(name_sym) = index.interner.get(method_name) else {
        return found;
    };
    if let Some(all_named) = index.callables_named(method_name)
        && all_named.len() <= found.len()
        && all_named.iter().all(|cid| found.contains(cid))
    {
        return found;
    }
    let epoch = index.lookup_memo_epoch;
    OVERLOAD_BFS_CACHE.with_borrow_mut(|cache| {
        if epoch == 0 {
            if !has_any_workspace_base(index, ids) {
                return found;
            }
        } else {
            cache.sync_epoch(epoch);
            if let [single] = ids {
                let bases = cached_transitive_bases(cache, index, *single);
                if bases.is_empty()
                    || !bases.iter().any(|base| {
                        dep::record_u32_str(TableTag::TypeMethods, base.0, method_name);
                        index.type_methods.contains_key(&(*base, name_sym))
                    })
                {
                    return found;
                }
            }
        }
        if ids.len() > 1 && !has_any_workspace_base(index, ids) {
            return found;
        }
        let mut out = found;
        cache.seen.clear();
        cache.level.clear();
        for &id in ids {
            let _: bool = cache.seen.insert(id);
            cache.level.push(id);
        }
        for _ in 0..16_u8 {
            cache.next.clear();
            for &id in &cache.level {
                push_unseen_bases(index, id, &mut cache.seen, &mut cache.next);
            }
            if cache.next.is_empty() {
                break;
            }
            cache.joined.clear();
            for base in cache.next.iter().filter_map(|id| index.types.get(id.idx())) {
                let Some(methods) = index.type_methods.get(&(base.id, name_sym)) else {
                    continue;
                };
                for cid in methods {
                    let Some(callable) = index.callables.get(cid.idx()) else {
                        continue;
                    };
                    // Only members are inherited: never a constructor or a private
                    // (`Visibility::File`) method, nor an interface's static method (JLS 8.2,
                    // 8.4.8, 9.4.1).
                    if callable.kind == CallableKind::Constructor
                        || callable.visibility == Visibility::File
                        || (base.kind == TypeKind::Interface && callable.is_static)
                        || !callable.accepts_arg_count(arg_count)
                        || out.contains(cid)
                    {
                        continue;
                    }
                    let generics: BTreeSet<&str> = callable
                        .type_params
                        .iter()
                        .chain(&base.type_params)
                        .map(|param| generic_name(param))
                        .collect();
                    // A more-derived method of the same parameters (a base type parameter
                    // matching any type) overrides it; an erased `_` parameter could be either.
                    let overridden = out.iter().any(|kept| {
                        index.callables.get(kept.idx()).is_none_or(|derived| {
                            let derived_has_prim =
                                derived.param_types.iter().any(|ty| is_java_primitive(ty));
                            (!derived_has_prim
                                && (derived.param_types.iter().any(|ty| ty == "_")
                                    || callable.param_types.iter().any(|ty| ty == "_")))
                                || (derived.param_types.len() == callable.param_types.len()
                                    && derived.param_types.iter().zip(&callable.param_types).all(
                                        |(got, want)| {
                                            !(is_java_primitive(got)
                                                && (want == "_"
                                                    || generics.contains(generic_name(want))))
                                                && param_type_overrides(got, want, &generics)
                                        },
                                    ))
                        })
                    });
                    if !overridden {
                        cache.joined.push(*cid);
                    }
                }
            }
            out.extend_from_slice(&cache.joined);
            mem::swap(&mut cache.level, &mut cache.next);
        }
        out
    })
}

/// Overloads of `method_name` accepting `arg_count` arguments on the nearest workspace base
/// types of `ids` (a subclass overload hides nothing the base declares with another arity).
pub(crate) fn base_overloads(
    index: &Workspace,
    ids: &[TypeId],
    method_name: &str,
    arg_count: u32,
) -> Vec<CallableId> {
    let Some(name_sym) = index.interner.get(method_name) else {
        return Vec::new();
    };
    let epoch = index.lookup_memo_epoch;
    OVERLOAD_BFS_CACHE.with_borrow_mut(|cache| {
        if epoch == 0 {
            if !has_any_workspace_base(index, ids) {
                return Vec::new();
            }
        } else {
            cache.sync_epoch(epoch);
            if let [single] = ids {
                let bases = cached_transitive_bases(cache, index, *single);
                if bases.is_empty()
                    || !bases.iter().any(|base| {
                        dep::record_u32_str(TableTag::TypeMethods, base.0, method_name);
                        index.type_methods.contains_key(&(*base, name_sym))
                    })
                {
                    return Vec::new();
                }
            }
        }
        if ids.len() > 1 && !has_any_workspace_base(index, ids) {
            return Vec::new();
        }
        cache.seen.clear();
        cache.level.clear();
        for &id in ids {
            let _: bool = cache.seen.insert(id);
            cache.level.push(id);
        }
        for _ in 0..4_u8 {
            cache.next.clear();
            for &id in &cache.level {
                push_unseen_bases(index, id, &mut cache.seen, &mut cache.next);
            }
            let found: Vec<CallableId> = cache
                .next
                .iter()
                .filter_map(|id| index.type_methods.get(&(*id, name_sym)))
                .flatten()
                .copied()
                .filter(|cid| {
                    index
                        .callables
                        .get(cid.idx())
                        .is_some_and(|callable| callable.accepts_arg_count(arg_count))
                })
                .collect();
            if !found.is_empty() || cache.next.is_empty() {
                return found;
            }
            mem::swap(&mut cache.level, &mut cache.next);
        }
        Vec::new()
    })
}

/// Whether `cid` is a static method (never a dynamic-dispatch target).
fn is_static_callable(index: &Workspace, cid: CallableId) -> bool {
    index
        .callables
        .get(cid.idx())
        .is_some_and(|callable| callable.is_static)
}

/// Binds a bare call that its implicit `this` (of type `ids`) neither declares nor inherits
/// from a workspace type to the innermost enclosing class that does
/// ([`IndexedCall::outer_receivers`]). The edges are possible: a member of the same name on
/// a supertype the workspace cannot list (an external base, or the language's implicit root
/// such as `java.lang.Object`) would shadow the enclosing one, so an external base's
/// boundary is kept too.
fn emit_outer_member(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    ids: &[TypeId],
    out: &mut ResolutionOutput,
) -> bool {
    for receiver in call.outer_receivers() {
        let outer_ids = owner_type_ids(index, call.file_id, receiver);
        let targets = prefer_compatible_overloads(
            index,
            registry,
            &outer_ids,
            call,
            owner_methods(index, receiver, &outer_ids, &call.callee),
        );
        if targets.is_empty() {
            continue;
        }
        // The class holds the name, so the search stops here; an overload taking the
        // arguments that it does not list is inherited from a base the workspace cannot see.
        let accepts = |id: &CallableId| {
            index.callables.get(id.idx()).is_some_and(|callable| {
                call.arg_count
                    .is_none_or(|count| callable.accepts_arg_count(count))
            })
        };
        if !targets.iter().any(accepts) {
            return false;
        }
        let (before, narrowed) = (out.edges.len(), out.narrowed.len());
        emit_bound_on(index, registry, caller_id, call, &outer_ids, &targets, out);
        let shadowed = out.narrowed.get_mut(narrowed..).into_iter().flatten();
        for edge in out
            .edges
            .get_mut(before..)
            .into_iter()
            .flatten()
            .chain(shadowed.map(|found| &mut found.edge))
        {
            edge.possible = Some(PossibleReason::ExternalShadowing);
        }
        if let Some(base) = unresolved_base(index, ids, 0) {
            let is_stdlib = call_adapter(index, registry, call)
                .is_some_and(|adapter| adapter.is_stdlib_qualifier(&base));
            push_external(index, call, caller_id, is_stdlib, &base, &call.callee, out);
        }
        return true;
    }
    false
}

/// Dispatches a call to a method the receiver's workspace type (`ids`) inherits from a base
/// the workspace cannot see to the overrides workspace subtypes declare
/// (`getOutput().close()` on an abstract `FeedbackOutputStream extends OutputStream` runs
/// `MemoryWriteOutputStream.close`). Only the topmost overrides are linked: a deeper one
/// is reached through its base's override edge. The external method's signature is not
/// known, so a subtype's method of the callee's name and arity overrides it for certain only
/// where the language has no overloading or neither takes an argument (the one signature
/// with that name); otherwise it may be an overload ([`PossibleReason::AmbiguousOverload`]).
fn emit_external_member_overrides(
    index: &Workspace,
    caller_id: CallableId,
    call: &IndexedCall,
    ids: &[TypeId],
    out: &mut ResolutionOutput,
) {
    if !ids.iter().any(|id| !index.subtypes_of(*id).is_empty()) {
        return;
    }
    let overloading = index
        .files
        .get(call.file_id.idx())
        .is_none_or(|file| file.overloading);
    let mut seen: FxHashSet<TypeId> = ids.iter().copied().collect();
    let mut queue: Vec<TypeId> = ids.to_vec();
    let mut found: Vec<CallableId> = Vec::new();
    while let Some(id) = queue.pop() {
        for sub in index.subtypes_of(id) {
            if !seen.insert(*sub) {
                continue;
            }
            queue.push(*sub);
            found.extend(
                index
                    .methods_of(*sub, &call.callee)
                    .into_iter()
                    .flatten()
                    .copied()
                    .filter(|cid| {
                        index.callables.get(cid.idx()).is_some_and(|callable| {
                            callable.has_body
                                && !callable.is_static
                                && callable.kind != CallableKind::Constructor
                                && call
                                    .arg_count
                                    .is_none_or(|count| callable.accepts_arg_count(count))
                        })
                    }),
            );
        }
    }
    if found.len() > 1 {
        found.sort_unstable();
        found.dedup();
    }
    for target in topmost_overrides(index, found) {
        let nullary = call.arg_count == Some(0)
            && index
                .callables
                .get(target.idx())
                .is_some_and(|callable| callable.param_types.is_empty());
        out.edges.push(ResolvedEdge {
            from: caller_id,
            to: target,
            dispatch: DispatchKind::DynamicDispatch,
            line: call.span.start_line,
            possible: (overloading && !nullary).then_some(PossibleReason::AmbiguousOverload),
        });
    }
}

/// Fallbacks for a method missing on an internal receiver type: a constructor spelled as a
/// method (`new Outer.Inner()` lowered as `Inner.Inner()`), or a method inherited from a base
/// the workspace cannot see (an external boundary). Returns `true` if handled.
fn emit_constructor_or_inherited(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    (owner, ids): (&str, &[TypeId]),
    out: &mut ResolutionOutput,
) -> bool {
    // `new Outer.Inner()` lowered as `Inner.Inner()`: a constructor call, never inherited.
    if is_own_constructor_name(index, ids, &call.callee) {
        emit_constructor_call(index, caller_id, ids, call.span.start_line, out);
        return true;
    }

    // An inherited method of an enclosing instance's class, unless the type inherits a default.
    if !call.outer_receivers().is_empty()
        && index.inherited_defaults(ids, &call.callee).is_empty()
        && emit_outer_member(index, registry, caller_id, call, ids, out)
    {
        return true;
    }

    // A default method of an interface the type implements, possible unless evidenced.
    // Check workspace trait defaults before external unresolved bases so Rust `#[derive(...)]`
    // or external supertraits (`ProvidesStaticType`, `Display`) never shadow workspace trait
    // default methods implemented by the type.
    let defaults = index.inherited_defaults(ids, &call.callee);
    if !defaults.is_empty() {
        for (target, possible) in defaults {
            out.edges.push(ResolvedEdge {
                from: caller_id,
                to: target,
                dispatch: DispatchKind::Direct,
                line: call.span.start_line,
                possible,
            });
        }
        return true;
    }

    if !ids.is_empty() && emit_in_scope_trait_fallback(index, registry, caller_id, call, out) {
        return true;
    }

    // Inherited from a base the workspace cannot see (Java `Throwable`, an unindexed superclass).
    if let Some(base) = unresolved_base(index, ids, 0) {
        let adapter = call_adapter(index, registry, call);
        let owner_norm = normalize_type_name(owner);
        let owner_short = owner_norm.rsplit('~').next().unwrap_or(owner_norm);
        let base_norm = normalize_type_name(&base);
        let base_short = base_norm.rsplit('~').next().unwrap_or(base_norm);
        if adapter.is_some_and(|lang| {
            !lang.stdlib_supertypes(owner_short).is_empty()
                || !lang.stdlib_supertypes(base_short).is_empty()
        }) && (emit_extension_methods(
            index,
            registry,
            caller_id,
            call,
            call.qualifier.as_deref().unwrap_or(""),
            Some(owner_short),
            out,
        ) || emit_extension_methods(
            index,
            registry,
            caller_id,
            call,
            call.qualifier.as_deref().unwrap_or(""),
            Some(base_short),
            out,
        )) {
            return true;
        }
        let is_stdlib = adapter.is_some_and(|lang| lang.is_stdlib_qualifier(&base));
        push_external(index, call, caller_id, is_stdlib, &base, &call.callee, out);
        // `super.getMessage()` names the inherited method itself and runs no override.
        if !call.non_virtual && adapter.is_some_and(Adapter::self_calls_dispatch_to_overrides) {
            emit_external_member_overrides(index, caller_id, call, ids, out);
        }
        return true;
    }

    // Trait-default / derive / blanket-impl methods the HIR cannot list.
    if !ids.is_empty()
        && call_adapter(index, registry, call).is_some_and(Adapter::types_have_provided_methods)
    {
        push_external(
            index,
            call,
            caller_id,
            false,
            "provided",
            &format!("{}.{}", normalize_type_name(owner), call.callee),
            out,
        );
        return true;
    }
    false
}

/// Resolves a cross-file/cross-crate Rust trait method call (`use other_crate::MyTrait; x.foo()`,
/// `<&dyn Trait>::assoc(v)`, `T::static_type_id()`) via the unique in-scope workspace trait
/// declaring a compatible non-std/derive method.
fn emit_in_scope_trait_fallback(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    out: &mut ResolutionOutput,
) -> bool {
    if is_builtin_method_call(index, registry, call)
        || matches!(
            call.callee.as_str(),
            "clone"
                | "fmt"
                | "hash"
                | "eq"
                | "ne"
                | "cmp"
                | "partial_cmp"
                | "default"
                | "from"
                | "into"
                | "try_from"
                | "try_into"
                | "deref"
                | "deref_mut"
                | "drop"
                | "as_ref"
                | "as_mut"
                | "borrow"
                | "borrow_mut"
                | "to_string"
                | "to_owned"
                | "next"
                | "size_hint"
                | "index"
                | "index_mut"
                | "serialize"
                | "deserialize"
                | "read"
                | "write"
                | "flush"
                | "poll"
        )
    {
        return false;
    }
    emit_in_scope_blanket_trait_method(index, registry, caller_id, call, |_| true, out)
}

/// Links a call on a builtin or external receiver (`name.trimmed()` on a `String`) to workspace
/// extension methods of that type (Swift `extension String`, Kotlin `fun String.x()`, Rust
/// `impl Ext for String`): same-language methods named `callee` whose owner is the receiver's
/// type name and is not itself a workspace type. Returns `true` if any edge was emitted.
#[expect(
    clippy::too_many_lines,
    reason = "collects candidate owner names, stdlib supertypes, and filters workspace extensions"
)]
fn emit_extension_methods(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    qualifier: &str,
    origin: Option<&str>,
    out: &mut ResolutionOutput,
) -> bool {
    let Some(callee_sym) = index.interner.get(&call.callee) else {
        return false;
    };
    if index.callables_named(&call.callee).is_none() {
        return false;
    }
    let lang = index
        .files
        .get(call.file_id.idx())
        .map(|file| file.language_id);
    if lang == Some("java") && !index.extends_external_type(&call.callee) {
        return false;
    }
    let declared = declared_type_text(
        index,
        registry,
        (call.file_id, Some(caller_id), call.span),
        qualifier,
        0,
    );
    let mut names: BTreeSet<String> = BTreeSet::new();
    let mut push_name = |raw: &str| {
        let base = trim_fast(raw);
        let trimmed = base.strip_suffix("#ext").unwrap_or(base);
        if trimmed.starts_with('[') && trimmed.ends_with(']') {
            let collection = if trimmed.contains(':') {
                "Dictionary"
            } else {
                "Array"
            };
            let _: bool = names.insert(collection.to_owned());
        }
        let norm = normalize_type_name(trimmed);
        let short = norm.rsplit('~').next().unwrap_or(norm);
        if !short.is_empty() {
            let _: bool = names.insert(short.to_owned());
        }
    };
    if let Some((_, raw)) = declared {
        push_name(&raw);
        let raw_trimmed = trim_fast(&raw);
        let trimmed_raw = raw_trimmed.strip_suffix("#ext").unwrap_or(raw_trimmed);
        let outer_norm = normalize_type_name(trimmed_raw);
        if matches!(outer_norm, "Arc" | "Rc" | "Box" | "Pin")
            && let Some(open) = trimmed_raw.find('<')
            && let Some(inner) = trimmed_raw
                .get(open.saturating_add(1)..trimmed_raw.len().saturating_sub(1))
                .filter(|_| trimmed_raw.ends_with('>'))
        {
            push_name(inner);
        }
    } else if call.qualifier_is_path
        || (!qualifier.is_empty() && !qualifier.contains(['.', '(', '[', '<', ' ']))
    {
        push_name(qualifier);
    } else {
        // Non-path qualifier with no declared type text.
    }
    if lang == Some("rust")
        && !qualifier.is_empty()
        && !qualifier.ends_with("#wrapper")
        && let Some((_, raw_wrap)) = declared_type_text(
            index,
            registry,
            (call.file_id, Some(caller_id), call.span),
            &format!("{qualifier}#wrapper"),
            0,
        )
    {
        push_name(&raw_wrap);
    }
    if let Some(name) = origin {
        push_name(name);
    }
    if names.is_empty() {
        return false;
    }
    let mut supertype_names: BTreeSet<String> = BTreeSet::new();
    if let Some(adapter) = call_adapter(index, registry, call) {
        for name in &names {
            for &proto in adapter.stdlib_supertypes(name) {
                if !names.contains(proto) {
                    let _: bool = supertype_names.insert(proto.to_owned());
                }
            }
        }
    }
    let path_marks = marks_path_qualifiers(index, call.file_id);
    // Only the callables named like the callee whose owner's short name is one of `names` or
    // `supertype_names`, in declaration order. Constructors are never inherited through
    // `stdlib_supertypes` (e.g. `Int(x)` must not resolve to an extension `init` on
    // `BinaryInteger`).
    let by_short = |owner: &str| {
        index
            .interner
            .get(owner)
            .and_then(|owner_sym| {
                index
                    .callables_by_name_owner_short
                    .get(&(callee_sym, owner_sym))
            })
            .map(Vec::as_slice)
    };
    let mut candidates: Vec<(CallableId, bool)> = names
        .iter()
        .filter_map(|name| by_short(name))
        .flatten()
        .map(|&id| (id, false))
        .chain(
            supertype_names
                .iter()
                .filter_map(|name| by_short(name))
                .flatten()
                .map(|&id| (id, true)),
        )
        .collect();
    candidates.sort_unstable_by_key(|&(id, _)| id);
    let targets: Vec<CallableId> = candidates
        .into_iter()
        .filter_map(|(id, via_supertype)| {
            // Cheapest checks first: the owner lookup allocates and searches.
            let ok = index.callables.get(id.idx()).is_some_and(|callable| {
                let blocked_supertype = via_supertype
                    && (callable.kind == CallableKind::Constructor
                        || (lang == Some("rust")
                            && matches!(
                                call.callee.as_str(),
                                "map"
                                    | "filter"
                                    | "iter"
                                    | "into_iter"
                                    | "len"
                                    | "is_empty"
                                    | "clone"
                                    | "as_str"
                                    | "as_ref"
                            )));
                !blocked_supertype
                    && index
                        .files
                        .get(callable.file_id.idx())
                        .map(|file| file.language_id)
                        == lang
                    && extension_signature_fits(callable, call)
                    && !(path_marks && delegates_to_inherent_method(index, id, callable))
                    && callable.owner_type.as_deref().is_some_and(|owner| {
                        match index.lookup_type(callable.file_id, owner) {
                            TypeLookup::Found(ids) => {
                                // A workspace type alias to a stdlib/external type (e.g.
                                // `pub type Result<T> = std::result::Result<T, Error>;`) in the
                                // same crate/dir does not shadow extension traits implemented on
                                // the underlying stdlib type (`impl<T, E> Ext for Result<T, E>`).
                                !ids.is_empty()
                                    && ids.iter().all(|alias_id| {
                                        index.types.get(alias_id.idx()).is_some_and(|decl| {
                                            decl.kind == TypeKind::Alias
                                                && decl.alias_target.as_deref().is_some_and(
                                                    |target| {
                                                        matches!(
                                                            super::types::classify_type_expr(
                                                                index,
                                                                registry,
                                                                decl.file_id,
                                                                target,
                                                            ),
                                                            ResolvedType::External {
                                                                is_stdlib: true,
                                                                origin: _,
                                                            }
                                                        )
                                                    },
                                                )
                                        })
                                    })
                            }
                            TypeLookup::External { import_path: _ } | TypeLookup::NotFound => true,
                        }
                    })
            });
            ok.then_some(id)
        })
        .collect();
    for target in &targets {
        out.edges.push(ResolvedEdge {
            from: caller_id,
            to: *target,
            dispatch: DispatchKind::Direct,
            line: call.span.start_line,
            possible: None,
        });
    }
    if !targets.is_empty() {
        return true;
    }
    if lang == Some("rust") && !call.qualifier_is_path {
        let mut candidate_traits: Vec<TypeId> = Vec::new();
        for name in names.iter().chain(&supertype_names) {
            for &trait_id in index.stdlib_blankets_of(name) {
                if !candidate_traits.contains(&trait_id) {
                    candidate_traits.push(trait_id);
                }
            }
        }
        if !candidate_traits.is_empty() {
            return emit_in_scope_blanket_trait_method(
                index,
                registry,
                caller_id,
                call,
                |id| candidate_traits.contains(&id),
                out,
            );
        }
    }
    false
}

/// Whether a Rust trait member for a primitive (`impl Float for f64 { fn to_bits(self) ..
/// { f64::to_bits(self) } }`, `src/lexical/num.rs`) calls the primitive's
/// own same-named function, which is then an inherent method: it shadows the trait's for a
/// method call, so `f.to_bits()` of a `f64` (`src/number.rs:65`) calls the primitive's.
fn delegates_to_inherent_method(
    index: &Workspace,
    id: CallableId,
    callable: &IndexedCallable,
) -> bool {
    let Some(owner) = callable.owner_type.as_deref() else {
        return false;
    };
    if !owner.starts_with(|first: char| first.is_ascii_lowercase()) {
        return false;
    }
    let span = callable.span;
    index
        .calls_in_byte_range(callable.file_id, span.start_byte, span.end_byte)
        .iter()
        .filter_map(|&(_, idx)| index.calls.get(idx))
        .any(|inner| {
            inner.enclosing_callable == Some(id)
                && inner.callee == callable.name
                && inner.qualifier.as_deref() == Some(owner)
        })
}

/// Whether a workspace extension member can be the target of `call` rather than an external
/// type's own overload of the same name. The external type's members are unknown, so the
/// argument count and labels must fit when the call reports them, and an extension
/// initializer (every type has its own) is linked only when they are reported.
fn extension_signature_fits(callable: &IndexedCallable, call: &IndexedCall) -> bool {
    if call.arg_count.is_none() && call.arg_labels().is_none() {
        return callable.kind != CallableKind::Constructor;
    }
    call.arg_count
        .is_none_or(|count| callable.accepts_arg_count(count))
        && call
            .arg_labels()
            .is_none_or(|labels| callable.accepts_arg_labels(labels))
}

/// Returns `true` if `callee` is the simple name of one of the types `ids` (a constructor).
fn is_own_constructor_name(index: &Workspace, ids: &[TypeId], callee: &str) -> bool {
    ids.iter().any(|id| {
        index
            .types
            .get(id.idx())
            .is_some_and(|decl| decl.name.rsplit(['/', '.', '$', ':']).next() == Some(callee))
    })
}

/// The adapter of the file containing `call`.
fn call_adapter<'reg>(
    index: &Workspace,
    registry: &'reg Registry,
    call: &IndexedCall,
) -> Option<&'reg dyn Adapter> {
    registry.by_id(index.files.get(call.file_id.idx())?.language_id)
}

/// Returns the (cleaned) name of the first base type of `ids`, walking internal bases, that
/// resolves to no declaration at all: the method may be inherited from it.
fn unresolved_base(index: &Workspace, ids: &[TypeId], depth: u8) -> Option<String> {
    if depth > 4 {
        return None;
    }
    for id in ids {
        let Some(decl) = index.types.get(id.idx()) else {
            continue;
        };
        for field in decl.fields.iter().filter(|field| field.name.is_none()) {
            // An unsubstituted generic type-parameter base (`impl<T> Deref for Wrap<T> { type Target = T; }`)
            // is not a foreign external package.
            if decl
                .type_params
                .iter()
                .any(|param| param.split([':', '=', ' ']).next() == Some(field.type_name.as_str()))
            {
                continue;
            }
            match index.lookup_type(decl.file_id, &field.type_name) {
                TypeLookup::NotFound => {
                    return Some(clean_type_path(&field.type_name).into_owned());
                }
                TypeLookup::Found(found_ids) => {
                    let bases: Vec<TypeId> =
                        found_ids.into_iter().filter(|base| base != id).collect();
                    if let Some(found) = unresolved_base(index, &bases, depth.saturating_add(1)) {
                        return Some(found);
                    }
                }
                TypeLookup::External { import_path: _ } => {}
            }
        }
    }
    None
}

/// Whether any base of `ids`, walking internal bases, is not a workspace declaration.
fn has_foreign_base(index: &Workspace, ids: &[TypeId], depth: u8) -> bool {
    if depth > 4 {
        return true;
    }
    ids.iter()
        .filter_map(|id| index.types.get(id.idx()).map(|decl| (id, decl)))
        .any(|(id, decl)| {
            decl.fields
                .iter()
                .filter(|field| field.name.is_none())
                .any(
                    |field| match index.lookup_type(decl.file_id, &field.type_name) {
                        TypeLookup::Found(found_ids) => {
                            let bases: Vec<TypeId> =
                                found_ids.into_iter().filter(|base| base != id).collect();
                            has_foreign_base(index, &bases, depth.saturating_add(1))
                        }
                        TypeLookup::External { import_path: _ } | TypeLookup::NotFound => true,
                    },
                )
        })
}

/// Emits an `ext::iface::<file>::<Iface>.<method>` boundary when the receiver is a workspace
/// interface that declares `call.callee` (or lists no methods at all) but has no
/// implementation that provides it.
fn push_interface_boundary(
    index: &Workspace,
    caller_id: CallableId,
    call: &IndexedCall,
    ids: &[TypeId],
    out: &mut ResolutionOutput,
) -> bool {
    for iface_id in index.expand_aliases(ids) {
        let Some(decl) = index.types.get(iface_id.idx()) else {
            continue;
        };
        if decl.kind != TypeKind::Interface {
            continue;
        }
        // `new Iface() { ... }`: an anonymous implementation's construction, no method call.
        if is_own_constructor_name(index, &[iface_id], &call.callee) {
            return true;
        }
        let required = index.interface_method_set_ref(iface_id);
        if !required.is_empty() && !required.iter().any(|(_, sig)| sig.name == call.callee) {
            continue;
        }
        let file = index
            .files
            .get(decl.file_id.idx())
            .map_or("", |file| file.rel_path.as_str());
        let origin = format!("iface::{file}::{}", decl.name);
        let target = format!("{}.{}", decl.name, call.callee);
        out.externals.push(ExternalHit {
            from: caller_id,
            id: format!("ext::{origin}.{}", call.callee),
            kind: ExternalKind::Interface,
            origin,
            target,
            line: call.span.start_line,
            possible: None,
        });
        return true;
    }
    false
}

/// Returns `true` if the owner type embeds Go's predeclared `error` interface.
fn type_embeds_builtin_error(index: &Workspace, owner: &str, ids: &[TypeId]) -> bool {
    let type_ids: &[TypeId] = if ids.is_empty() {
        index.types_named(owner).unwrap_or(&[])
    } else {
        ids
    };
    for type_id in type_ids {
        if let Some(decl) = index.types.get(type_id.idx())
            && decl
                .fields
                .iter()
                .any(|field| field.name.is_none() && field.type_name.trim() == "error")
        {
            return true;
        }
    }
    false
}

thread_local! {
    /// How many [`emit_returned_functions`] are resolving on this thread: a local bound to a
    /// call of a function returning a local bound to a call nests them, and a cycle of such
    /// bindings stops at [`MAX_RETURN_DEPTH`].
    static RETURN_DEPTH: Cell<u8> = const { Cell::new(0) };
}

/// See [`RETURN_DEPTH`].
const MAX_RETURN_DEPTH: u8 = 4;

/// A bare call through a local bound to a call's result reaches the functions the called
/// callable returns ([`IndexedCallable::returned_values`]): `trans.py`
/// `is_valid_index = is_valid_index_factory(LL)` then `is_valid_index(idx)` runs the inner
/// `is_valid_index` that `is_valid_index_factory` returns. Certain only when
/// the call certainly binds one callable, the binding is not a reassignable package-level
/// one, and every value that callable returns certainly names one same function; several
/// returned functions, or a returned value naming none (a lambda, a call result), make each
/// edge possible. Returns `false`, and emits nothing, when no returned function is known.
fn emit_returned_functions(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    package_values: &PackageValues<'_>,
    out: &mut ResolutionOutput,
) -> bool {
    let Some(binding) = find_binding_in_scope(
        index,
        call.file_id,
        Some(caller_id),
        call.span,
        &call.callee,
    ) else {
        return false;
    };
    let BindingSource::CallReturn { expr, return_index } = &binding.source else {
        return false;
    };
    // A call inside the declaration (`guard let retrier = retrier(for: request)`) is the one
    // that makes the value, not a call through it.
    if call.span.start_byte < binding.span.end_byte {
        return false;
    }
    let Some(made) = bound_call_site(index, binding.file_id, binding.span, expr) else {
        return false;
    };
    let depth = RETURN_DEPTH.get();
    if depth >= MAX_RETURN_DEPTH {
        return false;
    }
    RETURN_DEPTH.set(depth.saturating_add(1));
    let found = returned_functions(index, registry, made, *return_index, package_values);
    RETURN_DEPTH.set(depth);
    let Some((targets, uncertain)) = found else {
        return false;
    };
    let reassignable = binding.enclosing_callable.is_none()
        && call_adapter(index, registry, call)
            .is_some_and(Adapter::package_function_values_reassignable);
    let several = targets.len() > 1;
    for (target, reason) in targets {
        let possible = reason.or_else(|| {
            (uncertain || several || reassignable).then_some(PossibleReason::ReassignableBinding)
        });
        out.edges.push(ResolvedEdge {
            from: caller_id,
            to: target,
            dispatch: DispatchKind::Direct,
            line: call.span.start_line,
            possible,
        });
    }
    true
}

/// The call site written as `expr` within `within` (the declaration of a local bound to its
/// result) in `file_id`: one call `callee(..)` or `qualifier.callee(..)`, not a chain.
fn bound_call_site<'idx>(
    index: &'idx Workspace,
    file_id: FileId,
    within: Span,
    expr: &str,
) -> Option<&'idx IndexedCall> {
    let text = expr.trim();
    let open = text.find('(')?;
    // The first argument list must close the expression (`make(x)`, not `make(x).other()`).
    let mut depth = 0_usize;
    for (at, ch) in text.char_indices().skip(open) {
        match ch {
            '(' => depth = depth.saturating_add(1),
            ')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 && at.saturating_add(1) != text.len() {
                    return None;
                }
            }
            _ => {}
        }
    }
    let path = text.get(..open)?.trim();
    let (qualifier, callee) = match path.rsplit_once('.') {
        Some((qualifier, callee)) => (Some(qualifier.trim()), callee.trim()),
        None => (None, path),
    };
    let mut sites = index
        .calls_in_byte_range(file_id, within.start_byte, within.end_byte)
        .iter()
        .filter_map(|&(_, idx)| index.calls.get(idx))
        .filter(|site| {
            !site.function_reference
                && !site.is_property_access
                && site.callee == callee
                && site.qualifier.as_deref().map(str::trim) == qualifier
        });
    let site = sites.next()?;
    sites.next().is_none().then_some(site)
}

/// The callables `made` (a call site) certainly or possibly returns, each with the reason
/// its own resolution is only possible, and whether any of them is uncertain beyond that:
/// `made` binds several callables or one only possibly, or one of them returns a value
/// naming no workspace callable. `None` when none of them returns a known function.
fn returned_functions(
    index: &Workspace,
    registry: &Registry,
    made: &IndexedCall,
    return_index: u32,
    package_values: &PackageValues<'_>,
) -> Option<(BTreeMap<CallableId, Option<PossibleReason>>, bool)> {
    let made_caller = made.enclosing_callable?;
    let mut bound = ResolutionOutput::default();
    resolve_one(
        index,
        registry,
        made_caller,
        made,
        package_values,
        &mut bound,
    );
    let makers: BTreeMap<CallableId, Option<PossibleReason>> = bound
        .edges
        .iter()
        .map(|edge| (edge.to, edge.possible))
        .collect();
    let mut uncertain = makers.len() > 1 || makers.values().any(Option::is_some);
    let mut targets: BTreeMap<CallableId, Option<PossibleReason>> = BTreeMap::new();
    for (maker_id, maker_possible) in makers {
        let Some(maker) = index.callables.get(maker_id.idx()) else {
            continue;
        };
        let matching: Vec<_> = maker
            .returned_values
            .iter()
            .filter(|returned| returned.return_index.unwrap_or(0) == return_index)
            .collect();
        if matching.is_empty() {
            uncertain = true;
            continue;
        }
        for returned in matching {
            let Some(name) = returned.name.as_deref() else {
                uncertain = true;
                continue;
            };
            let mut via = made.clone();
            via.file_id = maker.file_id;
            via.enclosing_callable = Some(maker_id);
            via.qualifier.clone_from(&returned.qualifier);
            name.clone_into(&mut via.callee);
            via.arg_count = None;
            via.qualifier_is_path = false;
            via.non_virtual = false;
            via.constructs_this_class = false;
            via.function_reference = true;
            via.span = returned.span;
            if let Some(extra) = via.extra.as_deref_mut() {
                extra.type_args.clear();
                extra.callback_args.clear();
                extra.arg_labels = None;
                extra.outer_receivers.clear();
            }
            let mut named = ResolutionOutput::default();
            resolve_function_reference(index, registry, maker_id, &via, package_values, &mut named);
            // A returned property (`return self.flag_activation_value`, `core.py`)
            // returns the getter's result, not the getter.
            let found: Vec<&ResolvedEdge> = named
                .edges
                .iter()
                .filter(|edge| edge.from == maker_id)
                .filter(|edge| {
                    !index
                        .callables
                        .get(edge.to.idx())
                        .is_some_and(|target| target.is_property)
                })
                .collect();
            if found.is_empty() {
                uncertain = true;
            }
            for edge in found {
                let possible = edge.possible.or(maker_possible);
                let kept = targets.entry(edge.to).or_insert(possible);
                *kept = kept.and(possible);
            }
        }
    }
    (!targets.is_empty()).then_some((targets, uncertain))
}

/// Stage 4: Bare calls (`helper()`, closures/fn-tables, same-file, same-package, dot-imports, builtins).
fn resolve_bare(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    package_values: &PackageValues<'_>,
    out: &mut ResolutionOutput,
) {
    let scoped_binding = find_binding_in_scope(
        index,
        call.file_id,
        Some(caller_id),
        call.span,
        &call.callee,
    );

    // Local closure or function-table bindings (`handlers := map[string]func(){"create": onCreate}`).
    if emit_function_values(
        index,
        registry,
        caller_id,
        call,
        package_values,
        scoped_binding,
        out,
    ) || emit_function_local_import_call(index, registry, caller_id, call, out)
    {
        return;
    }

    if emit_returned_functions(index, registry, caller_id, call, package_values, out) {
        return;
    }

    // Indirect invocation of a variable/parameter/receiver with a function type (`fn(x)`):
    // the binding shadows any same-named function.
    if is_callable_typed_binding(
        index,
        registry,
        call.file_id,
        Some(caller_id),
        call.span,
        &call.callee,
        scoped_binding,
    ) {
        return;
    }

    let implicit_self =
        call_adapter(index, registry, call).is_none_or(Adapter::implicit_self_bare_calls);
    if implicit_self && emit_implicit_self_method(index, registry, caller_id, call, out) {
        return;
    }

    if emit_lexical_scope_call(
        index,
        caller_id,
        call.file_id,
        &call.callee,
        call.span.start_line,
        implicit_self,
        out,
    ) {
        return;
    }

    // Scope tiers: the caller's file, then its imports, then its directory and included files.
    if emit_file_or_alt_import(index, registry, caller_id, call, out)
        || resolve_bare_import(index, registry, caller_id, call, out)
        // A workspace glob that declares the name binds it: real evidence, ahead of the
        // same-directory and workspace-unique guesses below.
        || emit_glob_call(index, registry, caller_id, call, false, out)
        || emit_scoped_bare_call(
            index,
            registry,
            caller_id,
            call.file_id,
            &call.callee,
            call.span.start_line,
            out,
        )
    {
        return;
    }

    if emit_global_unique_call(
        index,
        registry,
        caller_id,
        call.file_id,
        &call.callee,
        call.span.start_line,
        out,
    ) {
        return;
    }

    if emit_glob_call(index, registry, caller_id, call, true, out) {
        return;
    }
    if let Some(file) = index.files.get(call.file_id.idx()) {
        let adapter = registry.by_id(file.language_id);
        if adapter.is_some_and(|lang| lang.is_builtin(&call.callee)) {
            return;
        }
    }

    // A local parameter or variable of the same name (`function _any(Class: SchemaClass<T>) {
    // return new Class(...); }` in `api.ts`) shadows any workspace class of that name:
    // constructing it is dynamic, never a direct call to `util.ts::Class.constructor`.
    if scoped_binding.is_some() {
        return;
    }

    // Constructor call (`Foo(...)`) or type conversion (`Frame(pc)`): link to the type's
    // constructor when it declares one, else stay silent. In a method, the owner's nested
    // type of that name comes first (`new CleanupNode()` in `Iterator::RegisterCleanup`).
    let scoped = nested_in_owner(index, Some(caller_id), &call.callee);
    let ctor_ids = owner_type_ids(
        index,
        call.file_id,
        scoped.as_deref().unwrap_or(&call.callee),
    );
    if !ctor_ids.is_empty() {
        emit_construction(index, caller_id, call, &ctor_ids, out);
        return;
    }

    push_unresolved(index, call, "unresolved bare call", out);
}

/// Resolves a bare call through the globs binding names at it (`use crate::character::complete::*`
/// inside `src/bytes/complete.rs` `unquote`). Returns `false` when no glob binds it.
/// A workspace glob whose module declares the name binds it first ([`emit_workspace_glob_call`]).
/// Only with `external` does an external glob, whose members are unknown, bind it, as the
/// last resort.
fn emit_glob_call(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    external: bool,
    out: &mut ResolutionOutput,
) -> bool {
    let Some(file) = index.files.get(call.file_id.idx()) else {
        return false;
    };
    if !file.imports.iter().any(|import| import.is_glob) {
        return false;
    }
    if emit_workspace_glob_call(index, registry, caller_id, call, out) {
        return true;
    }
    // A `crate::x` path names no member of an external glob.
    let crate_paths = marks_path_qualifiers(index, call.file_id);
    if !external || crate_paths && is_crate_relative_path(&call.callee) {
        return false;
    }
    let adapter = registry.by_id(file.language_id);
    let Some(import) = with_file_import_scopes(index, call.file_id, |scopes| {
        if !scopes.has_glob {
            return None;
        }
        file.imports
            .iter()
            .enumerate()
            .find_map(|(import_idx, import)| {
                (import.is_glob
                    && scopes.import_binds_at(import_idx, import, call.span)
                    && !matches!(
                        index.import_target(call.file_id, import_idx),
                        ImportTarget::File(_) | ImportTarget::Dir(_)
                    )
                    && !(crate_paths && is_crate_relative_path(&import.path))
                    && index.resolve_workspace_import_dir(&import.path).is_none())
                .then_some(import)
            })
    }) else {
        return false;
    };
    push_external(
        index,
        call,
        caller_id,
        adapter.is_some_and(|lang| lang.is_stdlib_import(&import.path)),
        &import.path,
        &call.callee,
        out,
    );
    true
}

/// Links a bare call to what the workspace globs binding names at it declare under its name.
/// A glob of a workspace module (`use crate::character::complete::*`,
/// `src/bytes/complete.rs`) binds only the names that module declares: never a prelude name
/// (`size_of`) it lacks. When several such globs declare it, a language whose later imports
/// rebind a name ([`Adapter::later_glob_imports_shadow`], Python's `from m import *`) runs
/// the last one's, when it precedes the call. Otherwise each is possible: a Rust use of
/// a name two globs bring in does not compile unless an item the index missed shadows them.
fn emit_workspace_glob_call(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    out: &mut ResolutionOutput,
) -> bool {
    let Some(file) = index.files.get(call.file_id.idx()) else {
        return false;
    };
    let crate_paths = marks_path_qualifiers(index, call.file_id);
    let line = call.span.start_line;
    // Per declaring glob: its import span and the edges it binds the call to.
    let mut bound: Vec<(Span, Vec<ResolvedEdge>)> = Vec::new();
    let glob_indices: Vec<usize> = with_file_import_scopes(index, call.file_id, |scopes| {
        if !scopes.has_glob {
            return Vec::new();
        }
        file.imports
            .iter()
            .enumerate()
            .filter_map(|(import_idx, import)| {
                (import.is_glob && scopes.import_binds_at(import_idx, import, call.span))
                    .then_some(import_idx)
            })
            .collect()
    });
    if glob_indices.is_empty() {
        return false;
    }
    for import_idx in glob_indices {
        let Some(import) = file.imports.get(import_idx) else {
            continue;
        };
        let mut found = ResolutionOutput::default();
        let resolved = index.import_target(call.file_id, import_idx);
        let declares = match resolved {
            ImportTarget::File(target) => {
                emit_file_call(index, caller_id, target, &call.callee, line, &mut found)
            }
            ImportTarget::Dir(dir) => {
                emit_module_dir_call(index, caller_id, call, &dir, &mut found)
            }
            ImportTarget::External => {
                if crate_paths && is_crate_relative_path(&import.path) {
                    false
                } else if let Some(dir) = index.resolve_workspace_import_dir(&import.path) {
                    emit_package_call(index, caller_id, &dir, &call.callee, line, &mut found)
                } else {
                    false
                }
            }
        };
        if declares {
            bound.push((import.span, found.edges));
        }
    }
    let later_shadow = registry
        .by_id(file.language_id)
        .is_some_and(Adapter::later_glob_imports_shadow);
    if bound.is_empty() {
        return false;
    }
    if bound.len() > 1 {
        let mut ambiguous = true;
        if later_shadow {
            // The last glob rebinds the name the earlier ones bound, when it has run by the call.
            // One below the call (at module level, after the calling function) may run first.
            bound.sort_by_key(|(span, _)| span.start_byte);
            if let Some(last) = bound.pop_if(|(span, _)| span.start_byte <= call.span.start_byte) {
                bound = vec![last];
                ambiguous = false;
            }
        }
        if ambiguous {
            for edge in bound.iter_mut().flat_map(|(_, edges)| edges.iter_mut()) {
                edge.possible = edge
                    .possible
                    .or(Some(PossibleReason::AlternativeDefinition));
            }
        }
    }
    out.edges
        .extend(bound.into_iter().flat_map(|(_, edges)| edges));
    true
}

/// Links a bare call to free functions named `call.callee` declared in the imported module
/// directory `dir` (such as a `SwiftPM` sibling target `Sources/<Target>`).
fn emit_module_dir_call(
    index: &Workspace,
    caller_id: CallableId,
    call: &IndexedCall,
    dir: &str,
    out: &mut ResolutionOutput,
) -> bool {
    let Some(cids) = index.callables_named(&call.callee) else {
        return false;
    };
    let in_module: Vec<CallableId> = cids
        .iter()
        .copied()
        .filter(|cid| {
            index.callables.get(cid.idx()).is_some_and(|callable| {
                callable.owner_type.is_none()
                    && callable.kind == CallableKind::Function
                    && callable.visible_from_module(index, call.file_id)
                    && index
                        .files
                        .get(callable.file_id.idx())
                        .is_some_and(|file| file.module == dir || file.dir_path == dir)
            })
        })
        .collect();
    if in_module.is_empty() {
        return false;
    }
    let compatible: Vec<CallableId> = in_module
        .iter()
        .copied()
        .filter(|cid| {
            index.callables.get(cid.idx()).is_some_and(|callable| {
                call.arg_count
                    .is_none_or(|count| callable.accepts_arg_count(count))
                    && call
                        .arg_labels()
                        .is_none_or(|labels| callable.accepts_arg_labels(labels))
            })
        })
        .collect();
    let targets = if compatible.is_empty() {
        in_module
    } else {
        compatible
    };
    let possible = (targets.len() > 1).then_some(PossibleReason::AmbiguousOverload);
    for to in targets {
        out.edges.push(ResolvedEdge {
            from: caller_id,
            to,
            dispatch: DispatchKind::Direct,
            line: call.span.start_line,
            possible,
        });
    }
    true
}

/// Links a bare construction `call` of the types `ids` ([`emit_constructor_call`]), plus the
/// subclass constructors `new this()` in a static method may run.
fn emit_construction(
    index: &Workspace,
    caller_id: CallableId,
    call: &IndexedCall,
    ids: &[TypeId],
    out: &mut ResolutionOutput,
) {
    emit_constructor_call(index, caller_id, ids, call.span.start_line, out);
    if call.constructs_this_class {
        emit_subclass_constructors(index, caller_id, ids, call.span.start_line, out);
    }
}

/// `new this()` in a static method of `ids` constructs whichever class the method was
/// called through: the owner itself (certain, emitted by the caller), or a transitive
/// workspace subclass that inherits the method (`Sub.create()`). Each subclass's own
/// constructor is possible, since nothing shows the method is called through it. A
/// subclass without one runs the inherited constructor, which is already linked.
fn emit_subclass_constructors(
    index: &Workspace,
    caller_id: CallableId,
    ids: &[TypeId],
    line: u32,
    out: &mut ResolutionOutput,
) {
    if !ids.iter().any(|id| !index.subtypes_of(*id).is_empty()) {
        return;
    }
    let mut seen: FxHashSet<TypeId> = ids.iter().copied().collect();
    let mut queue: Vec<TypeId> = ids.to_vec();
    let mut targets: Vec<CallableId> = Vec::new();
    while let Some(id) = queue.pop() {
        for sub in index.subtypes_of(id) {
            if !seen.insert(*sub) {
                continue;
            }
            queue.push(*sub);
            for &method_sym in index.methods_of_type.get(sub.idx()).into_iter().flatten() {
                if let Some(cids) = index.type_methods.get(&(*sub, method_sym)) {
                    targets.extend(cids.iter().copied().filter(|cid| {
                        index
                            .callables
                            .get(cid.idx())
                            .is_some_and(|callable| callable.kind == CallableKind::Constructor)
                    }));
                }
            }
        }
    }
    if targets.len() > 1 {
        targets.sort_unstable();
        targets.dedup();
    }
    for target in targets {
        out.edges.push(ResolvedEdge {
            from: caller_id,
            to: target,
            dispatch: DispatchKind::DynamicDispatch,
            line,
            possible: Some(PossibleReason::DispatchNoEvidence),
        });
    }
}

/// Resolves a macro invocation (Rust `tri!(..)`) to the [`CallableKind::Macro`] definitions
/// of its name in textual scope ([`crate::hir::ModDecl`]): those before the call in its own
/// file, those before the `mod` item of each enclosing module's file, and those of a
/// `#[macro_use]` module declared before either. Macros share no namespace with functions.
/// Certain with one definition in scope; several (`cfg` alternatives, or a shadowed one) are
/// each possible. With none, a builtin (`println!`) is silent and anything else unresolved.
fn resolve_macro(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    out: &mut ResolutionOutput,
) {
    let mut found = Vec::new();
    let mut visited = FxHashSet::default();
    let _: bool = visited.insert(call.file_id);
    macros_in_scope(
        index,
        call.file_id,
        &call.callee,
        call.span.start_byte,
        &mut visited,
        &mut found,
    );
    let mut module = vec![call.file_id];
    while let Some(file_id) = module.pop() {
        for (parent, at) in index.mod_parents_of(file_id) {
            let Some(decl) = index
                .files
                .get(parent.idx())
                .and_then(|file| file.mod_decls.get(*at))
            else {
                continue;
            };
            if visited.insert(*parent) {
                macros_in_scope(
                    index,
                    *parent,
                    &call.callee,
                    decl.span.start_byte,
                    &mut visited,
                    &mut found,
                );
                module.push(*parent);
            }
        }
    }
    found.sort_unstable();
    found.dedup();
    if found.is_empty() {
        let builtin = index
            .files
            .get(call.file_id.idx())
            .and_then(|file| registry.by_id(file.language_id))
            .is_some_and(|lang| lang.is_builtin(&call.callee));
        if !builtin {
            push_unresolved(index, call, "unresolved macro", out);
        }
        return;
    }
    let possible = (found.len() > 1).then_some(PossibleReason::AlternativeDefinition);
    for to in found {
        out.edges.push(ResolvedEdge {
            from: caller_id,
            to,
            dispatch: DispatchKind::Direct,
            line: call.span.start_line,
            possible,
        });
    }
}

/// Collects the macros named `name` that `file_id` holds in scope at byte `before`: its own
/// definitions before it, and those its `#[macro_use]` out-of-line modules declared before it
/// leave in scope, recursively. A definition or `mod` item inside an inline module that does
/// not enclose `before` is out of scope unless that module is `#[macro_use]`.
fn macros_in_scope(
    index: &Workspace,
    file_id: FileId,
    name: &str,
    before: u32,
    visited: &mut FxHashSet<FileId>,
    found: &mut Vec<CallableId>,
) {
    let Some(file) = index.files.get(file_id.idx()) else {
        return;
    };
    let in_scope = |at: u32| {
        at < before
            && !file.mod_decls.iter().any(|decl| {
                let inside = |byte: u32| decl.span.start_byte <= byte && byte < decl.span.end_byte;
                decl.inline && !decl.macro_use && inside(at) && !inside(before)
            })
    };
    for cid in index
        .callables_by_file
        .get(file_id.idx())
        .into_iter()
        .flatten()
    {
        if let Some(callable) = index.callables.get(cid.idx())
            && callable.kind == CallableKind::Macro
            && callable.name == name
            && in_scope(callable.span.start_byte)
        {
            found.push(*cid);
        }
    }
    for (decl, mod_file) in file.mod_decls.iter().zip(&file.mod_files) {
        if let Some(child) = *mod_file
            && decl.macro_use
            && in_scope(decl.span.start_byte)
            && visited.insert(child)
        {
            macros_in_scope(index, child, name, u32::MAX, visited, found);
        }
    }
}

/// Resolves a bare call to a callable declared in an enclosing lexical scope of the caller in
/// the same file: a nested function of the caller or of one of its enclosing functions
/// (Python `def outer(): def inner(): ...`), or, when `through_types` (implicit `this`), a
/// member of an enclosing container type (Zig `Xev.Loop.init` calling `Xev.superset`, Java
/// inner classes calling outer methods). Innermost scope wins.
fn emit_lexical_scope_call(
    index: &Workspace,
    caller_id: CallableId,
    file_id: FileId,
    target_name: &str,
    line: u32,
    through_types: bool,
    out: &mut ResolutionOutput,
) -> bool {
    let named_cids = index.file_callables_named(file_id, target_name);
    if named_cids.is_empty() {
        return false;
    }
    let has_dot = target_name.contains('.');
    if !has_dot && named_cids == [caller_id] {
        return false;
    }
    let Some(caller) = index.callables.get(caller_id.idx()) else {
        return false;
    };
    // Adapters that pre-qualify nested defs (Python `outer.inner()`) name the target exactly.
    if has_dot {
        let mut matched = false;
        let caller_owner = caller.owner_type.as_deref();
        for &cid in named_cids {
            if index
                .callables
                .get(cid.idx())
                .is_some_and(|callable| callable.owner_type.as_deref() == caller_owner)
            {
                out.edges.push(ResolvedEdge {
                    from: caller_id,
                    to: cid,
                    dispatch: DispatchKind::Direct,
                    line,
                    possible: None,
                });
                matched = true;
            }
        }
        if matched {
            return true;
        }
    }
    let caller_path = caller.owner_type.as_deref().map_or_else(
        || caller.name.clone(),
        |owner| format!("{owner}.{}", caller.name),
    );
    let mut scope = caller_path.as_str();
    loop {
        let is_type = !owner_type_ids(index, file_id, scope).is_empty();
        if !is_type || through_types {
            let mut matched = false;
            for &cid in named_cids {
                if cid != caller_id
                    && index
                        .callables
                        .get(cid.idx())
                        .is_some_and(|callable| callable.owner_type.as_deref() == Some(scope))
                {
                    out.edges.push(ResolvedEdge {
                        from: caller_id,
                        to: cid,
                        dispatch: DispatchKind::Direct,
                        line,
                        possible: None,
                    });
                    matched = true;
                }
            }
            if matched {
                return true;
            }
        }
        let Some((parent, _)) = scope.rsplit_once('.') else {
            return false;
        };
        scope = parent;
    }
}

/// Resolves an implicit `this.method()` bare call inside a class/struct method (Java, C++).
fn emit_implicit_self_method(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    out: &mut ResolutionOutput,
) -> bool {
    let Some(caller) = index.callables.get(caller_id.idx()) else {
        return false;
    };
    let Some(owner) = caller.owner_type.as_deref() else {
        return false;
    };
    let ids = with_caller_owner(index, caller_id, owner, caller.file_id, |_, found_ids| {
        found_ids.to_vec()
    });
    let own_methods = prefer_compatible_overloads(
        index,
        registry,
        &ids,
        call,
        owner_methods(index, owner, &ids, &call.callee),
    );
    if own_methods.is_empty() {
        return false;
    }
    emit_overload_set(index, registry, caller_id, call, &ids, &own_methods, out);
    true
}

/// Emits a call bound to `targets`: direct edges to the targets that are nodes (with a body,
/// or bodyless declarations, which reach their implementations through their
/// [`DispatchKind::Override`] edges), and, when none is, an interface boundary.
fn emit_bound(
    index: &Workspace,
    caller_id: CallableId,
    call: &IndexedCall,
    targets: &[CallableId],
    out: &mut ResolutionOutput,
) {
    let before = out.edges.len();
    for target in targets {
        if index
            .callables
            .get(target.idx())
            .is_some_and(|callable| callable.has_body || callable.is_declaration)
        {
            out.edges.push(ResolvedEdge {
                from: caller_id,
                to: *target,
                dispatch: if call.non_virtual {
                    DispatchKind::NonVirtual
                } else {
                    DispatchKind::Direct
                },
                line: call.span.start_line,
                possible: None,
            });
        }
    }
    // Overrides are reached through the targets' `Override` edges ([`link_overrides`]).
    if out.edges.len() > before {
        return;
    }
    let Some(requirement) = targets
        .iter()
        .find_map(|target| index.callables.get(target.idx()))
    else {
        return;
    };
    let file = index
        .files
        .get(requirement.file_id.idx())
        .map_or("", |file| file.rel_path.as_str());
    let owner = requirement.owner_type.as_deref().unwrap_or_default();
    let origin = format!("iface::{file}::{owner}");
    out.externals.push(ExternalHit {
        from: caller_id,
        id: format!("ext::{origin}.{}", call.callee),
        kind: ExternalKind::Interface,
        origin,
        target: format!("{owner}.{}", call.callee),
        line: call.span.start_line,
        possible: None,
    });
}

/// [`emit_bound`] for a call on a receiver of static type `ids`. A target `S` inherits from
/// a supertype runs either itself (when `S` or a subtype without an override of its own is
/// the receiver) or an override declared below `S`, never a sibling's override: the call is
/// statically bound to the inherited body ([`DispatchKind::NonVirtual`]) and reaches the
/// topmost overrides below `S` directly, whose `Override` edges continue the dispatch. A
/// receiver typed by an alias is typed by the alias's target.
fn emit_bound_on(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    ids: &[TypeId],
    targets: &[CallableId],
    out: &mut ResolutionOutput,
) {
    if call.non_virtual || ids.is_empty() {
        emit_bound(index, caller_id, call, targets, out);
        return;
    }
    let receiver = unaliased(index, ids);
    let receiver_has_subtypes = receiver.iter().any(|ty| index.subtypes.contains_key(ty));
    let mut kept: Option<Vec<CallableId>> = None;
    let mut bound: Vec<(CallableId, CallableId)> = Vec::new();
    for (idx, id) in targets.iter().enumerate() {
        let Some(target) = index.callables.get(id.idx()) else {
            if kept.is_none() {
                kept = Some(targets.get(..idx).unwrap_or_default().to_vec());
            }
            continue;
        };
        let dispatchable = dispatches(index, registry, target);
        let inherited = dispatchable
            && target.owner_type.as_deref().is_some_and(|owner| {
                let own = owner_type_ids(index, target.file_id, owner);
                !own.is_empty() && !own.iter().any(|ty| receiver.contains(ty))
            });
        if !inherited {
            if let Some(list) = &mut kept {
                list.push(*id);
            }
            continue;
        }
        let topmost = if receiver_has_subtypes {
            topmost_overrides(index, index.subtype_overrides(*id, &receiver))
        } else {
            Vec::new()
        };
        if !target.has_body && topmost.is_empty() {
            if let Some(list) = &mut kept {
                list.push(*id);
            }
            continue;
        }
        if kept.is_none() {
            kept = Some(targets.get(..idx).unwrap_or_default().to_vec());
        }
        // A target with a body runs itself, statically bound; a bodyless one only stands in,
        // through the overload passes, for the overrides below the receiver.
        out.edges.push(ResolvedEdge {
            from: caller_id,
            to: *id,
            dispatch: if target.has_body {
                DispatchKind::NonVirtual
            } else {
                DispatchKind::Direct
            },
            line: call.span.start_line,
            possible: None,
        });
        bound.extend(topmost.into_iter().map(|found| (found, *id)));
    }
    emit_bound(
        index,
        caller_id,
        call,
        kept.as_deref().unwrap_or(targets),
        out,
    );
    if bound.is_empty() {
        return;
    }
    // An interface receiver (a trait bound, a subinterface) holds any of its implementers: a
    // bodyless inherited declaration dispatches to the implementations below the receiver,
    // not to a supertype-only implementer its own override edges also reach.
    // A class receiver that implements none of them (an abstract class: `LeafNode.java`
    // `nodeName()`, abstract on Node and implemented by six leaf subclasses) runs the declaration
    // as its static target and dispatches to the implementations below it.
    let interface_receiver = all_interfaces(index, &receiver);
    for (to, base) in bound {
        let bodyless = index
            .callables
            .get(base.idx())
            .is_some_and(|callable| !callable.has_body);
        let below_receiver = !interface_receiver && !owned_by_any(index, to, &receiver);
        let dispatched = bodyless && (interface_receiver || below_receiver);
        let placeholder = bodyless && !below_receiver;
        out.narrowed.push(Narrowed {
            base,
            placeholder,
            edge: ResolvedEdge {
                from: caller_id,
                to,
                dispatch: if dispatched {
                    DispatchKind::DynamicDispatch
                } else {
                    DispatchKind::Direct
                },
                line: call.span.start_line,
                possible: if dispatched {
                    implementation_evidence(index, &receiver, to)
                } else {
                    None
                },
            },
        });
    }
}

/// Why dispatch from an interface receiver of static type `ids` to the implementation `to`
/// is only possible ([`Workspace::dispatch_possible`]), or `None` when one of the receiver's
/// interfaces evidences it.
fn implementation_evidence(
    index: &Workspace,
    ids: &[TypeId],
    to: CallableId,
) -> Option<PossibleReason> {
    let callable = index.callables.get(to.idx())?;
    let owners = owner_type_ids(
        index,
        callable.file_id,
        callable.owner_type.as_deref().unwrap_or_default(),
    );
    let mut reason = Some(PossibleReason::DispatchNoEvidence);
    for iface in ids {
        for owner in &owners {
            reason = Some(index.dispatch_possible(*iface, *owner)?);
        }
    }
    reason
}

/// `ids` with each alias whose target resolves replaced by that target (`type ia = base.It`
/// is `base.It`); an alias with no found target stays.
fn unaliased<'ids>(index: &Workspace, ids: &'ids [TypeId]) -> Cow<'ids, [TypeId]> {
    let is_alias = |id: &TypeId| {
        index
            .types
            .get(id.idx())
            .is_some_and(|decl| decl.alias_target.is_some())
    };
    if !ids.iter().any(is_alias) {
        return Cow::Borrowed(ids);
    }
    let mut out = Vec::new();
    for id in ids {
        let targets: Vec<TypeId> = index
            .expand_aliases(&[*id])
            .into_iter()
            .filter(|found| !is_alias(found))
            .collect();
        if targets.is_empty() {
            out.push(*id);
        }
        for target in targets {
            if !out.contains(&target) {
                out.push(target);
            }
        }
    }
    Cow::Owned(out)
}

/// Whether every type of `ids` is an interface (or trait).
fn all_interfaces(index: &Workspace, ids: &[TypeId]) -> bool {
    ids.iter().all(|id| {
        index
            .types
            .get(id.idx())
            .is_some_and(|decl| decl.kind == TypeKind::Interface)
    })
}

/// Whether `callable` is declared on one of the types `ids`.
fn owned_by_any(index: &Workspace, callable: CallableId, ids: &[TypeId]) -> bool {
    index.callables.get(callable.idx()).is_some_and(|target| {
        target.owner_type.as_deref().is_some_and(|owner| {
            owner_type_ids(index, target.file_id, owner)
                .iter()
                .any(|ty| ids.contains(ty))
        })
    })
}

/// The members of `found` (overrides of one method) that override none of the others.
fn topmost_overrides(index: &Workspace, found: Vec<CallableId>) -> Vec<CallableId> {
    if found.len() < 2 {
        return found;
    }
    let below: FxHashSet<CallableId> = found
        .iter()
        .filter_map(|id| index.callables.get(id.idx()))
        .flat_map(|over| {
            let owner = over.owner_type.as_deref().unwrap_or_default();
            let own = owner_type_ids(index, over.file_id, owner);
            if own.iter().any(|id| index.subtypes.contains_key(id)) {
                index.subtype_overrides(over.id, &own)
            } else {
                Vec::new()
            }
        })
        .collect();
    found.into_iter().filter(|id| !below.contains(id)).collect()
}

/// Whether a call bound to `base` may run an override instead.
fn dispatches(index: &Workspace, registry: &Registry, base: &IndexedCallable) -> bool {
    let language_default = index
        .files
        .get(base.file_id.idx())
        .and_then(|file| registry.by_id(file.language_id))
        .is_some_and(Adapter::self_calls_dispatch_to_overrides);
    (base.has_body || base.is_declaration)
        && index.dispatches_to_overrides(base.id, language_default)
}

/// The overrides and implementations a call bound to `base` may run instead, each paired
/// with why the dispatch is only possible (`None` when certain): declared subtypes'
/// overrides (certain), and an interface method's implementations on its implementers
/// ([`Workspace::dispatch_possible`]).
fn overrides_of(index: &Workspace, registry: &Registry, base: &IndexedCallable) -> Overrides {
    let Some(owner) = base.owner_type.as_deref() else {
        return Vec::new();
    };
    if !dispatches(index, registry, base) {
        return Vec::new();
    }
    let ids = owner_type_ids(index, base.file_id, owner);
    if ids.is_empty() {
        return Vec::new();
    }
    let has_interface = ids.iter().any(|id| {
        index
            .types
            .get(id.idx())
            .is_some_and(|decl| decl.kind == TypeKind::Interface)
    });
    let has_subtypes = ids.iter().any(|id| index.subtypes.contains_key(id));
    if !has_interface && !has_subtypes {
        return Vec::new();
    }
    if has_interface && is_blanket_member(index, base) {
        return Vec::new();
    }
    let mut overrides: Overrides = Vec::new();
    if has_subtypes {
        overrides.extend(
            index
                .subtype_overrides(base.id, &ids)
                .into_iter()
                .filter(|found| *found != base.id)
                .map(|found| (found, None)),
        );
    }
    if has_interface {
        if ids
            .iter()
            .any(|id| index.interface_impl_ids.contains_key(id))
        {
            overrides.extend(
                index
                    .interface_overrides(base.id, &ids)
                    .into_iter()
                    .filter(|(found, _)| *found != base.id),
            );
        }
        overrides.extend(
            blanket_members(index, base)
                .into_iter()
                .chain(foreign_members(index, base, &ids))
                .filter(|found| *found != base.id)
                .map(|found| (found, None)),
        );
    }
    if overrides.len() > 1 {
        // One entry per target, certain over possible.
        overrides.sort_by(|(left, left_possible), (right, right_possible)| {
            right
                .cmp(left)
                .then_with(|| left_possible.is_some().cmp(&right_possible.is_some()))
        });
        overrides.dedup_by_key(|(found, _)| *found);
    }
    overrides
}

/// The methods implementing trait member `base` (of the traits `ids`) on owners that are no
/// workspace type (`impl Offset for str { fn offset(..) }`), with its parameter count.
fn foreign_members(index: &Workspace, base: &IndexedCallable, ids: &[TypeId]) -> Vec<CallableId> {
    if index.foreign_impls.is_empty() || !in_owner_body_ids(index, base, ids) {
        return Vec::new();
    }
    let generics: BTreeSet<&str> = base
        .type_params
        .iter()
        .chain(
            ids.iter()
                .filter_map(|id| index.types.get(id.idx()))
                .flat_map(|decl| &decl.type_params),
        )
        .map(|param| generic_name(param))
        .collect();
    ids.iter()
        .filter_map(|id| index.foreign_impls.get(&(*id, base.name.clone())))
        .flatten()
        .copied()
        .filter(|id| {
            index.callables.get(id.idx()).is_some_and(|found| {
                found.has_body
                    && found.param_types.len() == base.param_types.len()
                    && match (&found.param_labels, &base.param_labels) {
                        (Some(got), Some(want)) => got == want,
                        (None, _) | (_, None) => true,
                    }
                    && found
                        .param_types
                        .iter()
                        .zip(&base.param_types)
                        .all(|(got, want)| param_type_overrides(got, want, &generics))
            })
        })
        .collect()
}

/// Whether `callable` is declared inside the body of one of the interface types `ids`.
fn in_owner_body_ids(index: &Workspace, callable: &IndexedCallable, ids: &[TypeId]) -> bool {
    ids.iter()
        .filter_map(|id| index.types.get(id.idx()))
        .any(|ty| {
            ty.kind == TypeKind::Interface
                && ty.file_id == callable.file_id
                && ty.span.start_byte <= callable.span.start_byte
                && callable.span.end_byte <= ty.span.end_byte
        })
}

/// Whether `callable` is declared inside the body of the trait or interface owning it, rather
/// than in a blanket impl owned by that trait (`impl<M: Matcher> Matcher for &M`).
fn in_owner_body(index: &Workspace, callable: &IndexedCallable) -> bool {
    let Some(owner) = callable.owner_type.as_deref() else {
        return false;
    };
    in_owner_body_ids(
        index,
        callable,
        &owner_type_ids(index, callable.file_id, owner),
    )
}

/// The methods named like trait member `base` that blanket impls of its trait define
/// (`impl<M: Matcher> Matcher for &M`): they share the trait as owner but lie outside it.
fn blanket_members(index: &Workspace, base: &IndexedCallable) -> Vec<CallableId> {
    let Some(owner) = base.owner_type.as_deref() else {
        return Vec::new();
    };
    if !in_owner_body(index, base) {
        return Vec::new();
    }
    let traits = owner_type_ids(index, base.file_id, owner);
    let generics: BTreeSet<&str> = base
        .type_params
        .iter()
        .chain(
            traits
                .iter()
                .filter_map(|id| index.types.get(id.idx()))
                .flat_map(|decl| &decl.type_params),
        )
        .map(|param| generic_name(param))
        .collect();
    let is_swift = index
        .files
        .get(base.file_id.idx())
        .is_some_and(|file| file.language_id == "swift");
    index
        .owner_methods_named(owner, &base.name)
        .into_iter()
        .flatten()
        .copied()
        .filter(|id| *id != base.id)
        .filter_map(|id| index.callables.get(id.idx()))
        .filter(|found| {
            found.has_body
                && found.is_static == base.is_static
                && (!is_swift || found.type_params.len() == base.type_params.len())
                && found.param_types.len() == base.param_types.len()
                && match (&found.param_labels, &base.param_labels) {
                    (Some(got), Some(want)) => got == want,
                    (None, _) | (_, None) => true,
                }
                && found
                    .param_types
                    .iter()
                    .zip(&base.param_types)
                    .all(|(got, want)| param_type_overrides(got, want, &generics))
                && !in_owner_body(index, found)
                && owner_type_ids(index, found.file_id, owner) == traits
        })
        .map(|found| found.id)
        .collect()
}

/// Whether `callable` is a blanket impl's method: owned by a trait that declares a
/// same-named member in its own body. It is reached from that member, and overridden by
/// nothing.
fn is_blanket_member(index: &Workspace, callable: &IndexedCallable) -> bool {
    let Some(owner) = callable.owner_type.as_deref() else {
        return false;
    };
    let twins = index
        .owner_methods_named(owner, &callable.name)
        .unwrap_or(&[]);
    twins.len() > 1
        && !in_owner_body(index, callable)
        && twins
            .iter()
            .filter_map(|id| index.callables.get(id.idx()))
            .any(|twin| {
                twin.id != callable.id && blanket_members(index, twin).contains(&callable.id)
            })
}

/// Drops the blanket-impl methods from `targets` when the trait member they implement is
/// also a target: calls bind to the trait's member, whose override edges reach them.
fn prefer_trait_members(index: &Workspace, targets: Vec<CallableId>) -> Vec<CallableId> {
    if targets.len() < 2 {
        return targets;
    }
    let members: Vec<&IndexedCallable> = targets
        .iter()
        .filter_map(|id| index.callables.get(id.idx()))
        .filter(|callable| in_owner_body(index, callable))
        .collect();
    if members.is_empty() {
        return targets;
    }
    let blanket: Vec<CallableId> = members
        .iter()
        .flat_map(|member| blanket_members(index, member))
        .collect();
    targets
        .into_iter()
        .filter(|id| !blanket.contains(id))
        .collect()
}

/// Per-callable override list returned by [`compute_all_overrides`] and
/// [`compute_callable_overrides`].
pub(crate) type CallableOverrides = Overrides;

/// Computes `overrides_of` for every callable in `index` in parallel.
#[must_use]
pub(crate) fn compute_all_overrides(
    index: &Workspace,
    registry: &Registry,
) -> Vec<CallableOverrides> {
    let chunks: Vec<&[IndexedCallable]> = index.callables.chunks(RESOLVE_CHUNK).collect();
    let next = AtomicUsize::new(0);
    let workers = thread::available_parallelism()
        .map_or(1, NonZeroUsize::get)
        .min(chunks.len().max(1));
    let mut parts: Vec<(usize, Vec<Overrides>)> = thread::scope(|scope| {
        let handles: Vec<_> = iter::repeat_with(|| {
            scope.spawn(|| {
                let mut done = Vec::new();
                loop {
                    let at = next.fetch_add(1, Ordering::Relaxed);
                    let Some(chunk) = chunks.get(at) else {
                        break;
                    };
                    let part = chunk
                        .iter()
                        .map(|base| overrides_of(index, registry, base))
                        .collect();
                    done.push((at, part));
                }
                done
            })
        })
        .take(workers)
        .collect();
        handles
            .into_iter()
            .flat_map(|handle| {
                handle
                    .join()
                    .unwrap_or_else(|panic| panic::resume_unwind(panic))
            })
            .collect()
    });
    parts.sort_unstable_by_key(|(at, _)| *at);
    let mut found: Vec<Overrides> = Vec::with_capacity(index.callables.len());
    for (_, part) in parts {
        found.extend(part);
    }
    found
}

/// Computes `overrides_of` for a single callable.
#[must_use]
pub(crate) fn compute_callable_overrides(
    index: &Workspace,
    registry: &Registry,
    base: &IndexedCallable,
) -> CallableOverrides {
    overrides_of(index, registry, base)
}

/// Materializes chained [`DispatchKind::Override`] edges from precomputed per-callable overrides.
#[must_use]
pub(crate) fn chain_override_edges(
    index: &Workspace,
    found: &[CallableOverrides],
) -> Vec<ResolvedEdge> {
    let mut out = Vec::new();
    let mut chained: FxHashSet<CallableId> = FxHashSet::default();
    for (base, overrides) in index.callables.iter().zip(found) {
        if overrides.is_empty() {
            continue;
        }
        if let [(target, possible)] = overrides.as_slice() {
            out.push(ResolvedEdge {
                from: base.id,
                to: *target,
                dispatch: DispatchKind::Override,
                line: index
                    .callables
                    .get(target.idx())
                    .map_or(0, |callable| callable.span.start_line),
                possible: *possible,
            });
            continue;
        }
        chained.clear();
        chained.extend(
            overrides
                .iter()
                .flat_map(|(via, _)| found.get(via.idx()).into_iter().flatten())
                .map(|(target, _)| *target),
        );
        for (target, possible) in overrides {
            if chained.contains(target) {
                continue;
            }
            out.push(ResolvedEdge {
                from: base.id,
                to: *target,
                dispatch: DispatchKind::Override,
                line: index
                    .callables
                    .get(target.idx())
                    .map_or(0, |callable| callable.span.start_line),
                possible: *possible,
            });
        }
    }
    out
}

/// Collects generated-service edges (`link_generated_services`) into a standalone vector.
#[must_use]
pub(crate) fn compute_generated_service_edges(index: &Workspace) -> Vec<ResolvedEdge> {
    let mut tmp = ResolutionOutput::default();
    link_generated_services(index, &mut tmp);
    tmp.edges
}

/// Assembles a finalized [`ResolutionOutput`] from pre-filtered per-file recorded outputs,
/// precomputed generated-service edges, and precomputed override edges (zero redundant
/// `link_overrides` and zero full-edge OS/visibility rescan).
#[must_use]
pub(crate) fn assemble_resolution_output(
    index: &Workspace,
    recorded: &[RecordedFileResolution],
    generated_edges: &[ResolvedEdge],
    override_edges: &[ResolvedEdge],
) -> ResolutionOutput {
    let mut out = ResolutionOutput::default();
    let mut total_edges = generated_edges.len().saturating_add(override_edges.len());
    let (mut total_ext, mut total_unres) = (0_usize, 0_usize);
    for rec in recorded {
        total_edges = total_edges.saturating_add(rec.output.edges.len());
        total_ext = total_ext.saturating_add(rec.output.externals.len());
        total_unres = total_unres.saturating_add(rec.output.unresolved.len());
    }
    out.edges.reserve(total_edges);
    out.externals.reserve(total_ext);
    out.unresolved.reserve(total_unres);
    let edge_ok = |edge: &ResolvedEdge| -> bool {
        match (
            index.callables.get(edge.from.idx()),
            index.callables.get(edge.to.idx()),
        ) {
            (Some(from), Some(to)) => {
                (to.has_body || to.is_declaration)
                    && index.os_compatible(from.file_id, to.file_id)
                    && (matches!(
                        edge.dispatch,
                        DispatchKind::DynamicDispatch | DispatchKind::Override
                    ) || to.visible_from_file(from.file_id))
            }
            _ => true,
        }
    };
    out.edges
        .extend(generated_edges.iter().filter(|edge| edge_ok(edge)).cloned());
    for rec in recorded {
        out.edges.extend_from_slice(&rec.output.edges);
        out.externals.extend_from_slice(&rec.output.externals);
        out.unresolved.extend_from_slice(&rec.output.unresolved);
    }
    out.edges
        .extend(override_edges.iter().filter(|edge| edge_ok(edge)).cloned());
    out
}

/// Demand-driven subgraph resolution: resolves ONLY the call sites in `dirty_files` (indices into
/// `index.files`) and filters resulting edges for OS compatibility and visibility.
///
/// Intended for skeleton-backed incremental queries where only `dirty_files` have hydrated call
/// bodies in `index`.
#[must_use]
pub fn resolve_subgraph(
    index: &Workspace,
    registry: &Registry,
    dirty_files: &[usize],
) -> ResolutionOutput {
    if dirty_files.is_empty() {
        return ResolutionOutput::default();
    }
    let package_values = collect_package_values(index);
    let file_ranges = call_ranges_by_file(index);
    let mut out = ResolutionOutput::default();

    if dirty_files.len() <= 2 {
        for &fidx in dirty_files {
            let (start, end) = file_ranges.get(fidx).copied().unwrap_or((0, 0));
            let slice = index.calls.get(start..end).unwrap_or(&[]);
            for call in slice {
                resolve_call(index, registry, call, &package_values, &mut out);
            }
        }
        out.edges.retain(|edge| keep_resolved_edge(index, edge));
        return out;
    }

    let next = AtomicUsize::new(0);
    let workers = thread::available_parallelism()
        .map_or(1, NonZeroUsize::get)
        .min(dirty_files.len());
    let mut parts: Vec<(usize, ResolutionOutput)> = thread::scope(|scope| {
        let handles: Vec<_> = iter::repeat_with(|| {
            scope.spawn(|| {
                let mut done = Vec::new();
                loop {
                    let pos = next.fetch_add(1, Ordering::Relaxed);
                    let Some(&fidx) = dirty_files.get(pos) else {
                        break;
                    };
                    let (start, end) = file_ranges.get(fidx).copied().unwrap_or((0, 0));
                    let slice = index.calls.get(start..end).unwrap_or(&[]);
                    let mut part = ResolutionOutput {
                        edges: Vec::with_capacity(slice.len()),
                        externals: Vec::new(),
                        unresolved: Vec::new(),
                        narrowed: Vec::new(),
                    };
                    for call in slice {
                        resolve_call(index, registry, call, &package_values, &mut part);
                    }
                    part.edges.retain(|edge| keep_resolved_edge(index, edge));
                    done.push((pos, part));
                }
                done
            })
        })
        .take(workers)
        .collect();
        handles
            .into_iter()
            .flat_map(|handle| {
                handle
                    .join()
                    .unwrap_or_else(|payload| panic::resume_unwind(payload))
            })
            .collect()
    });
    parts.sort_unstable_by_key(|(pos, _)| *pos);
    for (_, part) in parts {
        out.edges.extend(part.edges);
        out.externals.extend(part.externals);
        out.unresolved.extend(part.unresolved);
    }
    out
}

/// Re-resolves only `dirty_files` (indices into `index.files`) with dependency recording in-place
/// into `cached` without running global `link_overrides`.
pub(crate) fn resolve_dirty_files_in_place(
    index: &Workspace,
    registry: &Registry,
    dirty_files: &[usize],
    cached: &mut [RecordedFileResolution],
) {
    if dirty_files.is_empty() {
        return;
    }
    let package_values = collect_package_values(index);
    let file_ranges = call_ranges_by_file(index);
    if dirty_files.len() <= 2 {
        for &fidx in dirty_files {
            let (start, end) = file_ranges.get(fidx).copied().unwrap_or((0, 0));
            let slice = index.calls.get(start..end).unwrap_or(&[]);
            let recorded = resolve_file_calls_recording(
                index,
                registry,
                FileId(u32::try_from(fidx).unwrap_or(u32::MAX)),
                slice,
                &package_values,
            );
            if let Some(slot) = cached.get_mut(fidx) {
                *slot = recorded;
            }
        }
        return;
    }
    let next = AtomicUsize::new(0);
    let workers = thread::available_parallelism()
        .map_or(1, NonZeroUsize::get)
        .min(dirty_files.len());

    let refreshed: Vec<(usize, RecordedFileResolution)> = thread::scope(|scope| {
        let handles: Vec<_> = iter::repeat_with(|| {
            scope.spawn(|| {
                let mut done = Vec::new();
                loop {
                    let pos = next.fetch_add(1, Ordering::Relaxed);
                    let Some(&fidx) = dirty_files.get(pos) else {
                        break;
                    };
                    let (start, end) = file_ranges.get(fidx).copied().unwrap_or((0, 0));
                    let slice = index.calls.get(start..end).unwrap_or(&[]);
                    let recorded = resolve_file_calls_recording(
                        index,
                        registry,
                        FileId(u32::try_from(fidx).unwrap_or(u32::MAX)),
                        slice,
                        &package_values,
                    );
                    done.push((fidx, recorded));
                }
                done
            })
        })
        .take(workers)
        .collect();
        handles
            .into_iter()
            .flat_map(|handle| {
                handle
                    .join()
                    .unwrap_or_else(|panic| panic::resume_unwind(panic))
            })
            .collect()
    });
    for (fidx, rec) in refreshed {
        if let Some(slot) = cached.get_mut(fidx) {
            *slot = rec;
        }
    }
}

/// Links every overridable method and declaration to its overrides and implementations
/// ([`DispatchKind::Override`]), chained: an override reached through another override is
/// linked from that one only (`I.m -> B.m -> C.m`, not also `I.m -> C.m`). Each callable's
/// Returns `true` if `qualifier.callee(...)` is a conversion to (or construction of) an internal
/// type (`pkg.T(x)`, `models.User(...)`), linking the type's constructor when it has one.
fn is_qualified_conversion(
    index: &Workspace,
    caller_id: CallableId,
    call: &IndexedCall,
    qualifier: &str,
    out: &mut ResolutionOutput,
) -> bool {
    let ids = owner_type_ids(index, call.file_id, &format!("{qualifier}.{}", call.callee));
    if ids.is_empty() {
        return false;
    }
    emit_constructor_call(index, caller_id, &ids, call.span.start_line, out);
    true
}

/// `pkg.exc.K()` after `import pkg.exc` (`pkg/utils.py`
/// `pkg.exceptions.AppError(..)`): a construction of the type named `callee` that the
/// package scope `dir` declares, linked to its constructors as a bare `K()` would be. Returns
/// `true` when the scope declares such a type.
fn emit_scope_construction(
    index: &Workspace,
    caller_id: CallableId,
    call: &IndexedCall,
    dir: &str,
    out: &mut ResolutionOutput,
) -> bool {
    let ids: Vec<TypeId> = index
        .scope_types(dir)
        .iter()
        .copied()
        .filter(|id| {
            index
                .types
                .get(id.idx())
                .is_some_and(|decl| decl.name == call.callee)
        })
        .collect();
    if ids.is_empty() {
        return false;
    }
    emit_constructor_call(index, caller_id, &ids, call.span.start_line, out);
    true
}

/// Links a construction of the types `ids` to their constructors: callables of kind
/// [`CallableKind::Constructor`] declared on them, else an `__init__` / `init` method found on
/// the type or (walking bases) a superclass, plus such a `__new__`. Emits nothing when there
/// is no constructor.
fn emit_constructor_call(
    index: &Workspace,
    caller_id: CallableId,
    ids: &[TypeId],
    line: u32,
    out: &mut ResolutionOutput,
) {
    let mut targets: Vec<CallableId> = Vec::new();
    for id in ids {
        for &method_sym in index.methods_of_type.get(id.idx()).into_iter().flatten() {
            if let Some(cids) = index.type_methods.get(&(*id, method_sym)) {
                targets.extend(cids.iter().copied().filter(|cid| {
                    index
                        .callables
                        .get(cid.idx())
                        .is_some_and(|callable| callable.kind == CallableKind::Constructor)
                }));
            }
        }
    }
    if targets.is_empty() {
        let is_js_ts = ids.iter().any(|id| {
            index
                .types
                .get(id.idx())
                .and_then(|decl| index.files.get(decl.file_id.idx()))
                .is_some_and(|file| matches!(file.language_id, "ts" | "tsx" | "js" | "jsx"))
        });
        let names: &[&str] = if is_js_ts {
            &["__init__", "init", "constructor"]
        } else {
            &["__init__", "init"]
        };
        for name in names {
            if let MethodLookup::Found(found) = index.find_type_methods(ids, name, 0) {
                targets = found;
                break;
            }
        }
        // Python construction also runs `__new__` (`Event()` with only `Event.__new__`),
        // unless a base outside the workspace may bring a metaclass whose `__call__` does
        // something else (an `IntEnum`'s `codes(200)` looks up a member).
        if !has_foreign_base(index, ids, 0)
            && let MethodLookup::Found(found) = index.find_type_methods(ids, "__new__", 0)
        {
            targets.extend(found);
        }
    }
    if targets.is_empty() {
        emit_same_named_free_callable(index, caller_id, ids, line, out);
        return;
    }
    if targets.len() > 1 {
        targets.sort_unstable();
        targets.dedup();
    }
    for target in targets {
        out.edges.push(ResolvedEdge {
            from: caller_id,
            to: target,
            dispatch: DispatchKind::Direct,
            line,
            possible: None,
        });
    }
}

/// A call of a type with no constructor runs the free callable of the type's name declared
/// in the type's own file. Starlark's `foo = rule(..., provides = [FooInfo])` is both the
/// callable `foo` and a type `foo`, so a loaded `foo(...)` reaches here. TypeScript's
/// `interface Foo` plus `function Foo` merge, and calling `Foo` runs the function. One such
/// callable is certain. Several are alternatives, each possible.
fn emit_same_named_free_callable(
    index: &Workspace,
    caller_id: CallableId,
    ids: &[TypeId],
    line: u32,
    out: &mut ResolutionOutput,
) {
    let mut targets: Vec<CallableId> = Vec::new();
    for id in ids {
        let Some(ty) = index.types.get(id.idx()) else {
            continue;
        };
        targets.extend(
            index
                .file_callables_named(ty.file_id, &ty.name)
                .iter()
                .copied()
                .filter(|cid| {
                    index
                        .callables
                        .get(cid.idx())
                        .is_some_and(|callable| callable.owner_type.is_none())
                }),
        );
    }
    if targets.len() > 1 {
        targets.sort_unstable();
        targets.dedup();
    }
    let possible = (targets.len() > 1).then_some(PossibleReason::AlternativeDefinition);
    for target in targets {
        out.edges.push(ResolvedEdge {
            from: caller_id,
            to: target,
            dispatch: DispatchKind::Direct,
            line,
            possible,
        });
    }
}

/// `import utils from './utils.js'; utils.findKey()` reads `findKey` from the object utils.js
/// default-exports (`export default { findKey, .. }`, `lib/utils.js`). The import
/// is the default one when utils.js declares nothing named `utils`. The last entry keyed
/// `findKey` names the callee, unless a spread after it may replace it. The call is certain
/// Resolves a call through a [`BindingSource::Merged`] object/namespace binding
/// (`const z = { ..._schemas, ..._checks }`), checking spread targets in reverse source order
/// so later spreads override earlier ones.
fn emit_merged_binding_call(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    qualifier: &str,
    scoped_binding: Option<&IndexedBinding>,
    out: &mut ResolutionOutput,
) -> bool {
    if call.qualifier_is_path || qualifier.contains(['.', ':']) {
        return false;
    }
    let Some(binding) = scoped_binding else {
        return false;
    };
    let BindingSource::Merged { targets } = &binding.source else {
        return false;
    };
    for target in targets.iter().rev() {
        let resolved = resolve_path_or_expr_type(
            index,
            registry,
            binding.file_id,
            binding.enclosing_callable,
            binding.span,
            target,
            false,
        );
        match resolved {
            ResolvedType::Package(dir) => {
                if emit_package_call(
                    index,
                    caller_id,
                    &dir,
                    &call.callee,
                    call.span.start_line,
                    out,
                ) {
                    return true;
                }
            }
            ResolvedType::Internal(inner) => {
                if matches!(
                    index.find_type_methods(&inner.ids, &call.callee, 0),
                    MethodLookup::Found(_)
                ) {
                    emit_internal_method_call(
                        index,
                        registry,
                        caller_id,
                        call,
                        (&inner.name, &inner.ids, &inner.type_args),
                        out,
                    );
                    return true;
                }
            }
            ResolvedType::External {
                is_stdlib: _,
                origin: _,
            }
            | ResolvedType::Union(_)
            | ResolvedType::Builtin
            | ResolvedType::InterfaceLiteral(_)
            | ResolvedType::Unknown => {}
        }
    }
    false
}

/// when that entry names exactly one top-level callable of utils.js; otherwise it is left
/// to the later stages.
fn emit_default_export_member_call(
    index: &Workspace,
    caller_id: CallableId,
    call: &IndexedCall,
    qualifier: &str,
    out: &mut ResolutionOutput,
) -> bool {
    if call.qualifier_is_path || qualifier.contains(['.', ':']) {
        return false;
    }
    let Some(import_idx) = index.find_import(call.file_id, qualifier) else {
        return false;
    };
    let Some(symbol) = index
        .files
        .get(call.file_id.idx())
        .and_then(|file| file.imports.get(import_idx))
        .and_then(|import| import.symbol.as_deref())
    else {
        return false;
    };
    let ImportTarget::File(target) = index.import_target(call.file_id, import_idx) else {
        return false;
    };
    let Some(file) = index.files.get(target.idx()) else {
        return false;
    };
    let top_level = |name: &str| {
        index
            .file_callables_named(target, name)
            .iter()
            .copied()
            .filter(|cid| {
                index
                    .callables
                    .get(cid.idx())
                    .is_some_and(|callable| callable.owner_type.is_none())
            })
    };
    if file.default_export_members.is_empty()
        || top_level(symbol).next().is_some()
        || index.file_bindings_named(target, symbol).next().is_some()
        || index.interner.get(symbol).is_some_and(|sym| {
            index
                .types_by_file_short
                .get(target.idx())
                .is_some_and(|types| types.contains_key(&sym))
        })
        || index.find_import(target, symbol).is_some()
    {
        return false;
    }
    let Some(member) = file
        .default_export_members
        .iter()
        .rev()
        .find(|member| member.key.as_deref().is_none_or(|key| key == call.callee))
    else {
        return false;
    };
    let (Some(_), Some(value)) = (&member.key, &member.value) else {
        return false;
    };
    let mut matching = top_level(value);
    let Some(callee) = matching.next() else {
        return false;
    };
    if matching.next().is_some() {
        return false;
    }
    out.edges.push(ResolvedEdge {
        from: caller_id,
        to: callee,
        dispatch: DispatchKind::Direct,
        line: call.span.start_line,
        possible: None,
    });
    true
}

/// Resolves a type name to its declarations in `file_id`'s context (empty if not internal).
fn owner_type_ids(index: &Workspace, file_id: FileId, name: &str) -> Vec<TypeId> {
    match index.lookup_type(file_id, name) {
        TypeLookup::Found(ids) => ids,
        TypeLookup::External { import_path: _ } | TypeLookup::NotFound => Vec::new(),
    }
}

/// Resolves a bare call against explicit symbol imports (`from x import y`, `load`, `use`).
fn resolve_bare_import(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    out: &mut ResolutionOutput,
) -> bool {
    let import_idx = match bare_call_import(index, call) {
        BareImport::None => return false,
        // A glob at the call still binds the name (`src/bytes/complete.rs` `unquote`'s
        // `use crate::character::complete::*` beside `escaped_string`'s own `one_of`).
        BareImport::Hidden => {
            if !emit_glob_call(index, registry, caller_id, call, true, out) {
                push_unresolved(index, call, "name imported only in another function", out);
            }
            return true;
        }
        BareImport::At(import_idx) => import_idx,
    };
    let Some((import_res, resolved_symbol)) =
        match_import_at_with_symbol(index, registry, call.file_id, import_idx, &call.callee, 0)
    else {
        return false;
    };
    // `from m import f as g; g()` calls `f`; barrel `export { orig as alias }` calls `orig`.
    let symbol = resolved_symbol
        .or_else(|| {
            let import = index
                .files
                .get(call.file_id.idx())?
                .imports
                .get(import_idx)?;
            import.symbol.clone()
        })
        .unwrap_or_else(|| call.callee.clone());
    match import_res {
        ResolvedType::External { is_stdlib, origin } => {
            push_external(
                index,
                call,
                caller_id,
                is_stdlib,
                &origin,
                &call.callee,
                out,
            );
            true
        }
        ResolvedType::Package(dir) => {
            emit_package_call(index, caller_id, &dir, &symbol, call.span.start_line, out)
        }
        ResolvedType::Internal(_)
        | ResolvedType::Union(_)
        | ResolvedType::Builtin
        | ResolvedType::InterfaceLiteral(_)
        | ResolvedType::Unknown => false,
    }
}

/// Whether `import` is an adapter's record of a path call's module at its first call site
/// (`crate::headers::is_chunked_` alias for `headers::is_chunked_(..)`,
/// `src/proto/h1/role.rs`), which binds the whole file, not a `use` written there.
fn records_call_site(import: &Import) -> bool {
    import
        .alias
        .as_deref()
        .is_some_and(|alias| alias.contains("::"))
}

/// The import a bare call's name is bound by ([`bare_call_import`]).
enum BareImport {
    /// No non-glob import of the file binds the name.
    None,
    /// Only imports local to functions the call is outside of (or after) bind the name.
    Hidden,
    /// This import binds it at the call.
    At(usize),
}

/// The first non-glob import of the call's file binding its callee there. The adapter records
/// imports per file, so an import inside a function body (`def f(): from m import g`) binds the
/// name only within that function (and the functions nested in it), from the import on: a call
/// elsewhere is not bound by it.
fn bare_call_import(index: &Workspace, call: &IndexedCall) -> BareImport {
    let Some(file) = index.files.get(call.file_id.idx()) else {
        return BareImport::None;
    };
    let Some(first_idx) = index.find_import(call.file_id, &call.callee) else {
        return BareImport::None;
    };
    let mut found = BareImport::None;
    for (offset, import) in file
        .imports
        .get(first_idx..)
        .unwrap_or_default()
        .iter()
        .enumerate()
    {
        // A primitive type the adapter imports for its paths (`core::primitive::char` for
        // `char::from_u32`) is never called bare: `char('"')` (`src/bytes/complete.rs`)
        // is a function a glob brings in.
        if import.is_glob
            || import_local_name(import) != call.callee
            || import.path == "core::primitive"
        {
            continue;
        }
        let import_idx = first_idx.saturating_add(offset);
        if records_call_site(import) {
            return BareImport::At(import_idx);
        }
        if with_file_import_scopes(index, call.file_id, |scopes| {
            scopes.import_binds_at(import_idx, import, call.span)
        }) {
            return BareImport::At(import_idx);
        }
        found = BareImport::Hidden;
    }
    found
}

/// The spans of the callables of `file_id`.
fn callable_spans(index: &Workspace, file_id: FileId) -> Vec<Span> {
    index
        .callables_by_file
        .get(file_id.idx())
        .into_iter()
        .flatten()
        .filter_map(|cid| index.callables.get(cid.idx()))
        .map(|callable| callable.span)
        .collect()
}

/// Whether `outer` holds `inner`.
const fn span_holds(outer: Span, inner: Span) -> bool {
    outer.start_byte <= inner.start_byte && inner.end_byte <= outer.end_byte
}

impl FileImportScopes {
    /// Precomputes import scopes for `file_id` once per worker thread.
    fn of(index: &Workspace, file_id: FileId) -> Self {
        let Some(file) = index.files.get(file_id.idx()) else {
            return Self {
                has_glob: false,
                inline_mods: Vec::new(),
                per_import: Vec::new(),
            };
        };
        let has_glob = file.imports.iter().any(|imp| imp.is_glob);
        let inline_mods: Vec<Span> = file
            .mod_decls
            .iter()
            .filter(|decl| decl.inline)
            .map(|decl| decl.span)
            .collect();
        let functions = callable_spans(index, file_id);
        let mut min_fn_start = u32::MAX;
        let mut max_fn_end = 0_u32;
        for span in &functions {
            min_fn_start = min_fn_start.min(span.start_byte);
            max_fn_end = max_fn_end.max(span.end_byte);
        }
        let per_import: Vec<(Option<Span>, Option<Span>)> = file
            .imports
            .iter()
            .map(|import| {
                if records_call_site(import) {
                    return (None, None);
                }
                let imp_mod = if inline_mods.is_empty() {
                    None
                } else {
                    innermost(&inline_mods, import.span)
                };
                let imp_fn = if functions.is_empty()
                    || import.span.start_byte < min_fn_start
                    || import.span.end_byte > max_fn_end
                {
                    None
                } else {
                    innermost(&functions, import.span)
                };
                (imp_mod, imp_fn)
            })
            .collect();
        Self {
            has_glob,
            inline_mods,
            per_import,
        }
    }

    /// The innermost inline module holding `at`, `None` at the file's top level.
    fn inline_mod_at(&self, at: Span) -> Option<Span> {
        if self.inline_mods.is_empty() {
            return None;
        }
        innermost(&self.inline_mods, at)
    }

    /// Whether `import` at `import_idx` binds names at `at` in O(1) for top-level imports.
    fn import_binds_at(&self, import_idx: usize, import: &Import, at: Span) -> bool {
        if records_call_site(import) {
            return true;
        }
        let (imp_mod, imp_fn) = self
            .per_import
            .get(import_idx)
            .copied()
            .unwrap_or((None, None));
        if let Some(module) = imp_mod
            && self.inline_mod_at(at) != Some(module)
        {
            return false;
        }
        imp_fn.is_none_or(|scope| span_holds(scope, at) && import.span.start_byte < at.start_byte)
    }
}

/// Runs `visit` with the cached [`FileImportScopes`] for `file_id` (built at most once per
/// `(worker_thread, file_id)` when `lookup_memo_epoch != 0`).
fn with_file_import_scopes<R>(
    index: &Workspace,
    file_id: FileId,
    visit: impl FnOnce(&FileImportScopes) -> R,
) -> R {
    let epoch = index.lookup_memo_epoch;
    if dep::is_recording() {
        dep::record_u32(TableTag::File, file_id.0);
        dep::record_u32(TableTag::CallablesByFile, file_id.0);
    }
    if epoch == 0 {
        let scopes = FileImportScopes::of(index, file_id);
        return visit(&scopes);
    }
    IMPORT_SCOPES_MEMO.with_borrow_mut(|memo| {
        if memo.epoch != epoch {
            memo.epoch = epoch;
            memo.by_file.clear();
        }
        let idx = file_id.idx();
        if memo.by_file.len() <= idx {
            memo.by_file.resize_with(idx.saturating_add(1), || None);
        }
        let slot = memo
            .by_file
            .get_mut(idx)
            .map(|entry| entry.get_or_insert_with(|| FileImportScopes::of(index, file_id)));
        if let Some(scopes) = slot {
            visit(scopes)
        } else {
            let scopes = FileImportScopes::of(index, file_id);
            visit(&scopes)
        }
    })
}

/// The smallest of `spans` holding `at`.
fn innermost(spans: &[Span], at: Span) -> Option<Span> {
    spans
        .iter()
        .copied()
        .filter(|span| span_holds(*span, at))
        .min_by_key(|span| span.end_byte.saturating_sub(span.start_byte))
}

/// The workspace trait whose `method` a Rust fn item `name` calls at `at` in `file_id`: the one
/// trait in scope there that declares `method` and has a blanket impl over a bare type
/// parameter (`src/internal.rs` `impl<I, O, E, F> Parser<I> for F where F: FnMut(I) ->
/// IResult<I, O, E>`). A method called on a fn item (`be_u8.map(..)`,
/// `src/number/complete.rs`) compiles only through a trait in scope that the fn item's type
/// implements, and a workspace trait reaches that type only through a blanket impl. `None`
/// unless `name` is no binding but a workspace free function in scope at `at`, and exactly one
/// such trait is in scope.
pub(crate) fn fn_item_trait(
    index: &Workspace,
    (file_id, enclosing, at): (FileId, Option<CallableId>, Span),
    name: &str,
    method: &str,
) -> Option<(String, TypeId)> {
    let _: &[CallableId] = index.callables_named(method)?;
    if name.is_empty()
        || !name.chars().all(|ch| ch == '_' || ch.is_alphanumeric())
        || find_binding_in_scope(index, file_id, enclosing, at, name).is_some()
    {
        return None;
    }
    let file = index.files.get(file_id.idx())?;
    let is_fn_item = declares_free_fn(index, file_id, (file_id, at), name)
        || with_file_import_scopes(index, file_id, |scopes| {
            file.imports.iter().enumerate().any(|(import_idx, import)| {
                if !import.is_glob && import_local_name(import) != name {
                    return false;
                }
                if !scopes.import_binds_at(import_idx, import, at) {
                    return false;
                }
                let ImportTarget::File(target) = index.import_target(file_id, import_idx) else {
                    return false;
                };
                if import.is_glob {
                    return declares_free_fn(index, target, (file_id, at), name);
                }
                let symbol = import
                    .symbol
                    .as_deref()
                    .unwrap_or_else(|| import.path.rsplit("::").next().unwrap_or(name));
                declares_free_fn(index, target, (file_id, at), symbol)
            })
        });
    if !is_fn_item {
        return None;
    }
    // The traits in scope: declared in the file, globbed from a workspace module, or imported
    // by name.
    let mut traits: FxHashSet<TypeId> = interfaces_in(index, file_id).collect();
    with_file_import_scopes(index, file_id, |scopes| {
        for (import_idx, import) in file.imports.iter().enumerate() {
            if !scopes.import_binds_at(import_idx, import, at) {
                continue;
            }
            let target = match index.import_target(file_id, import_idx) {
                ImportTarget::File(target_file) => Some(target_file),
                ImportTarget::Dir(_) | ImportTarget::External => None,
            };
            match (import.is_glob, target) {
                (true, Some(target_file)) => traits.extend(interfaces_in(index, target_file)),
                (false, Some(_)) => {
                    if let TypeLookup::Found(ids) =
                        index.lookup_type(file_id, import_local_name(import))
                    {
                        traits.extend(ids.into_iter().filter(|id| {
                            index
                                .types
                                .get(id.idx())
                                .is_some_and(|ty| ty.kind == TypeKind::Interface)
                        }));
                    }
                }
                (_, None) => {}
            }
        }
    });
    let mut blanket = traits
        .into_iter()
        .filter(|id| blanket_trait_declares(index, *id, method));
    let found = blanket.next()?;
    if blanket.next().is_some() {
        return None;
    }
    let ty = index.types.get(found.idx())?;
    Some((normalize_type_name(&ty.name).to_owned(), found))
}

/// Whether `target` declares a free function `name` at module level (or, in the call's own
/// file `from`, in a function holding `at`).
fn declares_free_fn(
    index: &Workspace,
    target: FileId,
    (from, at): (FileId, Span),
    name: &str,
) -> bool {
    let holds = |outer: Span, inner: Span| {
        outer.start_byte <= inner.start_byte && inner.end_byte <= outer.end_byte
    };
    let mut spans: Option<Vec<Span>> = None;
    index
        .file_callables_named(target, name)
        .iter()
        .filter_map(|cid| index.callables.get(cid.idx()))
        .any(|callable| {
            callable.owner_type.is_none()
                && callable.kind == CallableKind::Function
                && spans
                    .get_or_insert_with(|| callable_spans(index, target))
                    .iter()
                    .filter(|outer| **outer != callable.span && holds(**outer, callable.span))
                    .all(|outer| target == from && holds(*outer, at))
        })
}

/// The traits (interfaces) declared in `file_id`.
fn interfaces_in(index: &Workspace, file_id: FileId) -> impl Iterator<Item = TypeId> + '_ {
    index.types_in_file(file_id).iter().copied().filter(|id| {
        index
            .types
            .get(id.idx())
            .is_some_and(|ty| ty.kind == TypeKind::Interface)
    })
}

/// Resolves `call` through a workspace trait in scope at `call.span` that has an unconstrained
/// blanket implementation (`impl<T> Trait for T {}`) and declares `call.callee`.
///
/// Only emits when **exactly one** in-scope unconstrained blanket trait declares a compatible
/// method named `call.callee`, preserving high precision.
fn emit_unconstrained_blanket_method_call(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    out: &mut ResolutionOutput,
) -> bool {
    dep::record_global(TableTag::UnconstrainedBlanketTraits);
    if index.unconstrained_blanket_traits.is_empty() {
        return false;
    }
    emit_in_scope_blanket_trait_method(
        index,
        registry,
        caller_id,
        call,
        |id| index.has_unconstrained_blanket(id),
        out,
    )
}

/// Shared worker for unconstrained (`impl<T> Tr for T`) and stdlib-bounded
/// (`impl<T: Iterator> Tr for T`) blanket trait method calls: collects workspace traits in
/// scope at `call.span`, filters by `allow_trait`, and emits only when **exactly one**
/// matching trait declares a compatible method named `call.callee`.
fn emit_in_scope_blanket_trait_method(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    allow_trait: impl Fn(TypeId) -> bool,
    out: &mut ResolutionOutput,
) -> bool {
    let Some(file) = index.files.get(call.file_id.idx()) else {
        return false;
    };
    if file.language_id != "rust" {
        return false;
    }
    if index.callables_named(&call.callee).is_none() {
        return false;
    }
    let mut traits: BTreeSet<TypeId> = interfaces_in(index, call.file_id)
        .filter(|id| allow_trait(*id))
        .collect();
    with_file_import_scopes(index, call.file_id, |scopes| {
        for (import_idx, import) in file
            .imports
            .iter()
            .enumerate()
            .filter(|&(import_idx, import)| scopes.import_binds_at(import_idx, import, call.span))
        {
            match (
                import.is_glob,
                index.import_target(call.file_id, import_idx),
            ) {
                (true, ImportTarget::File(target)) => {
                    traits.extend(interfaces_in(index, target).filter(|id| allow_trait(*id)));
                    // Also follow one level of re-exported traits in the globbed module.
                    if let Some(target_file) = index.files.get(target.idx()) {
                        for (sub_idx, sub_imp) in target_file.imports.iter().enumerate() {
                            if !sub_imp.is_glob
                                && index.import_visible(call.file_id, target, sub_idx)
                            {
                                let local = import_local_name(sub_imp);
                                if let TypeLookup::Found(ids) = index.lookup_type(target, local) {
                                    traits.extend(ids.into_iter().filter(|id| allow_trait(*id)));
                                }
                            }
                        }
                    }
                }
                (false, _) => {
                    let local_name = import_local_name(import);
                    if let TypeLookup::Found(ids) = index.lookup_type(call.file_id, local_name) {
                        traits.extend(ids.into_iter().filter(|id| allow_trait(*id)));
                    } else {
                        // Cross-crate workspace trait import (`use other_crate::MyTrait;`):
                        // `lookup_type` returns `External` for types defined in another crate,
                        // so match by imported symbol name against `types_by_name` filtered by
                        // `allow_trait`.
                        let sym_name = import.symbol.as_deref().unwrap_or(local_name);
                        if let Some(ids) = index.types_named(sym_name) {
                            for &id in ids {
                                if allow_trait(id)
                                    && index.types.get(id.idx()).is_some_and(|ty| {
                                        ty.kind == TypeKind::Interface
                                            && index.files.get(ty.file_id.idx()).is_some_and(
                                                |ty_file| ty_file.language_id == "rust",
                                            )
                                    })
                                {
                                    let _: bool = traits.insert(id);
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    });
    let mut matched: Option<(TypeId, Vec<CallableId>)> = None;
    for trait_id in traits {
        let MethodLookup::Found(found) = index.find_type_methods(&[trait_id], &call.callee, 0)
        else {
            continue;
        };
        let compatible = prefer_compatible_overloads(index, registry, &[trait_id], call, found);
        let direct = prefer_trait_members(index, compatible);
        if direct.is_empty() {
            continue;
        }
        if matched.is_some() {
            return false;
        }
        matched = Some((trait_id, direct));
    }
    let Some((trait_id, direct)) = matched else {
        return false;
    };
    emit_overload_set(index, registry, caller_id, call, &[trait_id], &direct, out);
    true
}

/// Whether trait `id` declares `method` in its body and has a blanket impl (a method it owns
/// outside its body, `impl<F: ..> Parser for F`).
fn blanket_trait_declares(index: &Workspace, id: TypeId, method: &str) -> bool {
    let Some(ty) = index.types.get(id.idx()) else {
        return false;
    };
    let declares_method = index
        .owner_methods_named(&ty.name, method)
        .into_iter()
        .flatten()
        .filter_map(|cid| index.callables.get(cid.idx()))
        .any(|callable| in_owner_body(index, callable));
    declares_method
        && index
            .methods_of_type
            .get(id.idx())
            .into_iter()
            .flatten()
            .filter_map(|&method_sym| index.type_methods.get(&(id, method_sym)))
            .flatten()
            .filter_map(|cid| index.callables.get(cid.idx()))
            .any(|callable| {
                callable.has_body
                    && callable.owner_type.as_deref() == Some(ty.name.as_str())
                    && !in_owner_body(index, callable)
                    && owner_type_ids(index, callable.file_id, &ty.name).contains(&id)
            })
}

/// Whether a Rust path is rooted at the current crate (`crate::x`, `self::x`, `super::x`),
/// which never names an external crate.
fn is_crate_relative_path(path: &str) -> bool {
    matches!(path.split("::").next(), Some("crate" | "self" | "super"))
}

/// A bare call of a name a function-local import binds (`def get_pager(): from .impl import
/// get_pager; return get_pager()`, `termui.py`): the import shadows the file's
/// same-named `def` in that body. The adapter records imports per file, so one binds here only
/// when it sits in the caller's own body (not a nested function's) before the call. Imports
/// of the name to different targets (one per branch) make each edge possible
/// (`AlternativeDefinition`). Returns `false` when no such import binds the callee; once one
/// does, the call never falls back to the file's `def`.
#[expect(
    clippy::too_many_lines,
    reason = "collects in-scope function-local imports and dispatches each resolved target"
)]
fn emit_function_local_import_call(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    out: &mut ResolutionOutput,
) -> bool {
    let Some(first_idx) = index.find_import(call.file_id, &call.callee) else {
        return false;
    };
    let (Some(caller), Some(file)) = (
        index.callables.get(caller_id.idx()),
        index.files.get(call.file_id.idx()),
    ) else {
        return false;
    };
    let body = caller.span;
    let holds = |outer: Span, inner: Span| {
        outer.start_byte <= inner.start_byte && inner.end_byte <= outer.end_byte
    };
    // A function nested in the caller, whose body an import there belongs to (computed lazily).
    let mut nested: Option<Vec<Span>> = None;
    let mut targets: Vec<(usize, &str, &str)> = Vec::new();
    for (offset, import) in file
        .imports
        .get(first_idx..)
        .unwrap_or_default()
        .iter()
        .enumerate()
    {
        let Some(symbol) = import.symbol.as_deref() else {
            continue;
        };
        if import.is_glob
            || records_call_site(import)
            || import.alias.as_deref().unwrap_or(symbol) != call.callee
            || !holds(body, import.span)
            || import.span.start_byte >= call.span.start_byte
        {
            continue;
        }
        let inner_spans = nested.get_or_insert_with(|| {
            index
                .callables_by_file
                .get(call.file_id.idx())
                .into_iter()
                .flatten()
                .filter_map(|cid| index.callables.get(cid.idx()))
                .map(|callable| callable.span)
                .filter(|span| *span != body && holds(body, *span))
                .collect()
        });
        if inner_spans.iter().any(|inner| holds(*inner, import.span)) {
            continue;
        }
        if !targets
            .iter()
            .any(|(_, path, bound)| *path == import.path && *bound == symbol)
        {
            targets.push((
                first_idx.saturating_add(offset),
                import.path.as_str(),
                symbol,
            ));
        }
    }
    if targets.is_empty() {
        return false;
    }
    let start = out.edges.len();
    let externals = out.externals.len();
    for (import_idx, _, symbol) in &targets {
        match match_import_at_with_symbol(
            index,
            registry,
            call.file_id,
            *import_idx,
            &call.callee,
            0,
        ) {
            Some((ResolvedType::External { is_stdlib, origin }, _)) => push_external(
                index,
                call,
                caller_id,
                is_stdlib,
                &origin,
                &call.callee,
                out,
            ),
            Some((ResolvedType::Package(dir), resolved_symbol)) => {
                let effective = resolved_symbol.as_deref().unwrap_or(symbol);
                _ = emit_package_call(index, caller_id, &dir, effective, call.span.start_line, out);
            }
            Some((ResolvedType::Internal(inner), _)) => {
                emit_construction(index, caller_id, call, &inner.ids, out);
            }
            Some((
                ResolvedType::Union(_)
                | ResolvedType::Builtin
                | ResolvedType::InterfaceLiteral(_)
                | ResolvedType::Unknown,
                _,
            ))
            | None => {}
        }
    }
    if targets.len() > 1 {
        for edge in out.edges.get_mut(start..).into_iter().flatten() {
            edge.possible = edge
                .possible
                .or(Some(PossibleReason::AlternativeDefinition));
        }
    }
    if out.edges.len() == start && out.externals.len() == externals {
        push_unresolved(index, call, "unresolved function-local import call", out);
    }
    true
}

/// A bare call of a name imported from a module that both defines it and binds it to
/// another function at module level (`if old: f = g` / `else: def f(...)`): the call
/// possibly runs the definition and possibly the bound function. Returns `false` unless
/// the module has both.
fn emit_alias_or_def(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    out: &mut ResolutionOutput,
) -> bool {
    // A binding of the name in the calling file shadows the import.
    if index
        .file_bindings_named(call.file_id, &call.callee)
        .next()
        .is_some()
    {
        return false;
    }
    let BareImport::At(import_idx) = bare_call_import(index, call) else {
        return false;
    };
    // `from m import f as g; g()` calls `f`.
    let Some(symbol) = index
        .files
        .get(call.file_id.idx())
        .and_then(|file| file.imports.get(import_idx))
        .and_then(|import| import.symbol.as_deref())
    else {
        return false;
    };
    let ImportTarget::File(target) = index.import_target(call.file_id, import_idx) else {
        return false;
    };
    let Some(alias) = index
        .file_bindings_named(target, symbol)
        .find_map(|binding| {
            if let BindingSource::FunctionValue { target: bound }
            | BindingSource::Alias { target: bound } = &binding.source
                && binding.enclosing_callable.is_none()
                && bound != symbol
            {
                Some(bound.as_str())
            } else {
                None
            }
        })
    else {
        return false;
    };
    if index.files.get(target.idx()).is_none() {
        return false;
    }
    let module_function = |name: &str| -> Vec<CallableId> {
        index
            .file_callables_named(target, name)
            .iter()
            .copied()
            .filter(|cid| {
                index
                    .callables
                    .get(cid.idx())
                    .is_some_and(|callable| callable.owner_type.is_none())
            })
            .collect()
    };
    let defs = module_function(symbol);
    if defs.is_empty() {
        return false;
    }
    let bound = module_function(alias);
    for to in defs.into_iter().chain(bound.iter().copied()) {
        out.edges.push(ResolvedEdge {
            from: caller_id,
            to,
            dispatch: DispatchKind::Direct,
            line: call.span.start_line,
            possible: Some(PossibleReason::AlternativeDefinition),
        });
    }
    if bound.is_empty()
        && let Some(ResolvedType::External { is_stdlib, origin }) =
            match_file_import(index, registry, target, alias)
    {
        push_external(index, call, caller_id, is_stdlib, &origin, alias, out);
    }
    true
}

/// Returns `true` if `name` is bound in scope to a function type (`func(...)` or an alias to one).
fn is_callable_typed_binding(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    enclosing_callable: Option<CallableId>,
    call_span: Span,
    name: &str,
    scoped_binding: Option<&IndexedBinding>,
) -> bool {
    let Some(binding) = scoped_binding else {
        return false;
    };
    if let BindingSource::ExplicitType { type_name } = &binding.source
        && is_function_type_str(index, type_name)
    {
        return true;
    }
    resolve_expr_type(
        index,
        registry,
        file_id,
        enclosing_callable,
        call_span,
        name,
        0,
    ) == ResolvedType::Builtin
}

/// Returns `true` if `type_name` is a function type (`func(...)` / `fn(...)`) or a type alias to one.
fn is_function_type_str(index: &Workspace, type_name: &str) -> bool {
    let trimmed = type_name.trim();
    if trimmed.starts_with("func(") || trimmed.starts_with("fn(") {
        return true;
    }
    let norm = normalize_type_name(trimmed);
    if let Some(type_ids) = index.types_named(norm) {
        for type_id in type_ids {
            if let Some(decl) = index.types.get(type_id.idx())
                && decl
                    .alias_target
                    .as_deref()
                    .is_some_and(|target| target.trim().starts_with("func("))
            {
                return true;
            }
        }
    }
    false
}

/// Emits edges to callables named `callee` in `dir`, returning `true` if any matched.
/// When `dir` is a re-exporting file (e.g. TS barrel `index.ts` with `export * from "./api.js"`),
/// follows glob re-exports transitively up to 4 hops.
fn emit_package_call(
    index: &Workspace,
    caller_id: CallableId,
    dir: &str,
    callee: &str,
    line: u32,
    out: &mut ResolutionOutput,
) -> bool {
    emit_package_call_depth(index, caller_id, dir, callee, line, 0, out)
}

/// Recursive helper for [`emit_package_call`], bounded by `depth`.
#[expect(
    clippy::too_many_lines,
    reason = "resolves direct callables, cfg-gated re-export alternatives, and module aliases"
)]
fn emit_package_call_depth(
    index: &Workspace,
    caller_id: CallableId,
    dir: &str,
    callee: &str,
    line: u32,
    depth: u8,
    out: &mut ResolutionOutput,
) -> bool {
    let start_edge_idx = out.edges.len();
    let mut matched = false;
    for cid in index.scope_callables_named(dir, callee) {
        if let Some(callable) = index.callables.get(cid.idx())
            && callable.owner_type.is_none()
        {
            out.edges.push(ResolvedEdge {
                from: caller_id,
                to: cid,
                dispatch: DispatchKind::Direct,
                line,
                possible: None,
            });
            matched = true;
        }
    }
    if depth >= 4 {
        return matched;
    }
    let Some(scope_file) = index.file_by_path(dir) else {
        return matched;
    };
    let Some(file) = index.files.get(scope_file.idx()) else {
        return matched;
    };
    if matched {
        // In Rust, a module may define a `#[cfg(...)]`-gated free function alongside a
        // mutually-exclusive `#[cfg(not(...))] pub use ...::callee;` re-export. Follow any
        // explicit non-glob re-export too and mark all alternatives as `AlternativeDefinition`.
        if file.language_id == "rust" {
            let mut any_reexport = false;
            for (import_idx, import) in file.imports.iter().enumerate() {
                if import.is_glob || import.is_private {
                    continue;
                }
                if import.alias.as_deref().or(import.symbol.as_deref()) != Some(callee) {
                    continue;
                }
                let target_name = import.symbol.as_deref().unwrap_or(callee);
                if let ImportTarget::File(target_id) = index.import_target(scope_file, import_idx)
                    && target_id != scope_file
                    && let Some(target_file) = index.files.get(target_id.idx())
                {
                    any_reexport |= emit_package_call_depth(
                        index,
                        caller_id,
                        &target_file.rel_path,
                        target_name,
                        line,
                        depth.saturating_add(1),
                        out,
                    );
                }
            }
            if any_reexport {
                for edge in out.edges.get_mut(start_edge_idx..).unwrap_or_default() {
                    edge.possible = Some(PossibleReason::AlternativeDefinition);
                }
            }
        }
        return true;
    }
    for binding in index.file_bindings_named(scope_file, callee) {
        if binding.enclosing_callable.is_none()
            && let BindingSource::FunctionValue { target } = &binding.source
            && target != callee
            && emit_package_call_depth(
                index,
                caller_id,
                dir,
                target,
                line,
                depth.saturating_add(1),
                out,
            )
        {
            matched = true;
        }
    }
    if matched {
        return true;
    }
    for (import_idx, import) in file.imports.iter().enumerate() {
        let reexport_name = if import.is_glob {
            Some(callee)
        } else if import.alias.as_deref().or(import.symbol.as_deref()) == Some(callee) {
            import.symbol.as_deref().or(Some(callee))
        } else {
            None
        };
        let Some(target_name) = reexport_name else {
            continue;
        };
        if let ImportTarget::File(target_id) = index.import_target(scope_file, import_idx)
            && target_id != scope_file
            && let Some(target_file) = index.files.get(target_id.idx())
            && emit_package_call_depth(
                index,
                caller_id,
                &target_file.rel_path,
                target_name,
                line,
                depth.saturating_add(1),
                out,
            )
        {
            matched = true;
        }
    }
    matched
}

/// Emits edges to free functions named `callee` declared in `file_id`, returning `true` if any.
/// When the same file also imports `callee` (e.g. `if WIN: from ._winconsole import f / else: def f`
/// in `_compat.py`), both alternatives are emitted as `AlternativeDefinition`.
fn emit_file_or_alt_import(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    out: &mut ResolutionOutput,
) -> bool {
    let before = out.edges.len();
    if !emit_file_call(
        index,
        caller_id,
        call.file_id,
        &call.callee,
        call.span.start_line,
        out,
    ) {
        return false;
    }
    if matches!(bare_call_import(index, call), BareImport::At(_)) {
        let mut imported = ResolutionOutput::default();
        if resolve_bare_import(index, registry, caller_id, call, &mut imported) {
            if let Some(local_edges) = out.edges.get_mut(before..) {
                for edge in local_edges {
                    edge.possible = edge
                        .possible
                        .or(Some(PossibleReason::AlternativeDefinition));
                }
            }
            for mut edge in imported.edges {
                edge.possible = edge
                    .possible
                    .or(Some(PossibleReason::AlternativeDefinition));
                out.edges.push(edge);
            }
            for mut ext in imported.externals {
                ext.possible = ext.possible.or(Some(PossibleReason::AlternativeDefinition));
                out.externals.push(ext);
            }
        }
    }
    true
}

/// Emits edges to free functions named `callee` declared in `file_id`, returning `true` if any.
fn emit_file_call(
    index: &Workspace,
    caller_id: CallableId,
    file_id: FileId,
    callee: &str,
    line: u32,
    out: &mut ResolutionOutput,
) -> bool {
    let mut matched = false;
    for &cid in index.file_callables_named(file_id, callee) {
        if let Some(callable) = index.callables.get(cid.idx())
            && callable.owner_type.is_none()
        {
            out.edges.push(ResolvedEdge {
                from: caller_id,
                to: cid,
                dispatch: DispatchKind::Direct,
                line,
                possible: None,
            });
            matched = true;
        }
    }
    matched
}

/// Matches a bare callee in its scope tiers: the same file, the same package directory, then
/// (for languages that search includes) the transitively included files.
fn emit_scoped_bare_call(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    file_id: FileId,
    callee: &str,
    line: u32,
    out: &mut ResolutionOutput,
) -> bool {
    let Some(file) = index.files.get(file_id.idx()) else {
        return false;
    };
    if emit_file_call(index, caller_id, file_id, callee, line, out) {
        return true;
    }
    let adapter = registry.by_id(file.language_id);
    let first = out.edges.len();
    let matched = adapter.is_none_or(Adapter::bare_call_dir_fallback)
        && emit_package_call(index, caller_id, &file.dir_path, callee, line, out)
        || adapter.is_some_and(Adapter::bare_calls_search_imported_files)
            && emit_included_file_call(index, caller_id, file_id, callee, line, out);
    // A bare call that never leaves its package (Go: no global fallback) is scoped by its
    // directory. Elsewhere a sibling or included file's function is a guess, certain only
    // when it is the one function of that name the call can link to.
    if matched && adapter.is_none_or(Adapter::bare_call_global_fallback) {
        let sole = sole_linkable_function(index, adapter, file, callee);
        let edges = out.edges.get_mut(first..).unwrap_or_default();
        let certain = matches!(edges, [edge] if Some(edge.to) == sole);
        if !certain {
            for edge in edges {
                edge.possible = Some(PossibleReason::FallbackNameMatch);
            }
        }
    }
    matched
}

/// The one free function named `callee` a bare call in `file` can link to, if exactly one:
/// in a language with file modules (Swift targets), the module's own functions (overloads
/// included), which shadow every other module's; else (C/C++ external linkage) every
/// definition of the caller's language, workspace-wide, but file-local (`static`) ones of
/// other files.
fn sole_linkable_function(
    index: &Workspace,
    adapter: Option<&dyn Adapter>,
    file: &IndexedFile,
    callee: &str,
) -> Option<CallableId> {
    let in_modules = adapter.is_some_and(|lang| lang.file_module(&file.rel_path).is_some());
    let mut pool = index
        .callables_named(callee)
        .into_iter()
        .flatten()
        .copied()
        .filter(|cid| {
            index.callables.get(cid.idx()).is_some_and(|callable| {
                let target = index.files.get(callable.file_id.idx());
                callable.kind == CallableKind::Function
                    && callable.owner_type.is_none()
                    && (in_modules || callable.has_body)
                    && callable.visible_from_module(index, file.id)
                    && target.is_some_and(|other| {
                        other.language_id == file.language_id
                            && (!in_modules || other.module == file.module)
                    })
            })
        });
    let sole = pool.next()?;
    pool.next().is_none().then_some(sole)
}

/// [`emit_scoped_bare_call`], else [`emit_global_unique_call`].
fn emit_same_package_or_global(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    file_id: FileId,
    callee: &str,
    line: u32,
    out: &mut ResolutionOutput,
) -> bool {
    emit_scoped_bare_call(index, registry, caller_id, file_id, callee, line, out)
        || emit_global_unique_call(index, registry, caller_id, file_id, callee, line, out)
}

/// Global-unique fallback, after every scope tier missed: the only free function of that name
/// in the caller's language, else (C calling Zig/Rust `export fn`) the only one in any
/// language. Methods never match. Nothing in scope names the target, so the edge is possible
/// (`fallback-name-match`).
fn emit_global_unique_call(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    file_id: FileId,
    callee: &str,
    line: u32,
    out: &mut ResolutionOutput,
) -> bool {
    let Some(file) = index.files.get(file_id.idx()) else {
        return false;
    };
    let adapter = registry.by_id(file.language_id);
    let mut same_lang_count = 0_u8;
    let mut same_lang_target = None;
    let mut any_lang_count = 0_u8;
    let mut any_lang_target = None;
    for cid in index.callables_named(callee).into_iter().flatten() {
        let Some(callable) = index.callables.get(cid.idx()) else {
            continue;
        };
        if callable.kind != CallableKind::Function || !callable.visible_from_module(index, file_id)
        {
            continue;
        }
        let Some(target) = index.files.get(callable.file_id.idx()) else {
            continue;
        };
        if any_lang_count == 0 {
            any_lang_target = Some(*cid);
        }
        any_lang_count = any_lang_count.saturating_add(1);
        if target.language_id == file.language_id {
            if same_lang_count == 0 {
                same_lang_target = Some(*cid);
            }
            same_lang_count = same_lang_count.saturating_add(1);
            if same_lang_count >= 2 {
                break;
            }
        }
    }
    let (pool_count, pool_target) = if same_lang_count > 0 {
        (same_lang_count, same_lang_target)
    } else {
        (any_lang_count, any_lang_target)
    };
    if adapter.is_none_or(Adapter::bare_call_global_fallback)
        && pool_count == 1
        && let Some(target) = pool_target
    {
        out.edges.push(ResolvedEdge {
            from: caller_id,
            to: target,
            dispatch: DispatchKind::Direct,
            line,
            possible: Some(PossibleReason::FallbackNameMatch),
        });
        return true;
    }
    if pool_count == 0
        && file.language_id == "swift"
        && file.rel_path.starts_with("Sources/")
        && let Some(target) = single_target_swift_function(index, callee)
    {
        out.edges.push(ResolvedEdge {
            from: caller_id,
            to: target,
            dispatch: DispatchKind::Direct,
            line,
            possible: None,
        });
        return true;
    }

    false
}

/// Resolves a unique `Visibility::Module` Swift free function under `Sources/` when its
/// subdirectory is never imported as a separate `SwiftPM` target (single-target `Sources/` layout).
fn single_target_swift_function(index: &Workspace, callee: &str) -> Option<CallableId> {
    let candidates: Vec<(CallableId, &str)> = index
        .callables_named(callee)?
        .iter()
        .filter_map(|cid| {
            let callable = index.callables.get(cid.idx())?;
            let target = index.files.get(callable.file_id.idx())?;
            (callable.kind == CallableKind::Function
                && callable.visibility == Visibility::Module
                && target.language_id == "swift"
                && target.rel_path.starts_with("Sources/"))
            .then_some((*cid, target.module.as_str()))
        })
        .collect();
    let [(target, module_name)] = candidates.as_slice() else {
        return None;
    };
    let short_mod = module_name.rsplit('/').next().unwrap_or(module_name);
    let imported_as_target = !index.swift_module_importers(short_mod).is_empty();
    (!imported_as_target).then_some(*target)
}

/// Searches files imported by `file_id` breadth-first (transitively, nearest level first) for
/// free functions named `callee`, returning `true` once a level matched.
fn emit_included_file_call(
    index: &Workspace,
    caller_id: CallableId,
    file_id: FileId,
    callee: &str,
    line: u32,
    out: &mut ResolutionOutput,
) -> bool {
    let mut seen: FxHashSet<FileId> = FxHashSet::default();
    let _: bool = seen.insert(file_id);
    let mut frontier: Vec<FileId> = vec![file_id];
    for _depth in 0..16_u8 {
        let mut next: Vec<FileId> = Vec::new();
        for current in frontier {
            let count = index
                .files
                .get(current.idx())
                .map_or(0, |file| file.imports.len());
            for import_idx in 0..count {
                if let ImportTarget::File(target) = index.import_target(current, import_idx)
                    && seen.insert(target)
                {
                    next.push(target);
                }
            }
        }
        let mut matched = false;
        for target in &next {
            matched |= emit_file_call(index, caller_id, *target, callee, line, out);
        }
        if matched {
            return true;
        }
        if next.is_empty() {
            return false;
        }
        frontier = next;
    }
    false
}

/// Records an external boundary hit.
/// Records `call`, which reaches `callee` of the external `origin`, as an external hit; or, when
/// `origin` is a relative import path (`.mod`, `./mod`), which names workspace code it did not
/// find, as unresolved.
fn push_external(
    index: &Workspace,
    call: &IndexedCall,
    caller_id: CallableId,
    is_stdlib: bool,
    origin: &str,
    callee: &str,
    out: &mut ResolutionOutput,
) {
    if origin.starts_with('.') {
        push_unresolved(
            index,
            call,
            "relative import not found in the workspace",
            out,
        );
        return;
    }
    let line = call.span.start_line;
    let kind = if is_stdlib {
        ExternalKind::Stdlib
    } else {
        ExternalKind::Dependency
    };
    let target = format!("{origin}.{callee}");
    let id = format!("ext::{target}");
    out.externals.push(ExternalHit {
        from: caller_id,
        id,
        kind,
        origin: origin.to_owned(),
        target,
        line,
        possible: None,
    });
}

/// Records an unresolved internal call diagnostic.
fn push_unresolved(
    index: &Workspace,
    call: &IndexedCall,
    reason: &str,
    out: &mut ResolutionOutput,
) {
    let file = index
        .files
        .get(call.file_id.idx())
        .map_or_else(String::new, |indexed| indexed.rel_path.clone());
    let expression = call.qualifier.as_deref().map_or_else(
        || format!("{}()", call.callee),
        |qual| format!("{qual}.{}()", call.callee),
    );
    out.unresolved.push(UnresolvedCall {
        file,
        line: call.span.start_line,
        expression,
        reason: reason.to_owned(),
    });
}
