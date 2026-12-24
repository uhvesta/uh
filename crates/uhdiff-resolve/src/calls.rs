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
use std::sync::OnceLock;
use std::thread;

use crate::deferred;
use crate::generated;
use crate::types::{
    LookupHint, ResolvedType, RootHints, array_chain_text, declared_type_text,
    find_binding_in_scope, find_external_or_generated_prefix, find_function_values_in_scope,
    for_each_bracket_arg, generated_value, global_value_name, imports_item_as, injected_definition,
    is_dynamic_builtin_literal, marks_path_qualifiers, match_file_import,
    match_import_at_with_symbol, names_imported_item, nested_in_owner, owner_field, owner_methods,
    resolve_contextual_arg_type, resolve_expr_type, resolve_path_or_expr_type,
    resolve_path_or_expr_type_with_hints, single_abstract_method, split_member_type_args,
    substituted_embedded_bases, trailing_call_open, with_caller_owner,
};
use uhdiff_hir::edge::{DispatchKind, ExternalKind, OpaqueChain, PossibleReason, UnresolvedCall};
use uhdiff_hir::fx::{FxHashMap, FxHashSet};
use uhdiff_hir::hir::{
    self, BindingSource, CallableKind, ContextualArg, GeneratedRole, Import, MethodSig, TypeKind,
    Visibility,
};
use uhdiff_hir::ids::{CallableId, FileId, TypeId};
use uhdiff_hir::intern::SymId;
use uhdiff_hir::language::{Adapter, Registry};
use uhdiff_hir::parse::treesitter::Span;
use uhdiff_index::dep::{self, DepKey, TableTag};
use uhdiff_index::{
    ImportTarget, IndexedBinding, IndexedCall, IndexedCallable, IndexedFile, IndexedType,
    MethodLookup, TypeBaseEntry, TypeLookup, Workspace, clean_type_path, generic_name,
    import_local_name, normalize_type_name, param_type_overrides, type_param_constraint,
    type_param_name,
};

/// Opaque external values: where the untyped receiver of a call came from. A child module (it
/// resolves through this module's private helpers) kept in a sibling file.
#[path = "calls_opaque.rs"]
mod opaque;

/// Pseudo-origin of the boundary a method a workspace type gets without declaring it runs at
/// (a trait default, a derive, a blanket impl): workspace code the HIR cannot list.
const PROVIDED_ORIGIN: &str = "provided";
/// Name prefix for bindings recording a module-level dispatch table's entries (`#fn_table:<name>`).
const FN_TABLE_PREFIX: &str = "#fn_table:";
/// Name prefix for bindings recording a lookup into a module-level dispatch table.
const FN_TABLE_READ_PREFIX: &str = "#fn_table_read:";
/// Name prefix for `@singledispatch.register` implementation bindings (`#dispatch:<base>`).
const DISPATCH_IMPL_PREFIX: &str = "#dispatch:";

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
    /// The stored function values being followed on this thread, outermost first: the file
    /// each is written in and what it names, as `qualifier.callee`.
    static FOLLOWED_VALUES: RefCell<Vec<(FileId, String)>> = const { RefCell::new(Vec::new()) };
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
    /// How the boundary is reached: [`DispatchKind::Direct`] for a call, and
    /// [`DispatchKind::FunctionRef`] where the external function is only named as a value
    /// (Java `String::valueOf`, `System.out::println`), as for a workspace target.
    pub dispatch: DispatchKind,
    /// Why the call only possibly crosses here (`None` = certain).
    pub possible: Option<PossibleReason>,
}
/// A callable's overrides, each paired with why the dispatch to it is only possible.
type Overrides = Vec<(CallableId, Option<PossibleReason>)>;

/// Package-level function-value bindings by name, as indices into [`Workspace::bindings`],
/// C-ABI exported free-function symbols, and lazily computed generated-service implementation links.
#[derive(Debug, Default)]
pub(crate) struct PackageValues<'idx> {
    /// Package-level function-value and field-access bindings keyed by binding name.
    bindings: FxHashMap<&'idx str, Vec<usize>>,
    /// Exported C-ABI symbol names (`#[export_name]` / `#[no_mangle]`) mapped to callables.
    c_abi_exports: FxHashMap<&'idx str, Vec<CallableId>>,
    /// Whether any type declaration in the workspace records `#dep:` annotated dependency fields.
    has_annotated_deps: bool,
    /// Generated service links computed on demand when a `GeneratedRole::ServerInterface` call
    /// is resolved.
    service_links: OnceLock<ServiceLinks>,
}

impl PackageValues<'_> {
    /// Whether no package-level function-value bindings were collected.
    fn is_empty(&self) -> bool {
        self.bindings.is_empty()
    }

    /// Binding indices recorded under `name`.
    fn get(&self, name: &str) -> Option<&Vec<usize>> {
        self.bindings.get(name)
    }

    /// Lazily computes and caches [`ServiceLinks`] for this resolution pass.
    fn service_links(&self, index: &Workspace, registry: &Registry) -> &ServiceLinks {
        self.service_links
            .get_or_init(|| compute_service_links(index, registry))
    }
}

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
    /// Call sites on a value external code produced, whose type is unknown
    /// ([`crate::opaque`]): one entry per site (`calls == 1`), neither an edge nor an
    /// unresolved call. The report groups them into chains.
    pub opaque: Vec<OpaqueChain>,
    /// Overrides the current call reaches below its receiver's static type. They join `edges`
    /// after the call's overload passes, and only if the inherited target they override kept
    /// its edge.
    narrowed: Vec<Narrowed>,
    /// Why call sites resolved so far were deliberately left without an edge, external or
    /// unresolved entry, one entry per such site ([`audit_call_outcomes`] reads it).
    suppressed: Vec<Suppression>,
}

/// Why a call site was deliberately left with no edge, external boundary or unresolved entry.
///
/// Every call site the index records must end in one of those outcomes or be counted under
/// one of these named reasons; [`audit_call_outcomes`] checks it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum Suppression {
    /// A method the language's adapter lists as builtin (`len`, `append`, `push`), called
    /// on a receiver positively typed as a builtin value.
    BuiltinOnBuiltinReceiver,
    /// A builtin-named method (`append`, `get`) on an untyped receiver, when no workspace
    /// callable of the call's language has that name: it cannot run workspace code.
    BuiltinNameNoWorkspaceMethod,
    /// A bare call of a language builtin function (`len()`, `print()`) that no workspace
    /// declaration or in-scope binding shadows.
    BuiltinFunction,
    /// An operator call the adapter records in case a workspace type overloads it (Rust
    /// `*x` as `#deref`), whose operand has no such implementation: the language's own.
    BuiltinOperator,
    /// A member read without a call (`obj.prop`) that reaches no property callable: a plain
    /// field read, not a call.
    FieldRead,
    /// A function named as a value without being called (`cb = pkg.F`) that resolves to no
    /// workspace callable: a variable, field or external value, not a call.
    NonFunctionReference,
    /// A call through a value bound to a closure or lambda literal: the literal's own calls
    /// are attributed to the callable it is written in. Also the `f.__call__()` recorded
    /// beside a bare `f()` whose local holds a function another call returns: the bare call
    /// reaches that function.
    LocalClosure,
    /// A construction of, or conversion to, a workspace type that declares no constructor
    /// (Go `Frame(pc)`, a C++ or Java implicit default constructor): no workspace code of
    /// its own runs.
    ImplicitConstructor,
}

impl Suppression {
    /// Every suppression reason, in declaration order.
    pub const ALL: [Self; 8] = [
        Self::BuiltinOnBuiltinReceiver,
        Self::BuiltinNameNoWorkspaceMethod,
        Self::BuiltinFunction,
        Self::BuiltinOperator,
        Self::FieldRead,
        Self::NonFunctionReference,
        Self::LocalClosure,
        Self::ImplicitConstructor,
    ];

    /// Stable `snake_case` name of the reason.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::BuiltinOnBuiltinReceiver => "builtin_on_builtin_receiver",
            Self::BuiltinNameNoWorkspaceMethod => "builtin_name_no_workspace_method",
            Self::BuiltinFunction => "builtin_function",
            Self::BuiltinOperator => "builtin_operator",
            Self::FieldRead => "field_read",
            Self::NonFunctionReference => "non_function_reference",
            Self::LocalClosure => "local_closure",
            Self::ImplicitConstructor => "implicit_constructor",
        }
    }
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
                ) || to.visible_from_file(from.file_id)
                    // A `static` function of a header is pasted into each file including it.
                    || index
                        .files
                        .get(to.file_id.idx())
                        .is_some_and(|file| is_header_path(&file.rel_path)))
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
    let package_values = collect_package_values(index);
    if include_global_passes {
        link_generated_services(index, registry, &mut out);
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
                        opaque: Vec::new(),
                        narrowed: Vec::new(),
                        suppressed: Vec::new(),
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
    for (_, mut part) in resolved {
        extra_edges = extra_edges.saturating_add(part.edges.len());
        extra_externals = extra_externals.saturating_add(part.externals.len());
        extra_unresolved = extra_unresolved.saturating_add(part.unresolved.len());
        out.opaque.append(&mut part.opaque);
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
    if package_values.has_annotated_deps {
        let mut dep_out = ResolutionOutput::default();
        for fidx in 0..index.files.len() {
            if let Ok(raw_id) = u32::try_from(fidx) {
                emit_file_annotated_deps(
                    index,
                    registry,
                    FileId(raw_id),
                    &package_values,
                    &mut dep_out,
                );
            }
        }
        dep_out.edges.retain(|edge| keep_resolved_edge(index, edge));
        merged_edges.extend(dep_out.edges);
    }
    out.edges = merged_edges;
    out.externals = merged_externals;
    out.unresolved = merged_unresolved;

    out
}

/// What [`audit_call_outcomes`] found: how every indexed call site ended.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct CallAudit {
    /// Call sites audited (every [`Workspace::calls`] entry).
    pub calls: usize,
    /// Sites that produced at least one workspace edge.
    pub with_edge: usize,
    /// Sites that produced no edge but at least one external boundary.
    pub with_external: usize,
    /// Sites on a value third-party code produced, whose type is unknown
    /// ([`ResolutionOutput::opaque`], kind `dependency`): no edge, boundary or unresolved entry.
    pub opaque_external: usize,
    /// Sites on a value standard-library code produced, whose type the adapter's table does
    /// not supply ([`ResolutionOutput::opaque`], kind `stdlib`).
    pub untyped_stdlib: usize,
    /// Up to [`CallAudit::SAMPLES`] opaque sites (`file:line expression <- head`).
    pub opaque_samples: Vec<String>,
    /// Sites that produced only unresolved entries, by reason.
    pub unresolved: BTreeMap<String, usize>,
    /// Up to [`CallAudit::SAMPLES`] sites (`file:line expression`) per unresolved reason.
    pub unresolved_samples: BTreeMap<String, Vec<String>>,
    /// Sites deliberately left without any outcome, by named reason.
    pub suppressed: BTreeMap<Suppression, usize>,
    /// Sites that produced nothing at all and were not counted under a reason: each breaks
    /// the "no call site vanishes" invariant (`file:line expression`).
    pub silent: Vec<String>,
}

impl CallAudit {
    /// How many sample sites [`Self::unresolved_samples`] keeps per reason.
    pub const SAMPLES: usize = 12;

    /// Sites that ended as an unresolved entry.
    #[must_use]
    pub fn unresolved_total(&self) -> usize {
        self.unresolved.values().sum()
    }

    /// Sites deliberately suppressed under a named reason.
    #[must_use]
    pub fn suppressed_total(&self) -> usize {
        self.suppressed.values().sum()
    }
}

/// Resolves every call site of `index` one at a time and accounts for its outcome.
///
/// The outcome is an edge, an external boundary, an opaque external chain step, an unresolved
/// entry, or a named [`Suppression`]. A site with none of these lands in
/// [`CallAudit::silent`]; the resolver's
/// contract is that there are none.
///
/// Diagnostic and test use only: it resolves serially and skips the global override and
/// generated-service passes, which add edges no call site owns.
#[must_use]
pub fn audit_call_outcomes(index: &Workspace, registry: &Registry) -> CallAudit {
    let package_values = collect_package_values(index);
    let mut audit = CallAudit::default();
    let mut part = ResolutionOutput::default();
    for call in &index.calls {
        part.edges.clear();
        part.externals.clear();
        part.unresolved.clear();
        part.opaque.clear();
        part.narrowed.clear();
        part.suppressed.clear();
        resolve_call(index, registry, call, &package_values, &mut part);
        audit.calls = audit.calls.saturating_add(1);
        if !part.edges.is_empty() {
            audit.with_edge = audit.with_edge.saturating_add(1);
        } else if !part.externals.is_empty() {
            audit.with_external = audit.with_external.saturating_add(1);
        } else if let Some(first) = part.opaque.first() {
            if first.kind == ExternalKind::Stdlib {
                audit.untyped_stdlib = audit.untyped_stdlib.saturating_add(1);
            } else {
                audit.opaque_external = audit.opaque_external.saturating_add(1);
            }
            if audit.opaque_samples.len() < CallAudit::SAMPLES {
                audit.opaque_samples.push(format!(
                    "{}:{} {} <- {}",
                    first.file, first.line, first.expression, first.head
                ));
            }
        } else if let Some(first) = part.unresolved.first() {
            let count = audit.unresolved.entry(first.reason.clone()).or_default();
            *count = count.saturating_add(1);
            let samples = audit
                .unresolved_samples
                .entry(first.reason.clone())
                .or_default();
            if samples.len() < CallAudit::SAMPLES {
                samples.push(format!(
                    "{}:{} {}",
                    first.file, first.line, first.expression
                ));
            }
        } else if let Some(reason) = part.suppressed.first() {
            let count = audit.suppressed.entry(*reason).or_default();
            *count = count.saturating_add(1);
        } else {
            let file = index
                .files
                .get(call.file_id.idx())
                .map_or("", |file| file.rel_path.as_str());
            let expression = call.qualifier.as_deref().map_or_else(
                || format!("{}()", call.callee),
                |qual| format!("{qual}.{}()", call.callee),
            );
            audit
                .silent
                .push(format!("{file}:{} {expression}", call.span.start_line));
        }
    }
    audit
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

/// Builds the package-level function-value and C-ABI export indices once per resolution pass.
fn collect_package_values(index: &Workspace) -> PackageValues<'_> {
    let mut bindings: FxHashMap<&str, Vec<usize>> = FxHashMap::default();
    for (at, binding) in index.bindings.iter().enumerate() {
        if binding.enclosing_callable.is_none()
            && matches!(
                binding.source,
                BindingSource::FunctionValue { target: _ } | BindingSource::FieldAccess { expr: _ }
            )
        {
            bindings.entry(binding.name.as_str()).or_default().push(at);
        }
    }
    let mut c_abi_exports: FxHashMap<&str, Vec<CallableId>> = FxHashMap::default();
    for (raw_idx, callable) in index.callables.iter().enumerate() {
        if callable.is_c_exported
            && callable.kind == CallableKind::Function
            && callable.owner_type.is_none()
            && let Ok(idx) = u32::try_from(raw_idx)
        {
            let symbol = callable.c_abi_export.as_deref().unwrap_or(&callable.name);
            c_abi_exports
                .entry(symbol)
                .or_default()
                .push(CallableId(idx));
        }
    }
    let has_annotated_deps = index.types.iter().any(|decl| {
        decl.fields.iter().any(|field| {
            field
                .name
                .as_deref()
                .is_some_and(|name| name.starts_with(hir::ANNOTATED_DEP_PREFIX))
        })
    });
    PackageValues {
        bindings,
        c_abi_exports,
        has_annotated_deps,
        service_links: OnceLock::new(),
    }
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
            opaque: Vec::new(),
            narrowed: Vec::new(),
            suppressed: Vec::new(),
        };
        for call in calls {
            resolve_call(index, registry, call, package_values, &mut part);
        }
        emit_file_annotated_deps(index, registry, file_id, package_values, &mut part);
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
    let generated_edges = compute_generated_service_edges(index, registry);
    let found = compute_all_overrides(index, registry);
    let override_edges = chain_override_edges(index, &found);
    assemble_resolution_output(index, recorded, &generated_edges, &override_edges)
}

/// Call sites per unit of parallel resolution work.
const RESOLVE_CHUNK: usize = 256;

/// Resolves one call site into `out`.
#[expect(
    clippy::too_many_lines,
    reason = "sequential dispatch over call site kinds, dunder suppression, and edge filtering"
)]
fn resolve_call(
    index: &Workspace,
    registry: &Registry,
    call: &IndexedCall,
    package_values: &PackageValues<'_>,
    out: &mut ResolutionOutput,
) {
    // Extractors attribute module-level code to an initializer callable
    // ([`uhdiff_hir::hir::Callable::is_initializer`]); a site that still has no caller is
    // reported, never dropped.
    let Some(caller_id) = call.enclosing_callable else {
        if !call.is_property_access && !call.function_reference {
            push_unresolved(index, call, "call outside any callable", out);
        } else if call.is_property_access {
            out.suppressed.push(Suppression::FieldRead);
        } else {
            out.suppressed.push(Suppression::NonFunctionReference);
        }
        return;
    };
    let edge_start = out.edges.len();
    let ext_start = out.externals.len();
    let unres_start = out.unresolved.len();
    let opaque_start = out.opaque.len();
    let supp_start = out.suppressed.len();
    if call.is_property_access {
        resolve_property_access(index, registry, caller_id, call, package_values, out);
    } else if returned_function_dunder_call(index, registry, caller_id, call, package_values) {
        out.suppressed.push(Suppression::LocalClosure);
    } else if call.function_reference {
        resolve_function_reference(index, registry, caller_id, call, package_values, out);
    } else {
        resolve_one(index, registry, caller_id, call, package_values, out);
        // One call, one report: the bare `f()` recorded beside this `f.__call__()` names it.
        if let Some(bare_site) = beside_bare_call_site(index, call) {
            let mut bare_out = ResolutionOutput::default();
            resolve_one(
                index,
                registry,
                caller_id,
                bare_site,
                package_values,
                &mut bare_out,
            );
            let bare_resolved = !bare_out.edges.is_empty()
                || !bare_out.externals.is_empty()
                || !bare_out.opaque.is_empty();
            if bare_resolved
                || (out.unresolved.len() > unres_start
                    && out.edges.len() == edge_start
                    && out.externals.len() == ext_start
                    && out.opaque.len() == opaque_start)
            {
                out.edges.truncate(edge_start);
                out.externals.truncate(ext_start);
                out.unresolved.truncate(unres_start);
                out.opaque.truncate(opaque_start);
                out.narrowed.clear();
                out.suppressed.push(Suppression::LocalClosure);
            }
        }
        // `with cm:` emits both `__enter__` and `__exit__` at the same span; when `__enter__`
        // already went unresolved for an untyped receiver, suppress the duplicate `__exit__`.
        if matches!(call.callee.as_str(), "__exit__" | "__aexit__")
            && out.unresolved.len() > unres_start
            && out.edges.len() == edge_start
            && out.externals.len() == ext_start
            && out.opaque.len() == opaque_start
            && out.unresolved.get(unres_start..).is_some_and(|added| {
                added.iter().all(|entry| {
                    entry.reason == UNKNOWN_RECEIVER_TYPE
                        || entry.reason == BUILTIN_NAME_UNTYPED_RECEIVER
                })
            })
            && let Some(enter_site) = beside_with_enter_site(index, call)
        {
            let mut enter_out = ResolutionOutput::default();
            resolve_one(
                index,
                registry,
                caller_id,
                enter_site,
                package_values,
                &mut enter_out,
            );
            if !enter_out.unresolved.is_empty()
                && enter_out.edges.is_empty()
                && enter_out.externals.is_empty()
                && enter_out.opaque.is_empty()
            {
                out.unresolved.truncate(unres_start);
                out.suppressed.push(Suppression::LocalClosure);
            }
        }
    }
    let found_edges = out.edges.len() > edge_start;
    // Every target is a dependency, kept or not: a visibility or platform change on it may
    // turn the call's outcome around.
    for edge in out.edges.get(edge_start..).into_iter().flatten() {
        dep::record_u32(TableTag::Callable, edge.to.0);
    }
    let mut dropped_initializer = false;
    retain_from(&mut out.edges, edge_start, |edge| {
        if !reaches_callable(index, call, edge.to) {
            dropped_initializer = true;
            return false;
        }
        keep_resolved_edge(index, edge)
    });
    if call.function_reference {
        // Naming a function is no call of it: the edge says so, at the reference's line.
        for edge in out.edges.get_mut(edge_start..).into_iter().flatten() {
            edge.dispatch = DispatchKind::FunctionRef;
        }
        // An external function named as a value is a reference to its boundary too.
        for hit in out.externals.get_mut(ext_start..).into_iter().flatten() {
            hit.dispatch = DispatchKind::FunctionRef;
        }
    }
    // A call on an opaque external value that still reached a workspace method (a
    // [`PossibleReason::ExternalPassthrough`] edge) or a boundary is that edge, not a chain
    // step; the step's entry stands only when nothing else of the call survived.
    if out.edges.len() > edge_start || out.externals.len() > ext_start {
        out.opaque.truncate(opaque_start);
        return;
    }
    if out.opaque.len() > opaque_start {
        // Passthrough candidates the overload filters all dropped leave the chain step.
        out.unresolved.truncate(unres_start);
        return;
    }
    if out.unresolved.len() > unres_start || out.suppressed.len() > supp_start {
        return;
    }
    if call.is_property_access {
        out.suppressed.push(Suppression::FieldRead);
    } else if call.function_reference {
        out.suppressed.push(Suppression::NonFunctionReference);
    } else if dropped_initializer {
        push_unresolved(
            index,
            call,
            "only a synthetic initializer has this name",
            out,
        );
    } else if found_edges {
        push_unresolved(
            index,
            call,
            "no candidate is visible from the caller or built for its platform",
            out,
        );
    } else {
        push_unresolved(index, call, "no resolution rule applies", out);
    }
}

/// The one workspace callable the call site `call` surely runs, as [`resolve_call`] settles
/// its overloads from the argument types. For the type layer, which reads the signature of
/// an overloaded generic method off it to infer the call's type arguments.
pub(crate) fn sole_certain_target(
    index: &Workspace,
    registry: &Registry,
    call: &IndexedCall,
) -> Option<CallableId> {
    let mut scratch = ResolutionOutput::default();
    let package_values = PackageValues::default();
    resolve_call(index, registry, call, &package_values, &mut scratch);
    let mut direct = scratch.edges.iter().filter(|edge| {
        matches!(
            edge.dispatch,
            DispatchKind::Direct | DispatchKind::NonVirtual
        )
    });
    let only = direct.next()?;
    (direct.next().is_none() && only.possible.is_none()).then_some(only.to)
}

/// Whether `call` may bind to `target`: the single place that keeps synthetic initializer
/// callables ([`uhdiff_hir::hir::Callable::is_initializer`]) from being reached by name. An
/// initializer only runs when the runtime runs it, so only a site the extractor marks as
/// running one ([`IndexedCall::runs_initializer`]) reaches it.
fn reaches_callable(index: &Workspace, call: &IndexedCall, target: CallableId) -> bool {
    call.runs_initializer || !is_initializer(index, target)
}

/// Whether `id` is a synthetic initializer callable, never a call, fallback, override or
/// dispatch target by name ([`reaches_callable`]).
fn is_initializer(index: &Workspace, id: CallableId) -> bool {
    index
        .callables
        .get(id.idx())
        .is_some_and(|callable| callable.is_initializer)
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
    let opaque_start = out.opaque.len();
    resolve_one(index, registry, caller_id, call, package_values, out);
    out.externals.truncate(ext_start);
    out.unresolved.truncate(unres_start);
    out.opaque.truncate(opaque_start);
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
    // A name the language's tooling injects (a pytest fixture requested by parameter name)
    // refers to the nearest definition its adapter lists, or to nothing in the workspace.
    if let Some(marker) = call.qualifier.as_deref()
        && call_adapter(index, registry, call).is_some_and(|adapter| {
            index.files.get(call.file_id.idx()).is_some_and(|file| {
                !adapter
                    .injected_definition_files(&file.rel_path, marker)
                    .is_empty()
            })
        })
    {
        if let Some(injected) = injected_definition(
            index,
            registry,
            call.file_id,
            (marker, &call.callee),
            Some(caller_id),
        ) {
            out.edges.push(ResolvedEdge {
                from: caller_id,
                to: injected.id,
                dispatch: DispatchKind::FunctionRef,
                line: call.span.start_line,
                possible: None,
            });
        }
        return;
    }
    let edge_start = out.edges.len();
    let ext_start = out.externals.len();
    let unres_start = out.unresolved.len();
    let opaque_start = out.opaque.len();
    let supp_start = out.suppressed.len();
    resolve_one(index, registry, caller_id, call, package_values, out);
    // A Java method reference (`System.out::println`) only ever names a method, never a
    // field, so the library method it names is kept like a call's.
    let names_only_methods = index
        .files
        .get(call.file_id.idx())
        .is_some_and(|file| file.language_id == "java");
    if !names_only_methods {
        out.externals.truncate(ext_start);
    }
    out.unresolved.truncate(unres_start);
    out.opaque.truncate(opaque_start);
    retain_from(&mut out.edges, edge_start, |edge| {
        edge.possible != Some(PossibleReason::FallbackNameMatch)
            && !index
                .callables
                .get(edge.to.idx())
                .is_some_and(|callable| callable.is_property)
    });
    // PY3-11: `@show.register def _(x)` emits a decorator ref on the line of `@show.register`;
    // when multiple same-named defs (`_`) in the file match, keep only the one whose
    // decorator-inclusive span holds `call.span`.
    disambiguate_same_file_span_refs(index, call, out, edge_start);
    // PY4-8: class passed/stored as a value (`cb = Serializer`, `Depends(Checker)`,
    // `Outer.Inner`) resolves to its constructor when no callable matched.
    if out.edges.len() == edge_start && out.suppressed.len() == supp_start {
        resolve_class_value_ref(index, registry, caller_id, call, out);
    }
}

/// Narrows `out.edges[edge_start..]` to the unique same-file callable whose span encloses
/// `call.span` when multiple same-named definitions in `call.file_id` matched.
fn disambiguate_same_file_span_refs(
    index: &Workspace,
    call: &IndexedCall,
    out: &mut ResolutionOutput,
    edge_start: usize,
) {
    let added = out.edges.len().saturating_sub(edge_start);
    if added <= 1 {
        return;
    }
    let matched = out.edges.get(edge_start..).map_or(0, |slice| {
        slice
            .iter()
            .filter(|edge| {
                index.callables.get(edge.to.idx()).is_some_and(|callable| {
                    callable.file_id == call.file_id && span_holds(callable.span, call.span)
                })
            })
            .count()
    });
    if matched > 0 && matched < added {
        retain_from(&mut out.edges, edge_start, |edge| {
            index.callables.get(edge.to.idx()).is_some_and(|callable| {
                callable.file_id == call.file_id && span_holds(callable.span, call.span)
            })
        });
        if out.edges.len().saturating_sub(edge_start) == 1
            && let Some(only) = out.edges.get_mut(edge_start)
        {
            only.possible = None;
        }
    }
}

/// Resolves a class-as-value function reference (`Handler`, `Outer.Inner`) to its constructors.
fn resolve_class_value_ref(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    out: &mut ResolutionOutput,
) {
    let ctor_ids = call.qualifier.as_deref().map_or_else(
        || {
            let scoped = nested_in_owner(index, Some(caller_id), &call.callee);
            owner_type_ids(
                index,
                call.file_id,
                scoped.as_deref().unwrap_or(&call.callee),
            )
        },
        |qual| {
            let combined = format!("{qual}.{}", call.callee);
            let direct = owner_type_ids(index, call.file_id, &combined);
            if !direct.is_empty() {
                return direct;
            }
            let ResolvedType::Internal(inner) = resolve_path_or_expr_type(
                index,
                registry,
                call.file_id,
                Some(caller_id),
                call.span,
                qual,
                false,
            ) else {
                return Vec::new();
            };
            let mut found = Vec::new();
            for tid in &inner.ids {
                let Some(decl) = index.types.get(tid.idx()) else {
                    continue;
                };
                found.extend(owner_type_ids(
                    index,
                    decl.file_id,
                    &format!("{}.{}", decl.name, call.callee),
                ));
                if found.is_empty() {
                    found.extend(owner_type_ids(
                        index,
                        decl.file_id,
                        &format!("{}~{}", decl.name, call.callee),
                    ));
                }
            }
            found
        },
    );
    if !ctor_ids.is_empty() {
        emit_construction(index, caller_id, call, &ctor_ids, out);
    }
}

/// Emits [`DispatchKind::FunctionRef`] edges for functions in `file_id` whose parameter types
/// reference type aliases carrying `#dep:` (`ANNOTATED_DEP_PREFIX`) marker fields (`Annotated[T,
/// Depends(fn)]`).
fn emit_file_annotated_deps(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    package_values: &PackageValues<'_>,
    out: &mut ResolutionOutput,
) {
    if !package_values.has_annotated_deps {
        return;
    }
    let Some(callables) = index.callables_by_file.get(file_id.idx()) else {
        return;
    };
    for &caller_id in callables {
        let Some(caller) = index.callables.get(caller_id.idx()) else {
            continue;
        };
        if !caller.has_body || caller.param_types.is_empty() {
            continue;
        }
        emit_callable_annotated_deps(
            index,
            registry,
            file_id,
            (caller_id, caller),
            package_values,
            out,
        );
    }
}

/// Resolves `#dep:` fields reachable across up to `MAX_ALIAS_HOPS` `TypeKind::Alias` steps from
/// `caller`'s parameter types and emits [`DispatchKind::FunctionRef`] edges from `caller_id`.
#[expect(
    clippy::too_many_lines,
    reason = "walks alias fields and emits function-reference edges in one pass"
)]
fn emit_callable_annotated_deps(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    (caller_id, caller): (CallableId, &IndexedCallable),
    package_values: &PackageValues<'_>,
    out: &mut ResolutionOutput,
) {
    const MAX_ALIAS_HOPS: usize = 4;
    let mut queue: Vec<(TypeId, usize)> = Vec::new();
    for param_ty in &caller.param_types {
        for token in param_ty
            .split(|ch: char| !(ch.is_alphanumeric() || matches!(ch, '_' | '.')))
            .filter(|tok| !tok.is_empty())
        {
            if let TypeLookup::Found(ids) = index.lookup_type(file_id, token) {
                queue.extend(ids.into_iter().map(|id| (id, 0)));
            }
        }
    }
    if queue.is_empty() {
        return;
    }
    let mut seen_types: Vec<TypeId> = Vec::new();
    let mut emitted: Vec<CallableId> = Vec::new();
    while let Some((tid, hop)) = queue.pop() {
        if seen_types.contains(&tid) {
            continue;
        }
        seen_types.push(tid);
        let Some(decl) = index.types.get(tid.idx()) else {
            continue;
        };
        let decl_init = index
            .callables_by_file
            .get(decl.file_id.idx())
            .into_iter()
            .flatten()
            .copied()
            .find(|cid| {
                index.callables.get(cid.idx()).is_some_and(|callable| {
                    callable.is_initializer && callable.owner_type.is_none()
                })
            });
        for field in &decl.fields {
            if !field
                .name
                .as_deref()
                .is_some_and(|name| name.starts_with(hir::ANNOTATED_DEP_PREFIX))
            {
                continue;
            }
            let dep_expr = field.type_name.trim();
            if dep_expr.is_empty() {
                continue;
            }
            let (qual, target_name) = dep_expr.rsplit_once('.').map_or_else(
                || (None, dep_expr.to_owned()),
                |(prefix, member)| {
                    if prefix.is_empty() || member.is_empty() {
                        (None, dep_expr.to_owned())
                    } else {
                        (Some(prefix.to_owned()), member.to_owned())
                    }
                },
            );
            let synth_call = IndexedCall {
                file_id: decl.file_id,
                enclosing_callable: decl_init,
                qualifier: qual,
                callee: target_name,
                is_property_access: false,
                arg_count: None,
                qualifier_is_path: false,
                non_virtual: false,
                constructs_this_class: false,
                function_reference: true,
                runs_initializer: false,
                receiver_is_ref: None,
                is_field_call: false,
                span: field.span,
                extra: None,
            };
            let mut scratch = ResolutionOutput::default();
            resolve_function_reference(
                index,
                registry,
                decl_init.unwrap_or(caller_id),
                &synth_call,
                package_values,
                &mut scratch,
            );
            for edge in scratch.edges {
                if !emitted.contains(&edge.to) {
                    emitted.push(edge.to);
                    out.edges.push(ResolvedEdge {
                        from: caller_id,
                        to: edge.to,
                        dispatch: DispatchKind::FunctionRef,
                        line: caller.span.start_line,
                        possible: edge.possible,
                    });
                }
            }
        }
        if decl.kind == TypeKind::Alias
            && hop < MAX_ALIAS_HOPS
            && let Some(target) = decl.alias_target.as_deref()
        {
            let base = target.split(['[', '|']).next().unwrap_or(target).trim();
            if let TypeLookup::Found(next_ids) = index.lookup_type(decl.file_id, base) {
                queue.extend(next_ids.into_iter().map(|id| (id, hop.saturating_add(1))));
            }
        }
    }
}

/// Cross-package and same-package `{set}` / `{set-in}` reassignment bindings targeting
/// `var_name` in package directory `dir`.
fn collect_package_var_setters<'idx>(
    index: &'idx Workspace,
    registry: &Registry,
    dir: &str,
    var_name: &str,
    language: &str,
) -> Vec<&'idx IndexedBinding> {
    let set_name = format!("{}{var_name}", hir::GO_PKG_VAR_SET_PREFIX);
    let set_in_name = format!("{}{var_name}", hir::GO_PKG_VAR_SET_IN_PREFIX);
    let mut setters = Vec::new();
    for binding in index
        .globals_named(&set_name)
        .into_iter()
        .flatten()
        .filter_map(|at| index.bindings.get(*at))
    {
        let Some(file) = index.files.get(binding.file_id.idx()) else {
            continue;
        };
        if binding.enclosing_callable.is_some() || file.language_id != language {
            continue;
        }
        let qualifier_alias = index
            .file_bindings_named(binding.file_id, &set_in_name)
            .find(|other| other.enclosing_callable.is_none() && other.span == binding.span)
            .and_then(|other| {
                if let BindingSource::Alias { target } = &other.source {
                    Some(target.as_str())
                } else {
                    None
                }
            });
        let matches_dir = qualifier_alias.map_or_else(
            || file.dir_path == dir,
            |qualifier| {
                matches!(
                    match_file_import(index, registry, binding.file_id, qualifier),
                    Some(ResolvedType::Package(target_dir)) if target_dir == dir
                )
            },
        );
        if matches_dir {
            setters.push(binding);
        }
    }
    setters
}

/// `clock.Now()` where package `dir` declares the function-valued variable `var Now =
/// realNow`: the call runs what the variable holds, resolved in its declaring file as the
/// same-package bare call `Now()` would be ([`emit_function_values`]), and only possibly when
/// the language lets package-level values be reassigned. Returns `false`, emitting nothing,
/// when `dir` declares no such variable or it reaches nothing.
fn emit_package_function_values(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    dir: &str,
    package_values: &PackageValues<'_>,
    out: &mut ResolutionOutput,
) -> bool {
    emit_package_function_values_named(
        index,
        registry,
        caller_id,
        call,
        dir,
        &call.callee,
        package_values,
        out,
    )
}

/// Like [`emit_package_function_values`], looking up module/package-level function-value
/// bindings named `binding_name` in `dir` (file path or directory) plus cross-package `{set}`
/// setters when package function values are reassignable.
#[expect(
    clippy::too_many_arguments,
    reason = "threaded package values context plus target binding name"
)]
fn emit_package_function_values_named(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    dir: &str,
    binding_name: &str,
    package_values: &PackageValues<'_>,
    out: &mut ResolutionOutput,
) -> bool {
    let Some(language) = index
        .files
        .get(call.file_id.idx())
        .map(|file| file.language_id)
    else {
        return false;
    };
    let family = uhdiff_index::language_family(language);
    let reassignable = call_adapter(index, registry, call)
        .is_some_and(Adapter::package_function_values_reassignable);
    let mut resolved = false;
    let mut candidates: Vec<&IndexedBinding> = index
        .globals_named(binding_name)
        .into_iter()
        .flatten()
        .filter_map(|at| index.bindings.get(*at))
        .filter(|binding| {
            binding.enclosing_callable.is_none()
                && index.files.get(binding.file_id.idx()).is_some_and(|file| {
                    (file.dir_path == dir || file.rel_path == dir)
                        && uhdiff_index::language_family(file.language_id) == family
                })
        })
        .collect();
    if reassignable {
        candidates.extend(collect_package_var_setters(
            index,
            registry,
            dir,
            binding_name,
            language,
        ));
    }
    for binding in candidates {
        let (BindingSource::FunctionValue { target } | BindingSource::FieldAccess { expr: target }) =
            &binding.source
        else {
            continue;
        };
        if target == "<closure>" {
            if binding.name.starts_with(hir::GO_PKG_VAR_SET_PREFIX) {
                push_unresolved(
                    index,
                    call,
                    "call through a function literal stored in a package-level variable",
                    out,
                );
                resolved = true;
            }
            continue;
        }
        let start = out.edges.len();
        let externals = out.externals.len();
        let unresolved = out.unresolved.len();
        let hit = match target.rsplit_once('.') {
            Some((qualifier, name)) if !qualifier.is_empty() && !name.is_empty() => {
                let mut via = call.clone();
                via.file_id = binding.file_id;
                via.qualifier = Some(qualifier.to_owned());
                name.clone_into(&mut via.callee);
                via.arg_count = None;
                follow_function_value(
                    index,
                    registry,
                    caller_id,
                    &via,
                    qualifier,
                    package_values,
                    out,
                );
                out.unresolved.truncate(unresolved);
                out.edges.len() > start || out.externals.len() > externals
            }
            _ => emit_same_package_or_global(
                index,
                registry,
                caller_id,
                binding.file_id,
                target,
                call.span.start_line,
                package_values,
                out,
            ),
        };
        let reason = binding
            .possible
            .or_else(|| reassignable.then_some(PossibleReason::ReassignableBinding));
        for edge in out.edges.get_mut(start..).into_iter().flatten() {
            edge.line = call.span.start_line;
            edge.possible = edge.possible.or(reason);
        }
        for boundary in out.externals.get_mut(externals..).into_iter().flatten() {
            boundary.line = call.span.start_line;
        }
        resolved |= hit;
    }
    resolved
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
#[expect(
    clippy::too_many_lines,
    reason = "collects scope, sibling-file, and cross-package setter function-value bindings"
)]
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
    .map(|(target, member)| FunctionValue {
        package_level: package_named().any(|binding| {
            binding.file_id == call.file_id
                && match &binding.source {
                    BindingSource::FunctionValue { target: bound } => !member && *bound == target,
                    BindingSource::FieldAccess { expr } => member && *expr == target,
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
                    } => false,
                }
        }),
        target,
        file_id: call.file_id,
        member,
    })
    .collect();
    if found.is_empty()
        && let Some(binding) = scoped_binding
        && let BindingSource::FieldAccess { expr } = &binding.source
    {
        // Read in the binding's own file, whose imports name its qualifier (a sibling file's
        // `var Make = lib.NewThing`).
        found.push(FunctionValue {
            target: expr.clone(),
            file_id: binding.file_id,
            package_level: binding.enclosing_callable.is_none(),
            member: true,
        });
    }
    let dir_fallback = registry
        .by_id(file.language_id)
        .is_none_or(Adapter::bare_call_dir_fallback);
    if found.is_empty() && dir_fallback {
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
    }
    let shadowed_by_local = scoped_binding.is_some_and(|local| local.enclosing_callable.is_some());
    if !shadowed_by_local
        && registry
            .by_id(file.language_id)
            .is_some_and(Adapter::package_function_values_reassignable)
    {
        for setter in collect_package_var_setters(
            index,
            registry,
            &file.dir_path,
            &call.callee,
            file.language_id,
        ) {
            let (target, member) = match &setter.source {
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
            found.push(FunctionValue {
                target: target.clone(),
                file_id: setter.file_id,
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
            (binding.enclosing_callable.is_none()
                || (binding.enclosing_callable == Some(caller_id)
                    && call.span.start_byte >= binding.scope_span.start_byte
                    && call.span.end_byte <= binding.scope_span.end_byte))
                && !binding.exclusive_with().iter().any(|region| {
                    call.span.start_byte >= region.start_byte
                        && call.span.end_byte <= region.end_byte
                })
        })
        .filter_map(|binding| {
            let (BindingSource::FunctionValue { target }
            | BindingSource::FieldAccess { expr: target }) = &binding.source
            else {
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
#[expect(
    clippy::too_many_lines,
    reason = "resolves direct function values and #fn_table_read dispatch table lookups"
)]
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
        if let Some(table_expr) = target.strip_prefix(FN_TABLE_READ_PREFIX) {
            let entries = resolve_fn_table_bindings(index, registry, binding_file, table_expr);
            for tbl in entries {
                let entry_target = match &tbl.source {
                    BindingSource::FunctionValue {
                        target: bound_target,
                    } => bound_target.as_str(),
                    BindingSource::FieldAccess { expr } => expr.as_str(),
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
                let start = out.edges.len();
                let hit = emit_single_function_value(
                    index,
                    registry,
                    caller_id,
                    call,
                    package_values,
                    (tbl.file_id, true, false),
                    entry_target,
                    out,
                );
                let reason = tbl.possible.or(Some(PossibleReason::ReassignableBinding));
                for edge in out.edges.get_mut(start..).into_iter().flatten() {
                    edge.possible = edge.possible.or(reason);
                }
                resolved_any |= hit;
            }
            continue;
        }
        let start = out.edges.len();
        let resolved = emit_single_function_value(
            index,
            registry,
            caller_id,
            call,
            package_values,
            (binding_file, package_level, member),
            &target,
            out,
        );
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

/// Resolves one function-value binding `target` in `binding_file`'s scope into `out`.
#[expect(
    clippy::too_many_arguments,
    reason = "single function-value resolution across closure, lexical, member, global, and constructor targets"
)]
fn emit_single_function_value(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    package_values: &PackageValues<'_>,
    (binding_file, package_level, member): (FileId, bool, bool),
    target: &str,
    out: &mut ResolutionOutput,
) -> bool {
    if target == "<closure>" {
        if package_level || binding_file != call.file_id {
            // The literal's calls belong to the initializer that stored it, so this call
            // runs code no edge reaches.
            push_unresolved(
                index,
                call,
                "call through a function literal stored in a package-level variable",
                out,
            );
        } else {
            out.suppressed.push(Suppression::LocalClosure);
        }
        return true;
    }
    let start = out.edges.len();
    let (externals, unresolved) = (out.externals.len(), out.unresolved.len());
    // Adapters pre-qualify nested defs (Python `outer.inner`), so try the lexical scope first.
    let lexical = !member
        && emit_lexical_scope_call(
            index,
            caller_id,
            binding_file,
            target,
            call.span.start_line,
            false,
            out,
        );
    if lexical {
        return true;
    }
    if let Some((qualifier, name)) = target
        .rsplit_once('.')
        .filter(|(prefix, member_name)| !prefix.is_empty() && !member_name.is_empty())
    {
        let mut via = call.clone();
        via.file_id = binding_file;
        via.qualifier = Some(qualifier.to_owned());
        name.clone_into(&mut via.callee);
        via.arg_count = None;
        if let Some(extra) = via.extra.as_deref_mut() {
            extra.arg_labels = None;
        }
        follow_function_value(
            index,
            registry,
            caller_id,
            &via,
            qualifier,
            package_values,
            out,
        );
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
        return quiet || out.edges.len() > start || out.externals.len() > externals;
    }
    if emit_same_package_or_global(
        index,
        registry,
        caller_id,
        binding_file,
        target,
        call.span.start_line,
        package_values,
        out,
    ) {
        return true;
    }
    // PY4-8: class-as-value (`partial(Serializer)`) constructs the target class when no free fn matched.
    let ctor_ids = owner_type_ids(index, binding_file, target);
    if !ctor_ids.is_empty() {
        emit_constructor_call(index, caller_id, &ctor_ids, call.span.start_line, out);
        return true;
    }
    false
}

/// Collects module-level `#fn_table:<sym>` bindings in `target_file`.
fn fn_table_entries_in_file<'idx>(
    index: &'idx Workspace,
    target_file: FileId,
    sym: &str,
) -> Vec<&'idx IndexedBinding> {
    let key = format!("{FN_TABLE_PREFIX}{sym}");
    index
        .globals_named(&key)
        .into_iter()
        .flatten()
        .filter_map(|at| index.bindings.get(*at))
        .filter(|binding| binding.enclosing_callable.is_none() && binding.file_id == target_file)
        .collect()
}

/// Collects module-level `#fn_table:<sym>` bindings in files of `dir` for language `lang`.
fn fn_table_entries_in_dir<'idx>(
    index: &'idx Workspace,
    dir: &str,
    sym: &str,
    lang: &str,
) -> Vec<&'idx IndexedBinding> {
    let key = format!("{FN_TABLE_PREFIX}{sym}");
    index
        .globals_named(&key)
        .into_iter()
        .flatten()
        .filter_map(|at| index.bindings.get(*at))
        .filter(|binding| {
            binding.enclosing_callable.is_none()
                && index.files.get(binding.file_id.idx()).is_some_and(|file| {
                    file.language_id == lang && (file.dir_path == dir || file.rel_path == dir)
                })
        })
        .collect()
}

/// Resolves `#fn_table:<sym>` bindings referenced by `table_expr` (`TABLE` or `mod.TABLE`) from
/// `from_file`.
#[expect(
    clippy::too_many_lines,
    reason = "resolves qualified and bare dispatch-table imports plus single-hop __init__ re-exports"
)]
fn resolve_fn_table_bindings<'idx>(
    index: &'idx Workspace,
    registry: &Registry,
    from_file: FileId,
    table_expr: &str,
) -> Vec<&'idx IndexedBinding> {
    let lang = index
        .files
        .get(from_file.idx())
        .map_or("", |file| file.language_id);
    if let Some((qual, sym)) = table_expr.rsplit_once('.') {
        if let Some(ResolvedType::Package(dir)) =
            match_file_import(index, registry, from_file, qual)
        {
            let hits = fn_table_entries_in_dir(index, &dir, sym, lang);
            if !hits.is_empty() {
                return hits;
            }
        }
        if let Some(file) = index.files.get(from_file.idx())
            && let Some(start_idx) = index.find_import(from_file, qual)
        {
            for (offset, imp) in file
                .imports
                .get(start_idx..)
                .unwrap_or_default()
                .iter()
                .enumerate()
            {
                if imp.is_glob || import_local_name(imp) != qual {
                    continue;
                }
                match index.import_target(from_file, start_idx.saturating_add(offset)) {
                    ImportTarget::File(target_file) => {
                        let hits = fn_table_entries_in_file(index, target_file, sym);
                        if !hits.is_empty() {
                            return hits;
                        }
                    }
                    ImportTarget::Dir(dir) => {
                        let hits = fn_table_entries_in_dir(index, &dir, sym, lang);
                        if !hits.is_empty() {
                            return hits;
                        }
                    }
                    ImportTarget::External => {}
                }
            }
        }
        return Vec::new();
    }
    let same = fn_table_entries_in_file(index, from_file, table_expr);
    if !same.is_empty() {
        return same;
    }
    let Some(file) = index.files.get(from_file.idx()) else {
        return Vec::new();
    };
    let Some(start_idx) = index.find_import(from_file, table_expr) else {
        return Vec::new();
    };
    for (offset, imp) in file
        .imports
        .get(start_idx..)
        .unwrap_or_default()
        .iter()
        .enumerate()
    {
        if imp.is_glob || import_local_name(imp) != table_expr {
            continue;
        }
        let sym = imp.symbol.as_deref().unwrap_or(table_expr);
        match index.import_target(from_file, start_idx.saturating_add(offset)) {
            ImportTarget::File(target_file) => {
                let hits = fn_table_entries_in_file(index, target_file, sym);
                if !hits.is_empty() {
                    return hits;
                }
                // Follow 1 re-export hop (e.g. `__init__.py` re-exporting from `._compat`).
                if let Some(tf_file) = index.files.get(target_file.idx())
                    && let Some(re_start) = index.find_import(target_file, sym)
                {
                    for (re_off, re_imp) in tf_file
                        .imports
                        .get(re_start..)
                        .unwrap_or_default()
                        .iter()
                        .enumerate()
                    {
                        if re_imp.is_glob || import_local_name(re_imp) != sym {
                            continue;
                        }
                        let orig_sym = re_imp.symbol.as_deref().unwrap_or(sym);
                        if let ImportTarget::File(tf2) =
                            index.import_target(target_file, re_start.saturating_add(re_off))
                        {
                            let hops = fn_table_entries_in_file(index, tf2, orig_sym);
                            if !hops.is_empty() {
                                return hops;
                            }
                        }
                    }
                }
            }
            ImportTarget::Dir(dir) => {
                let hits = fn_table_entries_in_dir(index, &dir, sym, lang);
                if !hits.is_empty() {
                    return hits;
                }
            }
            ImportTarget::External => {}
        }
    }
    Vec::new()
}

/// Resolves a single [`IndexedCall`] through the 4 stages.
#[expect(
    clippy::too_many_lines,
    reason = "4-stage call resolution, overload filtering, and callback ref emission"
)]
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
        if call.is_macro_invocation()
            && resolve_qualified_macro(index, registry, caller_id, call, qualifier, out)
        {
            return;
        }
        resolve_qualified_or_method(
            index,
            registry,
            caller_id,
            call,
            qualifier,
            package_values,
            out,
        );
    } else if let Some(ctx) = call.contextual_arg() {
        resolve_contextual_member_call(index, registry, caller_id, call, ctx, package_values, out);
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
        push_external(
            index,
            registry,
            call,
            caller_id,
            (is_stdlib, &origin, None),
            &member,
            out,
        );
    }
    // A generated stub method's signature is its generator's, not the proto rpc's
    // (`c.GetUser(ctx, req, opts...)` in Go, `stub->GetUser(&ctx, req, &resp)` in C++ for
    // `rpc GetUser(Req)`): the label, arity and type overload filters below compare call
    // sites with workspace signatures, so a `generated` edge bypasses them.
    let mut generated = Vec::new();
    if out.edges.get(start..).is_some_and(|emitted| {
        emitted
            .iter()
            .any(|edge| edge.dispatch == DispatchKind::Generated)
    }) {
        let mut at = start;
        while let Some(edge) = out.edges.get(at) {
            if edge.dispatch == DispatchKind::Generated {
                generated.push(out.edges.remove(at));
            } else {
                at = at.saturating_add(1);
            }
        }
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
        && !retain_arity_compatible(index, call, arg_count, out, start)
        && generated.is_empty()
    {
        push_unresolved(index, call, "no overload accepts the argument count", out);
    }
    let arg_types = typed_args(index, registry, caller_id, call, out, start);
    // A lone remaining overload is the one called only while some candidate may take the
    // arguments: with all of them ruled out, the method called is not among them.
    if arg_types.is_empty() || retain_type_compatible(index, registry, call, &arg_types, out, start)
    {
        settle_single_overload(index, call, out, start);
    }
    mark_ambiguous_overloads(index, out, start);
    join_narrowed(out, start);
    out.edges.append(&mut generated);
    if !call.function_reference {
        apply_singledispatch(index, registry, caller_id, call, out, start);
    }

    // Emit direct edges for higher-order function arguments (`f.getFlagType(name, "bool", boolConv)`).
    // A bare name sees its own file, and its package directory only in a language whose
    // packages span a directory ([`Adapter::bare_call_dir_fallback`]).
    if !call.callback_args().is_empty()
        && let Some(file) = index.files.get(call.file_id.idx())
    {
        let dir_scoped = registry
            .by_id(file.language_id)
            .is_none_or(Adapter::bare_call_dir_fallback);
        let scope = if dir_scoped {
            file.dir_path.as_str()
        } else {
            file.rel_path.as_str()
        };
        let refs_start = out.edges.len();
        for cb_name in call.callback_args() {
            if find_binding_in_scope(index, call.file_id, Some(caller_id), call.span, cb_name)
                .is_none()
            {
                let _matched = emit_package_call_depth(
                    index,
                    caller_id,
                    (scope, PackageRef::Own),
                    cb_name,
                    call.span.start_line,
                    0,
                    out,
                );
            }
        }
        // A function passed as an argument is named, not called, here.
        for edge in out.edges.get_mut(refs_start..).into_iter().flatten() {
            edge.dispatch = DispatchKind::FunctionRef;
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
    package_values: &PackageValues<'_>,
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
                package_values,
                out,
            );
        }
        ResolvedType::Union(members) => {
            emit_union_method_call(
                index,
                registry,
                caller_id,
                call,
                &members,
                package_values,
                out,
            );
        }
        ResolvedType::External {
            origin,
            is_stdlib: _,
            member: _,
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
    call: &IndexedCall,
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
    let arg_types = call.arg_types();
    let varargs_as_array = |target: &IndexedCallable| {
        usize::try_from(arg_count).ok() == Some(target.param_types.len())
            && arg_types
                .last()
                .and_then(Option::as_deref)
                .is_some_and(|ty| {
                    ty.ends_with("[]") || ty == "<null>" || ty.starts_with(ARG_EXPR_PREFIX)
                })
    };
    let outranked = |edge: &ResolvedEdge| {
        callable(edge).is_some_and(|target| {
            target.is_variadic
                && !varargs_as_array(target)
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
/// Follows JLS 15.12.2: a candidate is dropped only when an argument surely cannot convert
/// to its parameter ([`ArgCompat::Incompatible`]), when an earlier phase surely has an
/// applicable method, or when another surely applicable candidate is more specific. A
/// candidate whose fit is unknown is never dropped for that. Returns `false` when every
/// candidate is ruled out: they stay, as possible targets only, since the method called is
/// then not among them. For `super.m(...)` (`non_virtual`) with a foreign base, an
/// incompatible single candidate is dropped so the call does not falsely bind to a
/// wrong-typed overload (`super.write(byte[])` vs `WriteOutputStream.write(int)`).
#[expect(
    clippy::too_many_lines,
    reason = "overload applicability by phase and the most specific method"
)]
fn retain_type_compatible(
    index: &Workspace,
    registry: &Registry,
    call: &IndexedCall,
    arg_types: &[Option<String>],
    out: &mut ResolutionOutput,
    start: usize,
) -> bool {
    let Some(emitted) = out.edges.get(start..) else {
        return true;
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
        return true;
    }
    // How well each direct candidate takes the arguments (the least of its arguments' fits),
    // and whether only by spreading them over its variable-arity parameter: the last
    // argument is passed as the array itself when it is one (or `null`) in that position.
    let fit_of = |edge: &ResolvedEdge| -> Option<(ArgCompat, bool)> {
        if !matches!(
            edge.dispatch,
            DispatchKind::Direct | DispatchKind::NonVirtual
        ) {
            return None;
        }
        let callable = index.callables.get(edge.to.idx())?;
        let last_idx = callable.param_types.len().saturating_sub(1);
        let as_array = arg_types.len() == callable.param_types.len()
            && arg_types
                .last()
                .and_then(Option::as_deref)
                .is_some_and(|last| last.ends_with("[]") || last == "<null>");
        let spread = callable.is_variadic && !as_array;
        let mut fit = ArgCompat::Exact;
        for (pos, arg_opt) in arg_types.iter().enumerate() {
            let Some(arg_ty) = arg_opt.as_deref() else {
                fit = fit.min(ArgCompat::Unknown);
                continue;
            };
            let raw_param = if callable.is_variadic && pos >= last_idx {
                callable.param_types.get(last_idx).map(|ty| {
                    if spread {
                        variadic_element(ty)
                    } else {
                        ty.as_str()
                    }
                })
            } else {
                callable.param_types.get(pos).map(String::as_str)
            };
            let Some(param_ty) = raw_param else {
                return Some((ArgCompat::Incompatible, spread));
            };
            fit = fit.min(arg_param_compat(
                index,
                registry,
                call.file_id,
                callable,
                arg_ty,
                param_ty,
            ));
            if fit == ArgCompat::Incompatible {
                break;
            }
        }
        Some((fit, spread))
    };
    let results: Vec<Option<(ArgCompat, bool)>> = emitted.iter().map(fit_of).collect();
    if !results
        .iter()
        .flatten()
        .any(|(fit, _)| *fit != ArgCompat::Incompatible)
    {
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
                return false;
            }
        }
        // Every candidate is ruled out, so the method called is not among them (an
        // overload a library supertype declares): none of them is certain.
        for edge in out.edges.get_mut(start..).into_iter().flatten() {
            if matches!(
                edge.dispatch,
                DispatchKind::Direct | DispatchKind::NonVirtual
            ) {
                edge.possible = edge.possible.or(Some(PossibleReason::AmbiguousOverload));
            }
        }
        return false;
    }

    // The first phase with a surely applicable method decides (JLS 15.12.2.2-4): strict
    // invocation of a fixed-arity form, then loose (boxing), then variable arity. A
    // candidate of unknown fit stays in whichever phase it may still belong to.
    let fixed_at_least = |least: ArgCompat| {
        results
            .iter()
            .flatten()
            .any(|(fit, spread)| !spread && *fit >= least)
    };
    let strict = fixed_at_least(ArgCompat::Compatible);
    let fixed = strict || fixed_at_least(ArgCompat::Loose);
    let in_phase = |(fit, spread): (ArgCompat, bool)| {
        fit != ArgCompat::Incompatible && !(fixed && spread) && !(strict && fit == ArgCompat::Loose)
    };
    // Of those, the most specific is the one called (JLS 15.12.2.5), when one surely
    // applicable candidate is more specific than every other still standing.
    let standing: Vec<(usize, &IndexedCallable, ArgCompat, bool)> = emitted
        .iter()
        .zip(&results)
        .enumerate()
        .filter_map(|(at, (edge, res))| {
            let (fit, spread) = (*res)?;
            in_phase((fit, spread))
                .then(|| index.callables.get(edge.to.idx()))
                .flatten()
                .map(|callable| (at, callable, fit, spread))
        })
        .collect();
    let beats = |(mine, fit): (&IndexedCallable, ArgCompat), theirs: &IndexedCallable| {
        fit == ArgCompat::Exact || more_specific(index, registry, mine, theirs)
    };
    // One of unknown fit may yet be applicable in an earlier phase than a boxing or
    // variable-arity candidate, which then never beats it.
    let chosen = standing
        .iter()
        .find(|&&(at, mine, fit, spread)| {
            fit >= ArgCompat::Loose
                && standing
                    .iter()
                    .all(|&(other_at, theirs, other_fit, other_spread)| {
                        other_at == at
                            || (beats((mine, fit), theirs)
                                && if other_fit >= ArgCompat::Loose {
                                    !beats((theirs, other_fit), mine)
                                } else {
                                    fit >= ArgCompat::Compatible && (!spread || other_spread)
                                })
                    })
        })
        .map(|&(at, _, _, _)| at);
    let mut idx = 0_usize;
    retain_from(&mut out.edges, start, |_| {
        let at = idx;
        idx = idx.saturating_add(1);
        results
            .get(at)
            .copied()
            .flatten()
            .is_none_or(|res| in_phase(res) && chosen.is_none_or(|winner| winner == at))
    });
    drop_less_specific_for_null(index, arg_types, out, start);
    true
}

/// Whether `mine` is at least as specific as `theirs` (JLS 15.12.2.5): they take as many
/// parameters, and each of `mine` is surely a subtype of the one of `theirs` at its place,
/// so `theirs` could take any arguments `mine` takes.
fn more_specific(
    index: &Workspace,
    registry: &Registry,
    mine: &IndexedCallable,
    theirs: &IndexedCallable,
) -> bool {
    mine.param_types.len() == theirs.param_types.len()
        && mine.is_variadic == theirs.is_variadic
        && mine
            .param_types
            .iter()
            .zip(&theirs.param_types)
            .all(|(narrow, wide)| {
                arg_param_compat(index, registry, mine.file_id, theirs, narrow, wide)
                    >= ArgCompat::Compatible
            })
}

/// JLS 15.12.2.5 for a `null` argument: of two applicable direct targets whose parameters
/// agree except where a `null` passes, one taking `Object` there is less specific than one
/// taking another reference type, and the call compiles against the latter (`put(null)`
/// with `put(String)` and an inherited `put(Object)`).
fn drop_less_specific_for_null(
    index: &Workspace,
    arg_types: &[Option<String>],
    out: &mut ResolutionOutput,
    start: usize,
) {
    if !arg_types.iter().any(|ty| ty.as_deref() == Some("<null>")) {
        return;
    }
    let Some(emitted) = out.edges.get(start..) else {
        return;
    };
    let params_of = |edge: &ResolvedEdge| {
        matches!(
            edge.dispatch,
            DispatchKind::Direct | DispatchKind::NonVirtual
        )
        .then(|| index.callables.get(edge.to.idx()))
        .flatten()
        .filter(|callable| !callable.is_variadic && callable.param_types.len() == arg_types.len())
        .map(|callable| callable.param_types.as_slice())
    };
    let candidates: Vec<&[String]> = emitted.iter().filter_map(params_of).collect();
    // Where a `null` passes, `Object` is less specific than any other reference type.
    let looser = |((mine, theirs), arg): ((&String, &String), &Option<String>)| {
        mine == theirs
            || (arg.as_deref() == Some("<null>")
                && short_arg_type(mine) == "Object"
                && !is_java_primitive(theirs))
    };
    let less_specific = |params: &[String]| {
        candidates.iter().any(|other| {
            *other != params && params.iter().zip(other.iter()).zip(arg_types).all(looser)
        })
    };
    let dropped: Vec<bool> = emitted
        .iter()
        .map(|edge| params_of(edge).is_some_and(less_specific))
        .collect();
    if !dropped.contains(&true) {
        return;
    }
    let mut idx = 0_usize;
    retain_from(&mut out.edges, start, |_| {
        let keep = !dropped.get(idx).copied().unwrap_or(false);
        idx = idx.saturating_add(1);
        keep
    });
}

/// Prefix of an [`IndexedCall::arg_types`] entry that records, instead of a type, the
/// expression whose type the argument has, as a call qualifier is written
/// (`#expr:com/acme/Spec.of()` for the argument `Spec.of(n)`): the extractor could not type
/// it from the file alone, and the resolver types it like a receiver chain.
pub(crate) const ARG_EXPR_PREFIX: &str = "#expr:";

/// The call's argument types ([`IndexedCall::arg_types`]), with each `#expr:` entry
/// ([`ARG_EXPR_PREFIX`]) typed as a receiver expression would be: a workspace type by its
/// name, anything else unknown (`None`). Typed only when an overload choice is pending (more
/// than one direct candidate in `out.edges[start..]`).
/// Resolves an `#expr:<text>` argument placeholder to its inferred type text, if known.
fn resolve_arg_expr_text(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    expr: &str,
) -> Option<String> {
    if let Some(arr) = array_chain_text(
        index,
        registry,
        (call.file_id, Some(caller_id), call.span),
        expr,
    ) {
        return Some(arr);
    }
    let resolved = resolve_path_or_expr_type(
        index,
        registry,
        call.file_id,
        Some(caller_id),
        call.span,
        expr,
        false,
    );
    match resolved {
        // A value still inside a generated runtime layer has no name a parameter
        // type could be compared with.
        ResolvedType::Internal(inner) if inner.name.starts_with(generated::WRAPPED_PREFIX) => None,
        ResolvedType::Internal(inner) if !inner.ids.is_empty() => Some(inner.name),
        // An external type the chain fully types (`c.getSuperclass()` is a
        // `java.lang.Class`), never a member path left on one.
        ResolvedType::External {
            is_stdlib: _,
            origin,
            member: None,
        } if !origin.is_empty() => Some(origin),
        ResolvedType::Internal(_)
        | ResolvedType::External {
            is_stdlib: _,
            origin: _,
            member: _,
        }
        | ResolvedType::Package(_)
        | ResolvedType::Union(_)
        | ResolvedType::Builtin
        | ResolvedType::InterfaceLiteral(_)
        | ResolvedType::Unknown => None,
    }
}

/// Argument type strings aligned with `call.arg_types()`, resolving expression markers (`#expr:`)
/// to internal or external nominal names when overload narrowing is pending.
fn typed_args(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    out: &ResolutionOutput,
    start: usize,
) -> Vec<Option<String>> {
    let raw = call.arg_types();
    let pending = out.edges.get(start..).is_some_and(|edges| edges.len() > 1);
    raw.iter()
        .map(|arg| {
            let text = arg.as_deref()?;
            let Some(expr) = text.strip_prefix(ARG_EXPR_PREFIX) else {
                return Some(text.to_owned());
            };
            pending
                .then(|| resolve_arg_expr_text(index, registry, caller_id, call, expr))
                .flatten()
        })
        .collect()
}

/// Dispatches `@functools.singledispatch` / `@singledispatchmethod` calls (`#dispatch:<base>`)
/// to a unique statically matching implementation, or retains the base edge (`Certain`) plus
/// `PossibleReason::AlternativeDefinition` edges to all registered implementations when `arg0`
/// is statically unknown.
#[expect(
    clippy::too_many_lines,
    reason = "singledispatch arg0 extraction, type matching, and dispatch edge updating"
)]
fn apply_singledispatch(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    out: &mut ResolutionOutput,
    start: usize,
) {
    let Some(emitted) = out.edges.get(start..) else {
        return;
    };
    let mut base_indices: Vec<(usize, CallableId)> = Vec::new();
    for (offset, edge) in emitted.iter().enumerate() {
        if edge.dispatch == DispatchKind::Direct {
            base_indices.push((start.saturating_add(offset), edge.to));
        }
    }
    if base_indices.is_empty() {
        return;
    }
    let mut additions: Vec<ResolvedEdge> = Vec::new();
    for (edge_idx, base_id) in base_indices {
        let Some(base) = index.callables.get(base_id.idx()) else {
            continue;
        };
        let base_key: Cow<'_, str> = base.owner_type.as_deref().map_or_else(
            || Cow::Borrowed(base.name.as_str()),
            |owner| Cow::Owned(format!("{owner}.{}", base.name)),
        );
        let binding_name = format!("{DISPATCH_IMPL_PREFIX}{base_key}");
        let Some(binding_indices) = index.globals_named(&binding_name) else {
            continue;
        };
        let mut impls: Vec<(String, CallableId)> = Vec::new();
        for &at in binding_indices {
            let Some(binding) = index.bindings.get(at) else {
                continue;
            };
            if binding.file_id != base.file_id {
                continue;
            }
            let BindingSource::FunctionValue { target } = &binding.source else {
                continue;
            };
            let (raw_reg, impl_name) = target.split_once("::").unwrap_or(("", target.as_str()));
            let Some(impl_cid) = index
                .callables_by_file
                .get(base.file_id.idx())
                .into_iter()
                .flatten()
                .copied()
                .find(|cid| {
                    index.callables.get(cid.idx()).is_some_and(|candidate| {
                        let matches_span = (candidate.span.start_byte
                            == binding.scope_span.start_byte
                            && candidate.span.end_byte == binding.scope_span.end_byte)
                            || (candidate.span.start_byte <= binding.span.start_byte
                                && binding.span.end_byte <= candidate.span.end_byte);
                        let full = candidate.owner_type.as_deref().map_or_else(
                            || Cow::Borrowed(candidate.name.as_str()),
                            |owner| Cow::Owned(format!("{owner}.{}", candidate.name)),
                        );
                        matches_span && full == impl_name
                    })
                })
            else {
                continue;
            };
            let reg_ty = if !raw_reg.is_empty() {
                raw_reg.to_owned()
            } else if let Some(candidate) = index.callables.get(impl_cid.idx()) {
                let param = if base.owner_type.is_some()
                    && candidate
                        .param_types
                        .first()
                        .is_some_and(|first_param| first_param == "self")
                {
                    candidate.param_types.get(1)
                } else {
                    candidate.param_types.first()
                };
                param.cloned().unwrap_or_default()
            } else {
                String::new()
            };
            if !impls.iter().any(|(_, existing)| *existing == impl_cid) {
                impls.push((reg_ty, impl_cid));
            }
        }
        if impls.is_empty() {
            continue;
        }
        let arg0 = call
            .arg_types()
            .first()
            .and_then(Option::as_deref)
            .and_then(|raw| {
                let resolved = raw.strip_prefix(ARG_EXPR_PREFIX).map_or_else(
                    || Some(raw.to_owned()),
                    |expr| resolve_arg_expr_text(index, registry, caller_id, call, expr),
                )?;
                let trimmed = resolved.trim();
                (!trimmed.is_empty() && !matches!(trimmed, "object" | "Any" | "typing.Any"))
                    .then(|| trimmed.to_owned())
            });
        let Some(arg_ty) = arg0 else {
            for (_, impl_cid) in impls {
                additions.push(ResolvedEdge {
                    from: caller_id,
                    to: impl_cid,
                    dispatch: DispatchKind::Direct,
                    line: call.span.start_line,
                    possible: Some(PossibleReason::AlternativeDefinition),
                });
            }
            continue;
        };
        let arg_base = arg_ty.split(['[', '|']).next().unwrap_or(&arg_ty).trim();
        let arg_short = normalize_type_name(arg_base);
        let arg_ids = match index.lookup_type(call.file_id, arg_base) {
            TypeLookup::Found(ids) => ids,
            TypeLookup::External { import_path: _ } | TypeLookup::NotFound => Vec::new(),
        };
        let mut matched: Vec<CallableId> = Vec::new();
        for (reg_ty, impl_cid) in &impls {
            if reg_ty.is_empty() {
                continue;
            }
            let reg_base = reg_ty.split(['[', '|']).next().unwrap_or(reg_ty).trim();
            let reg_short = normalize_type_name(reg_base);
            let reg_ids = match index.lookup_type(base.file_id, reg_base) {
                TypeLookup::Found(ids) => ids,
                TypeLookup::External { import_path: _ } | TypeLookup::NotFound => Vec::new(),
            };
            let is_match = if !arg_ids.is_empty() && !reg_ids.is_empty() {
                arg_ids.iter().any(|aid| {
                    reg_ids.contains(aid)
                        || reg_ids
                            .iter()
                            .any(|rid| is_workspace_subtype(index, *aid, *rid, 0))
                })
            } else {
                arg_base == reg_base || arg_short == reg_short
            };
            if is_match {
                matched.push(*impl_cid);
            }
        }
        match matched.as_slice() {
            [only] => {
                if let Some(edge) = out.edges.get_mut(edge_idx) {
                    edge.to = *only;
                    edge.possible = None;
                }
            }
            [first, rest @ ..] => {
                if let Some(edge) = out.edges.get_mut(edge_idx) {
                    edge.to = *first;
                    edge.possible = Some(PossibleReason::AlternativeDefinition);
                }
                for &extra in rest {
                    additions.push(ResolvedEdge {
                        from: caller_id,
                        to: extra,
                        dispatch: DispatchKind::Direct,
                        line: call.span.start_line,
                        possible: Some(PossibleReason::AlternativeDefinition),
                    });
                }
            }
            [] => {}
        }
    }
    out.edges.extend(additions);
}

/// Final JDK reference types: a parameter of one accepts only that type (or `null`, or a
/// primitive that boxes to it), never another reference type.
fn is_final_jdk_type(short: &str) -> bool {
    matches!(
        short,
        "String"
            | "Class"
            | "Boolean"
            | "Byte"
            | "Short"
            | "Character"
            | "Integer"
            | "Long"
            | "Float"
            | "Double"
            | "StringBuilder"
            | "StringBuffer"
    )
}

/// Whether a Java type name as inferred for an argument may be a type variable (`T`, `E`,
/// `K2`), which may be instantiated with any reference type, final ones included.
fn may_be_type_variable(short: &str) -> bool {
    (short.len() <= 2 && short.starts_with(|ch: char| ch.is_ascii_uppercase()))
        || short
            .chars()
            .all(|ch| ch.is_ascii_uppercase() || ch.is_ascii_digit() || ch == '_')
}

/// Compatibility of a single inferred call-site argument type with a declared parameter type.
///
/// Ordered from worst to best, so the least of a call's arguments is how well the whole call
/// fits an overload: one provably disjoint argument rules it out, one of unknown fit leaves
/// it unknown, one boxed argument makes it applicable by loose invocation only (JLS 15.12.2.3).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum ArgCompat {
    /// Provably disjoint types (e.g. `byte[]` vs `int`, `String` vs `boolean`).
    Incompatible,
    /// Nothing known proves or rules out the conversion (a hierarchy that leaves the
    /// workspace, a type variable of the receiver's class).
    Unknown,
    /// Surely valid, but only by boxing or unboxing (JLS 5.3 loose invocation).
    Loose,
    /// Surely valid by widening, `null`, or a known supertype (JLS 5.3 strict invocation).
    Compatible,
    /// Exact type match (preferred over widening/boxing/supertype).
    Exact,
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

/// Shape of a lambda or method-reference placeholder argument (`<lambda>` or `<lambda>:N`).
#[derive(Clone, Copy)]
enum LambdaArgShape {
    /// Untyped `<lambda>` placeholder with unknown arity.
    Bare,
    /// Arity-qualified `<lambda>:N` placeholder.
    Arity(usize),
}

/// Parses `<lambda>` or `<lambda>:N` (ignoring any `->ReturnType` suffix).
fn parse_lambda_arg_arity(arg: &str) -> Option<LambdaArgShape> {
    if arg == "<lambda>" {
        return Some(LambdaArgShape::Bare);
    }
    let rest = arg.strip_prefix("<lambda>:")?;
    let digits = rest.split("->").next().unwrap_or(rest);
    if digits.is_empty() {
        return None;
    }
    digits.parse::<usize>().ok().map(LambdaArgShape::Arity)
}

/// Parameter count of the single abstract method of `param_raw` when it names a workspace
/// `@FunctionalInterface`/SAM interface or a library functional type known to the adapter.
fn functional_interface_arity(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    param_raw: &str,
) -> Option<usize> {
    let adapter = index
        .files
        .get(file_id.idx())
        .and_then(|file| registry.by_id(file.language_id));
    match super::types::classify_type_expr(index, registry, file_id, param_raw) {
        ResolvedType::Internal(inner) if !inner.ids.is_empty() => {
            let mut arity: Option<usize> = None;
            for id in inner.ids {
                let decl = index.types.get(id.idx())?;
                if decl.kind != TypeKind::Interface {
                    return None;
                }
                let sam = single_abstract_method(index, id)?;
                if sam.is_variadic {
                    return None;
                }
                let count = sam.param_types.len();
                if let Some(prev) = arity {
                    if prev != count {
                        return None;
                    }
                } else {
                    arity = Some(count);
                }
            }
            return arity;
        }
        ResolvedType::External {
            is_stdlib: _,
            origin,
            member: None,
        } => {
            if let Some(count) = adapter.and_then(|lang| lang.library_functional_arity(&origin)) {
                return Some(count);
            }
        }
        ResolvedType::Internal(_)
        | ResolvedType::External {
            is_stdlib: _,
            origin: _,
            member: _,
        }
        | ResolvedType::Package(_)
        | ResolvedType::Union(_)
        | ResolvedType::Builtin
        | ResolvedType::InterfaceLiteral(_)
        | ResolvedType::Unknown => {}
    }
    let base = param_raw.split('<').next().unwrap_or(param_raw).trim();
    let lang = adapter?;
    match index.lookup_type(file_id, base) {
        TypeLookup::External { import_path } => lang
            .library_functional_arity(&import_path)
            .or_else(|| lang.library_functional_arity(base)),
        TypeLookup::Found(_) | TypeLookup::NotFound => lang.library_functional_arity(base),
    }
}

/// Evaluates whether a call-site argument of type `arg_raw` can pass to parameter `param_raw`.
#[expect(
    clippy::too_many_lines,
    clippy::cognitive_complexity,
    reason = "sound Java primitive, array, String, null, and nominal compatibility rules"
)]
fn arg_param_compat(
    index: &Workspace,
    registry: &Registry,
    call_file: FileId,
    callable: &IndexedCallable,
    arg_raw: &str,
    param_raw: &str,
) -> ArgCompat {
    let arg = arg_raw.trim();
    let param = param_raw.trim().trim_end_matches("...").trim();
    if param.is_empty() || param == "_" {
        return ArgCompat::Unknown;
    }
    // `<null>` never matches a primitive parameter, always matches any reference parameter.
    if arg == "<null>" {
        return if is_java_primitive(param) {
            ArgCompat::Incompatible
        } else {
            ArgCompat::Compatible
        };
    }
    // A lambda or method reference (`<lambda>` or `<lambda>:N`) passes only to a functional
    // interface: never to a primitive, an array, `Object`, a final JDK class, or a functional
    // interface whose single abstract method takes a different parameter count.
    if let Some(lambda_shape) = parse_lambda_arg_arity(arg) {
        let param_short = short_arg_type(param);
        if is_java_primitive(param)
            || param.ends_with("[]")
            || param_short == "Object"
            || is_final_jdk_type(&param_short)
        {
            return ArgCompat::Incompatible;
        }
        if let LambdaArgShape::Arity(actual_arity) = lambda_shape
            && let Some(expected_arity) =
                functional_interface_arity(index, registry, callable.file_id, param)
            && actual_arity != expected_arity
        {
            return ArgCompat::Incompatible;
        }
        return ArgCompat::Compatible;
    }
    // Exact string match (ignoring package prefix and generic arguments).
    let arg_norm = short_arg_type(arg);
    let param_norm = short_arg_type(param);
    let arg_short = arg_norm.as_ref();
    let param_short = param_norm.as_ref();
    if arg == param
        || (arg_short == param_short
            && !distinct_types(index, registry, (call_file, arg), (callable.file_id, param)))
    {
        return ArgCompat::Exact;
    }
    // A type parameter of the method takes any reference its bound takes (a primitive boxes
    // first); one of the owner's stands for the receiver's type argument, unknown here.
    let boxes = is_java_primitive(arg);
    if let Some(entry) = callable
        .type_params
        .iter()
        .find(|tp| type_param_name(tp) == param)
    {
        let fit = type_param_constraint(entry).map_or(ArgCompat::Compatible, |bound| {
            arg_param_compat(index, registry, call_file, callable, arg, bound)
                .min(ArgCompat::Compatible)
        });
        return if boxes {
            fit.min(ArgCompat::Loose)
        } else {
            fit
        };
    }
    if is_owner_type_param(index, callable, param) {
        return ArgCompat::Unknown;
    }
    if matches!(param_short, "Object") {
        return if boxes {
            ArgCompat::Loose
        } else {
            ArgCompat::Compatible
        };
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
            if arg_elem == param_elem
                || normalize_type_name(arg_elem) == normalize_type_name(param_elem)
            {
                return ArgCompat::Exact;
            }
            // Arrays are covariant in a reference element type, which never boxes (JLS 4.10.3).
            return match arg_param_compat(
                index, registry, call_file, callable, arg_elem, param_elem,
            ) {
                ArgCompat::Loose => ArgCompat::Incompatible,
                ArgCompat::Exact => ArgCompat::Compatible,
                fit @ (ArgCompat::Compatible | ArgCompat::Unknown | ArgCompat::Incompatible) => fit,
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
            return ArgCompat::Loose;
        }
        if arg != "boolean" && arg != "char" && param_short == "Number" {
            return ArgCompat::Loose;
        }
        if matches!(param_short, "Comparable" | "Serializable" | "Constable") {
            return ArgCompat::Loose;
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
            Some(prim) if prim == param || java_primitive_widens(prim, param) => ArgCompat::Loose,
            _ => ArgCompat::Incompatible,
        };
    }
    // Declared subtyping decides wherever it is known: the workspace's hierarchy, and the
    // library's as far as the adapter has it ([`Adapter::library_subtype`]).
    match nominal_subtype(index, registry, (call_file, arg), (callable.file_id, param)) {
        Some(true) => return ArgCompat::Compatible,
        Some(false) => return ArgCompat::Incompatible,
        None => {}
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
    // A final JDK parameter type (`put(String)`, `get(Class<?>)`, `q(Integer)`) accepts no
    // other reference type: no subclass of it exists (a primitive that boxes to it, and
    // `null`, were handled above). Only a type variable may stand for it.
    if is_final_jdk_type(param_short)
        && (!may_be_type_variable(arg_short)
            || matches!(index.lookup_type(call_file, arg), TypeLookup::Found(ids) if !ids.is_empty()))
    {
        return ArgCompat::Incompatible;
    }
    // Likewise a final JDK argument (`Integer`, `StringBuilder`) passes only to one of its
    // supertypes (or a type variable): `put(List<String>)` never takes an `Integer`.
    if is_final_jdk_type(arg_short) && !may_be_type_variable(param_short) {
        let supertypes: &[&str] = match arg_short {
            "Boolean" | "Character" => &["Comparable", "Serializable", "Constable"],
            "StringBuilder" | "StringBuffer" => {
                &["CharSequence", "Appendable", "Comparable", "Serializable"]
            }
            _ => &[
                "Number",
                "Comparable",
                "Serializable",
                "Constable",
                "ConstantDesc",
            ],
        };
        return if supertypes.contains(&param_short) {
            ArgCompat::Compatible
        } else {
            ArgCompat::Incompatible
        };
    }
    ArgCompat::Unknown
}

/// Whether the types written `arg` and `param`, of one simple name, are surely two types:
/// both are workspace declarations, or both are named by a path, and those differ
/// (`javax.lang.model.type.TypeVariable` and `java.lang.reflect.TypeVariable`).
fn distinct_types(
    index: &Workspace,
    registry: &Registry,
    (arg_file, arg): (FileId, &str),
    (param_file, param): (FileId, &str),
) -> bool {
    let place = |file: FileId, text: &str| -> (Vec<TypeId>, String) {
        let head = trim_fast(text.split(['<', '[']).next().unwrap_or(text));
        match index.lookup_type(file, head) {
            TypeLookup::Found(ids) if !ids.is_empty() => (ids, String::new()),
            TypeLookup::External { import_path } => (Vec::new(), import_path),
            TypeLookup::Found(_) | TypeLookup::NotFound => (
                Vec::new(),
                library_name(index, registry, file, head).replace(['/', '$'], "."),
            ),
        }
    };
    let (arg_ids, arg_path) = place(arg_file, arg);
    let (param_ids, param_path) = place(param_file, param);
    if arg_ids.is_empty() && param_ids.is_empty() {
        arg_path.contains('.') && param_path.contains('.') && arg_path != param_path
    } else {
        !arg_ids.is_empty()
            && !param_ids.is_empty()
            && !arg_ids.iter().any(|id| param_ids.contains(id))
    }
}

/// Whether `param` names a type parameter of the type declaring `callable` (`T` in a method
/// of `class Box<T>`): what it accepts is the receiver's type argument.
fn is_owner_type_param(index: &Workspace, callable: &IndexedCallable, param: &str) -> bool {
    callable.owner_type.as_deref().is_some_and(|owner| {
        owner_type_ids(index, callable.file_id, owner)
            .iter()
            .filter_map(|id| index.types.get(id.idx()))
            .any(|decl| {
                decl.type_params
                    .iter()
                    .any(|tp| type_param_name(tp) == param)
            })
    })
}

/// Whether a value of the class or interface type `arg` (as written in its file) is surely a
/// `param` (`Some(true)`) or surely not (`Some(false)`), by declared subtyping alone:
///
/// - a workspace type is one of its workspace supertypes, and of whatever its library
///   supertypes are ([`Adapter::library_subtype`]); with every supertype known and none of
///   them `param`, it is not one (a class that declares no `List` supertype is no `List`);
/// - a library type the adapter knows is never a workspace type, which no library extends.
///
/// `None` where a supertype's own hierarchy is unknown, or (for an interface) where the
/// adapter does not say that subtyping is declared (Go satisfies an interface structurally).
fn nominal_subtype(
    index: &Workspace,
    registry: &Registry,
    (arg_file, arg): (FileId, &str),
    (param_file, param): (FileId, &str),
) -> Option<bool> {
    let adapter = index
        .files
        .get(arg_file.idx())
        .and_then(|file| registry.by_id(file.language_id))?;
    let (param_name, param_ids) = match index.lookup_type(param_file, param) {
        TypeLookup::Found(ids) => (Cow::Borrowed(param), ids),
        TypeLookup::External { import_path } => (Cow::Owned(import_path), Vec::new()),
        TypeLookup::NotFound => (library_name(index, registry, param_file, param), Vec::new()),
    };
    library_side_subtype(
        (index, registry),
        adapter,
        (arg_file, arg),
        &param_name,
        &param_ids,
    )
}

/// The name a type written `text` in `file`, no workspace declaration, has for its
/// language's library data: the path of the import that binds it, else as written.
fn library_name<'text>(
    index: &Workspace,
    registry: &Registry,
    file: FileId,
    text: &'text str,
) -> Cow<'text, str> {
    // Already a library path (the origin of a typed library value).
    let head = trim_fast(text.split(['<', '[']).next().unwrap_or(text));
    if index
        .files
        .get(file.idx())
        .and_then(|indexed| registry.by_id(indexed.language_id))
        .is_some_and(|adapter| adapter.is_stdlib_import(head))
    {
        return Cow::Borrowed(head);
    }
    match super::types::classify_type_expr(index, registry, file, text) {
        ResolvedType::External {
            is_stdlib: _,
            origin,
            member: None,
        } if !origin.is_empty() => Cow::Owned(origin),
        ResolvedType::Internal(_)
        | ResolvedType::External {
            is_stdlib: _,
            origin: _,
            member: _,
        }
        | ResolvedType::Package(_)
        | ResolvedType::Union(_)
        | ResolvedType::Builtin
        | ResolvedType::InterfaceLiteral(_)
        | ResolvedType::Unknown => Cow::Borrowed(text),
    }
}

/// [`nominal_subtype`] with the parameter looked up: `param` is its library path, or its
/// written name when it is one of the workspace types `param_ids`.
fn library_side_subtype(
    (index, registry): (&Workspace, &Registry),
    adapter: &dyn Adapter,
    (arg_file, arg): (FileId, &str),
    param: &str,
    param_ids: &[TypeId],
) -> Option<bool> {
    let arg_ids = match index.lookup_type(arg_file, arg) {
        TypeLookup::Found(ids) if !ids.is_empty() => ids,
        TypeLookup::External { import_path } => {
            return library_arg_subtype(adapter, &import_path, param, param_ids);
        }
        TypeLookup::Found(_) | TypeLookup::NotFound => {
            let named = library_name(index, registry, arg_file, arg);
            return library_arg_subtype(adapter, &named, param, param_ids);
        }
    };
    if arg_ids.iter().any(|aid| {
        param_ids
            .iter()
            .any(|pid| aid == pid || is_workspace_subtype(index, *aid, *pid, 0))
    }) {
        return Some(true);
    }
    // What a type with no declared supertype is: nothing but the language's root type,
    // where subtyping is declared at all.
    let rootless = adapter.library_subtype("", param);
    let structural = rootless.is_none()
        && param_ids.iter().any(|pid| {
            index
                .types
                .get(pid.idx())
                .is_some_and(|decl| decl.kind == TypeKind::Interface)
        });
    let mut foreign = Vec::new();
    if structural || !foreign_bases((index, registry), &arg_ids, 0, &mut foreign) {
        return None;
    }
    let mut unknown = false;
    for base in &foreign {
        match adapter.library_subtype(base, param) {
            Some(true) => return Some(true),
            Some(false) => {}
            None => unknown = true,
        }
    }
    if unknown {
        return None;
    }
    if param_ids.is_empty() {
        rootless
    } else {
        Some(false)
    }
}

/// [`nominal_subtype`] of the library (or unplaced) type `arg`: its place under another
/// library type is the adapter's to say, and it is no workspace type once the adapter knows
/// its supertypes.
fn library_arg_subtype(
    adapter: &dyn Adapter,
    arg: &str,
    param: &str,
    param_ids: &[TypeId],
) -> Option<bool> {
    let known = adapter.library_subtype(arg, param);
    if param_ids.is_empty() {
        known
    } else {
        known.filter(|is_subtype| !is_subtype)
    }
}

/// Collects into `out` the supertypes of `ids` (walking workspace supertypes) that are not
/// workspace declarations, each by the import path it resolves to or as written. `false`
/// when the walk was cut short.
fn foreign_bases(
    (index, registry): (&Workspace, &Registry),
    ids: &[TypeId],
    depth: u8,
    out: &mut Vec<String>,
) -> bool {
    if depth > 8 {
        return false;
    }
    for (id, decl) in ids
        .iter()
        .filter_map(|id| index.types.get(id.idx()).map(|decl| (id, decl)))
    {
        for field in decl.fields.iter().filter(|field| field.name.is_none()) {
            match index.lookup_type(decl.file_id, &field.type_name) {
                TypeLookup::Found(found) => {
                    let bases: Vec<TypeId> = found.into_iter().filter(|base| base != id).collect();
                    if !foreign_bases((index, registry), &bases, depth.saturating_add(1), out) {
                        return false;
                    }
                }
                TypeLookup::External { import_path } => out.push(import_path),
                TypeLookup::NotFound => out.push(
                    library_name(index, registry, decl.file_id, &field.type_name).into_owned(),
                ),
            }
        }
    }
    true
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

/// Makes the call's edges (from `start`) certain again when the overloads that made them
/// [`PossibleReason::AmbiguousOverload`] ([`mark_inherited_overloads`]) are down to one
/// direct target once the argument count and types have ruled the others out: in a language
/// with overloading the call compiles against that one.
fn settle_single_overload(
    index: &Workspace,
    call: &IndexedCall,
    out: &mut ResolutionOutput,
    start: usize,
) {
    let overloading = index
        .files
        .get(call.file_id.idx())
        .is_some_and(|file| file.overloading);
    let Some(emitted) = out.edges.get_mut(start..) else {
        return;
    };
    let mut direct = emitted.iter().filter(|edge| {
        matches!(
            edge.dispatch,
            DispatchKind::Direct | DispatchKind::NonVirtual
        )
    });
    let single = direct.next().is_some() && direct.next().is_none();
    if !overloading || !single {
        return;
    }
    for edge in emitted {
        if edge.possible == Some(PossibleReason::AmbiguousOverload) {
            edge.possible = None;
        }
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
        // An edge through an opaque external value keeps its own, weaker reason.
        for edge in emitted
            .iter_mut()
            .filter(|edge| edge.possible != Some(PossibleReason::ExternalPassthrough))
        {
            edge.possible = Some(found);
        }
    }
}

/// The most stored function values followed one through another (`a.run = b.run`,
/// `b.run = c.run`, ..) from one call.
const MAX_VALUE_HOPS: usize = 16;

/// [`resolve_qualified_or_method`] for `call`, the call a stored function value stands for
/// (`foo.New` for `var New = foo.New`), written in `call.file_id`. A value that leads back to
/// itself (`f = b.f` in `a` and `f = a.f` in `b`, or an external test's `var New = foo.New`
/// beside `foo` itself) reaches nothing new the second time and is not followed again.
fn follow_function_value(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    qualifier: &str,
    package_values: &PackageValues<'_>,
    out: &mut ResolutionOutput,
) {
    let value = (call.file_id, format!("{qualifier}.{}", call.callee));
    let entered = FOLLOWED_VALUES.with_borrow_mut(|followed| {
        let fresh = followed.len() < MAX_VALUE_HOPS && !followed.contains(&value);
        if fresh {
            followed.push(value);
        }
        fresh
    });
    if !entered {
        return;
    }
    resolve_qualified_or_method(
        index,
        registry,
        caller_id,
        call,
        qualifier,
        package_values,
        out,
    );
    let _left = FOLLOWED_VALUES.with_borrow_mut(Vec::pop);
}

/// Stages 1–3: external imports, workspace package-qualified calls, and receiver methods.
#[expect(
    clippy::too_many_lines,
    clippy::cognitive_complexity,
    reason = "one linear dispatch over every receiver resolution outcome"
)]
fn resolve_qualified_or_method(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    qualifier: &str,
    package_values: &PackageValues<'_>,
    out: &mut ResolutionOutput,
) {
    if let Some(operator) = operator_trait_methods(&call.callee) {
        resolve_operator_call(index, registry, caller_id, call, qualifier, operator, out);
        return;
    }
    if let Some(methods) = operator_method_names(&call.callee) {
        resolve_operator_methods(
            index,
            registry,
            caller_id,
            call,
            qualifier,
            methods,
            package_values,
            out,
        );
        return;
    }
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
            Some(ResolvedType::External {
                is_stdlib,
                origin,
                member,
            }) if !value_qualifier => {
                // A generated function of the (not checked-in) generated module.
                if emit_generated_function(index, caller_id, call, qualifier, out) {
                    return;
                }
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
                // A call of the imported item itself (Starlark `load(.., "contains")` then
                // `contains()`, which the adapter spells `contains.contains()`) is the
                // origin's own function, not a member of it.
                let own_member = member.filter(|path| *path != call.callee);
                push_external(
                    index,
                    registry,
                    call,
                    caller_id,
                    (is_stdlib, &origin, own_member.as_deref()),
                    &call.callee,
                    out,
                );
                return;
            }
            Some(ResolvedType::Package(dir)) => {
                let reassignable = call_adapter(index, registry, call)
                    .is_some_and(Adapter::package_function_values_reassignable);
                if (reassignable
                    && emit_package_function_values(
                        index,
                        registry,
                        caller_id,
                        call,
                        &dir,
                        package_values,
                        out,
                    ))
                    || emit_module_qualified_call(
                        index,
                        registry,
                        caller_id,
                        call,
                        (qualifier, &dir),
                        package_values,
                        out,
                    )
                    || is_qualified_conversion(index, caller_id, call, qualifier, out)
                    || emit_scope_construction(index, caller_id, call, &dir, out)
                    || (!reassignable
                        && emit_package_function_values(
                            index,
                            registry,
                            caller_id,
                            call,
                            &dir,
                            package_values,
                            out,
                        ))
                    || has_double_colon
                        && emit_path_type_fallback(
                            index,
                            registry,
                            caller_id,
                            call,
                            qualifier,
                            package_values,
                            out,
                        )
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
                    package_values,
                    out,
                );
                return;
            }
            other => {
                import_hint = LookupHint::Known(other);
            }
        }
    }

    if emit_static_field_call(
        index,
        registry,
        caller_id,
        call,
        qualifier,
        package_values,
        out,
    ) || !shadowed_by_local
        && emit_default_export_member_call(index, caller_id, call, qualifier, out)
        || emit_merged_binding_call(
            index,
            registry,
            caller_id,
            call,
            qualifier,
            scoped_binding,
            package_values,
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
    let resolved_recv = resolve_path_or_expr_type_with_hints(
        index,
        registry,
        call.file_id,
        Some(caller_id),
        call.span,
        qualifier,
        is_path || path_like && !shadowed_by_local,
        RootHints::new(binding_hint, import_hint),
    );
    // A Python / Starlark literal receiver (`"/".join(..)`, `{}.get(..)`) is a builtin.
    let chain_type = if resolved_recv == ResolvedType::Unknown
        && is_dynamic_builtin_literal(index, call.file_id, qualifier)
    {
        ResolvedType::Builtin
    } else {
        resolved_recv
    };
    // A receiver its file's adapter typed only as far as another file's declarations: the
    // workspace finishes it. So it does where the chain names a stdlib type that surely
    // lacks the method, which is a misjudged receiver ([`push_external`]), and where it
    // names only the library call whose result the value is (`Vec.first.map_or`), which is
    // no type.
    let misjudged = match &chain_type {
        ResolvedType::External {
            is_stdlib: true,
            origin,
            member,
        } => {
            if member.as_deref().is_some_and(|path| path.contains('.')) {
                true
            } else {
                let (_, target) = external_boundary_name(
                    index,
                    registry,
                    call,
                    origin,
                    member.as_deref(),
                    &call.callee,
                );
                call_adapter(index, registry, call)
                    .is_some_and(|adapter| adapter.lacks_stdlib_member(&target))
            }
        }
        ResolvedType::Unknown => true,
        ResolvedType::Internal(_)
        | ResolvedType::Package(_)
        | ResolvedType::External {
            is_stdlib: _,
            origin: _,
            member: _,
        }
        | ResolvedType::Union(_)
        | ResolvedType::Builtin
        | ResolvedType::InterfaceLiteral(_) => false,
    };
    let recv_type = if misjudged && !is_path {
        deferred::receiver_type(index, registry, call).unwrap_or(chain_type)
    } else {
        chain_type
    };

    if call.callee == "#deref" {
        // A `*x` the adapter records in case `x` has a workspace `Deref` impl: any other
        // deref is the language's own, not a call.
        let start = out.edges.len();
        if let ResolvedType::Internal(inner) = recv_type
            && !inner.ids.is_empty()
            && let MethodLookup::Found(found) = index.find_type_methods(&inner.ids, "deref", 0)
        {
            let direct = prefer_trait_members(index, found);
            if !direct.is_empty() {
                emit_overload_set(index, registry, caller_id, call, &inner.ids, &direct, out);
            }
        }
        if out.edges.len() == start {
            out.suppressed.push(Suppression::BuiltinOperator);
        }
        return;
    }

    let builtin_receiver = matches!(recv_type, ResolvedType::Builtin);
    match recv_type {
        ResolvedType::External {
            is_stdlib,
            origin,
            member,
        } => {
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
            ) || emit_blanket_on_foreign_receiver(
                index,
                registry,
                caller_id,
                call,
                member.as_deref().or(ext_type_hint).or(Some(&origin)),
                out,
            ) || emit_wrapper_extension_methods(index, registry, caller_id, call, qualifier, out)
                || emit_fallible_ext_trait_method(index, registry, caller_id, call, out)
            {
                return;
            }
            push_external(
                index,
                registry,
                call,
                caller_id,
                (is_stdlib, &origin, member.as_deref()),
                &call.callee,
                out,
            );
        }
        ResolvedType::Package(dir) => {
            let reassignable = call_adapter(index, registry, call)
                .is_some_and(Adapter::package_function_values_reassignable);
            let resolved_pkg = (reassignable
                && emit_package_function_values(
                    index,
                    registry,
                    caller_id,
                    call,
                    &dir,
                    package_values,
                    out,
                ))
                || emit_module_qualified_call(
                    index,
                    registry,
                    caller_id,
                    call,
                    (qualifier, &dir),
                    package_values,
                    out,
                )
                || is_qualified_conversion(index, caller_id, call, qualifier, out)
                || emit_scope_construction(index, caller_id, call, &dir, out)
                || (!reassignable
                    && emit_package_function_values(
                        index,
                        registry,
                        caller_id,
                        call,
                        &dir,
                        package_values,
                        out,
                    ));
            if !resolved_pkg {
                push_unresolved(index, call, "unresolved package call", out);
            }
        }
        ResolvedType::Internal(inner) => {
            if let Some(rpc_method) = inner.generated_member.as_deref()
                && matches!(call.callee.as_str(), "future" | "with_call")
                && index.is_generated_reference(call.file_id, &inner.ids)
                && index
                    .files
                    .get(call.file_id.idx())
                    .is_some_and(|file| file.language_id == "python")
            {
                let possible = declared_in_several_files(index, &inner.ids)
                    .then_some(PossibleReason::AlternativeDefinition);
                let mut matched = false;
                for &id in &inner.ids {
                    for &rpc in index
                        .generated_rpcs
                        .get(&(id, "python".to_owned(), rpc_method.to_owned()))
                        .map_or(&[][..], Vec::as_slice)
                    {
                        out.edges.push(ResolvedEdge {
                            from: caller_id,
                            to: rpc,
                            dispatch: DispatchKind::Generated,
                            line: call.span.start_line,
                            possible,
                        });
                        matched = true;
                    }
                }
                if matched {
                    return;
                }
            }
            let before_edges = out.edges.len();
            let before_ext = out.externals.len();
            let before_unres = out.unresolved.len();
            emit_internal_method_call(
                index,
                registry,
                caller_id,
                call,
                (&inner.name, &inner.ids, &inner.type_args),
                package_values,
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
            emit_union_method_call(
                index,
                registry,
                caller_id,
                call,
                &members,
                package_values,
                out,
            );
        }
        ResolvedType::InterfaceLiteral(literal)
            if literal.methods.iter().any(|sig| sig.name == call.callee) =>
        {
            let start = out.edges.len();
            emit_literal_interface_dispatch(
                index,
                caller_id,
                call,
                literal.file_id,
                &literal.methods,
                out,
            );
            // No workspace type has every listed method: the value holds a type from outside,
            // whose method is unknown here, not absent.
            if out.edges.len() == start {
                push_unresolved(
                    index,
                    call,
                    "no workspace type implements the interface literal",
                    out,
                );
            }
        }
        ResolvedType::Builtin | ResolvedType::InterfaceLiteral(_) => {
            // A builtin receiver's own methods are not in the workspace; any other callee
            // (no extension method declares it) is reported, not dropped. A callee that is
            // also its own callback argument is resolved as a function value below (the Rust
            // adapter routes a bare call that a method name shadows that way, e.g. `stats(&low)`).
            if !emit_extension_methods(index, registry, caller_id, call, qualifier, None, out)
                && !emit_blanket_on_foreign_receiver(index, registry, caller_id, call, None, out)
                && !emit_wrapper_extension_methods(index, registry, caller_id, call, qualifier, out)
                && !call.callback_args().contains(&call.callee)
            {
                if builtin_receiver
                    && call_adapter(index, registry, call)
                        .is_some_and(|adapter| adapter.is_builtin_type_method(&call.callee))
                {
                    out.suppressed.push(Suppression::BuiltinOnBuiltinReceiver);
                } else {
                    push_unresolved(index, call, "method not found on receiver type", out);
                }
            }
        }
        ResolvedType::Unknown => {
            if emit_outer_chain(
                index,
                registry,
                caller_id,
                call,
                qualifier,
                package_values,
                out,
            ) {
                return;
            }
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
                    package_values,
                    out,
                );
                return;
            }
            // Namespace-qualified calls (e.g. C++ `sample::info`, `details::fmt_helper::...`).
            // Only a path names a namespace: a value receiver (`util->reset()`,
            // `store.Save()` on a parameter named like a package) never does.
            let ns_tail = qualifier.rsplit("::").next().unwrap_or(qualifier).trim();
            if is_path
                && emit_namespace_call(
                    index,
                    caller_id,
                    ns_tail,
                    &call.callee,
                    call.span.start_line,
                    out,
                )
            {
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
            let ctx = (call.file_id, Some(caller_id), call.span);
            // A module-scoped language's boundary keeps its module origin
            // ([`module_scoped_external`], applied to this unresolved call in `resolve_one`).
            if !is_path
                && !qualifier.is_empty()
                && let Some(origin) = call_adapter(index, registry, call)
                    .and_then(|adapter| adapter.universal_object_method_origin(&call.callee))
                && !declared_type_text(index, registry, ctx, qualifier, 0)
                    .is_some_and(|(_, ty)| is_java_primitive(ty.trim()))
            {
                push_external(
                    index,
                    registry,
                    call,
                    caller_id,
                    (true, origin, None),
                    &call.callee,
                    out,
                );
                return;
            }
            let may_be_external = !index.extends_external_type(&call.callee)
                && !index.runs_workspace_trait_method(&call.callee)
                && module_scoped_external(index, registry, caller_id, call).is_none();
            let head = may_be_external
                .then(|| external_chain_head(index, registry, ctx, qualifier, 0))
                .flatten();
            // A method of a value external code produced, whose type is unknown
            // (`re.compile("x").match`, Go `os.Stdout.Stat`, a local or package variable
            // assigned from one): no id names a real type and no workspace source could, so
            // the call is a step of an opaque external chain ([`opaque`]).
            let known_value = head
                .as_ref()
                .is_some_and(|found| !matches!(found.value, None | Some(HeadValue::Variable)));
            // A builtin-named method no workspace callable declares, on a receiver only the
            // walk below would trace to external code, stays the suppression it was.
            let builtin_only = head.is_none()
                && is_builtin_method_call(index, registry, call)
                && !same_language_declares(index, call, qualifier);
            if may_be_external && !known_value && !builtin_only {
                let found =
                    opaque::receiver(index, registry, call, caller_id, qualifier).or_else(|| {
                        let only_head = head.as_ref()?;
                        opaque::from_head(
                            index,
                            registry,
                            call,
                            (only_head.is_stdlib, &only_head.origin, &only_head.tail),
                        )
                    });
                if let Some(value) = found {
                    opaque::emit(index, registry, caller_id, call, &value, out);
                    return;
                }
            }
            if let Some(ExternalHead {
                is_stdlib,
                origin,
                tail,
                value: _,
            }) = head.filter(|_| known_value)
            {
                // Named by the chain it runs on (`re.compile.match.span`), never as the
                // origin's own function (`re.span`).
                // Its first step is the member the origin's own module may declare
                // (`core` + `Formatter.debug_struct` -> `core::fmt.Formatter`).
                let joined = format!("{}.{}", tail.trim_start_matches('.'), call.callee);
                let path = joined.trim_start_matches('.');
                let (member, rest) = path
                    .split_once('.')
                    .map_or((None, path), |(first, rest)| (Some(first), rest));
                push_external(
                    index,
                    registry,
                    call,
                    caller_id,
                    (is_stdlib, &origin, member),
                    rest,
                    out,
                );
            } else if is_builtin_method_call(index, registry, call) {
                if same_language_declares(index, call, qualifier) {
                    // Most likely the standard library's method (`push`, `len`), but a
                    // workspace method of that name could be the target: kept apart from
                    // [`UNKNOWN_RECEIVER_TYPE`] so consumers can count or filter it.
                    push_unresolved(index, call, BUILTIN_NAME_UNTYPED_RECEIVER, out);
                } else {
                    // A builtin-named method (`append`, `get`) on an untyped receiver that no
                    // workspace callable declares runs outside the workspace.
                    out.suppressed
                        .push(Suppression::BuiltinNameNoWorkspaceMethod);
                }
            } else {
                push_unresolved(index, call, UNKNOWN_RECEIVER_TYPE, out);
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

/// Whether the [`is_element_accessor`] `name`, called on an external container, hands back
/// another external view or wrapper of its elements (a stream, iterator, key or value view),
/// never an element itself: a method called on its result is the library's
/// (`ds.stream().count()`, `m.values().forEach(..)`). Element-returning accessors (`get`,
/// `next`, `unwrap`) and `collect` (which may build a workspace type) are not views.
fn returns_view(name: &str) -> bool {
    matches!(
        name,
        "stream"
            | "values"
            | "keys"
            | "items"
            | "entrySet"
            | "iter"
            | "iter_mut"
            | "into_iter"
            | "map"
            | "flatMap"
            | "filter"
    )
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

/// Whether `root` is a module alias of `file_id` for the whole module `origin`
/// (`import datetime as dt`): a chain on it (`dt.date(..)`) names the origin's own members.
fn aliases_whole_module(index: &Workspace, file_id: FileId, root: &str, origin: &str) -> bool {
    index.files.get(file_id.idx()).is_some_and(|file| {
        file.imports.iter().any(|import| {
            !import.is_glob
                && import.symbol.is_none()
                && import.alias.as_deref() == Some(root)
                && import.path == origin
        })
    })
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
) -> Option<ExternalHead> {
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
            .any(|name| {
                is_element_accessor(name) && !returns_view(name)
                    || index.runs_workspace_trait_method(name)
            });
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
    if let ResolvedType::External {
        is_stdlib,
        origin,
        member,
    } = root_type
    {
        if has_blocking_tail(chain) {
            return None;
        }
        // `io/metrics/client/Counter` spells the origin itself, and a binding (`b` of type
        // `Directory.Builder`) is named by its origin type; any other root (`Command`, from
        // `std::process`) is a member of the origin. A root typed by a member of its origin
        // (`c` of type `http.Client`, `Command` imported from `std::process`) is named by it.
        let spelled = root.replace(['/', '$'], ".");
        let is_local = find_binding_in_scope(index, file_id, caller, span, root).is_some();
        let (tail, start) = if let Some(path) = member.filter(|path| {
            !origin
                .strip_suffix(path.as_str())
                .is_some_and(|head| head.is_empty() || head.ends_with(['.', '/', ':', '$']))
        }) {
            // A local of that type holds a value; the imported name itself is a member.
            let start = if is_local {
                HeadValue::Value
            } else {
                HeadValue::Member
            };
            (format!(".{path}{stripped}"), start)
        } else if spelled == origin || aliases_whole_module(index, file_id, root, &origin) {
            (stripped.into_owned(), HeadValue::Module)
        } else if is_local {
            (stripped.into_owned(), HeadValue::Value)
        } else {
            (format!(".{root}{stripped}"), HeadValue::Member)
        };
        let value = external_steps(index, registry, file_id, (root_name, rest), Some(start));
        return Some(ExternalHead {
            is_stdlib,
            origin,
            tail,
            value,
        });
    }
    if let ResolvedType::Internal(inner) = &root_type {
        if index.is_generated_reference(file_id, &inner.ids) {
            if has_blocking_tail(chain) {
                return None;
            }
            if let Some(mut spec_rest) = inner.name.strip_prefix(generated::WRAPPED_PREFIX) {
                let first_callee = stripped
                    .strip_prefix('.')
                    .unwrap_or(&stripped)
                    .split(['.', '('])
                    .next()
                    .unwrap_or("");
                if first_callee.is_empty() {
                    return None;
                }
                while let Some((layer, next)) = generated::split_layer(spec_rest) {
                    if layer.transparent && layer.yield_of(first_callee) == generated::Yield::Opaque
                    {
                        spec_rest = next;
                        continue;
                    }
                    if matches!(
                        layer.yield_of(first_callee),
                        generated::Yield::Inner { extra_slots: _ }
                    ) {
                        return None;
                    }
                    let value = external_steps(
                        index,
                        registry,
                        file_id,
                        (layer.type_name, rest),
                        Some(HeadValue::Value),
                    );
                    return Some(ExternalHead {
                        is_stdlib: layer.is_stdlib,
                        origin: layer.origin.to_owned(),
                        tail: format!(".{}{stripped}", layer.type_name),
                        value,
                    });
                }
                return match generated::target_of(spec_rest) {
                    generated::Target::Name(name) => Some(ExternalHead {
                        is_stdlib: false,
                        origin: format!("generated::{name}"),
                        tail: stripped.into_owned(),
                        value: Some(HeadValue::Value),
                    }),
                    generated::Target::Message(_)
                    | generated::Target::Builtin
                    | generated::Target::Nothing => None,
                };
            }
            return Some(ExternalHead {
                is_stdlib: false,
                origin: format!("generated::{}", inner.name),
                tail: stripped.into_owned(),
                value: Some(HeadValue::Value),
            });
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
        // An element of an external collection (`for key in os.environ`) is no member of it:
        // `key.startswith` is not `ext::os.environ.startswith`. Nor is a Go call's other
        // result its value: `err` in `f, err := os.Open(p)` is not an `os.File`.
        if let BindingSource::CallReturn {
            expr: _,
            return_index: 1..,
        } = binding.source
            && index
                .files
                .get(file_id.idx())
                .is_some_and(|file| file.language_id == "go")
        {
            return None;
        }
        let (BindingSource::CallReturn {
            expr,
            return_index: _,
        }
        | BindingSource::FieldAccess { expr }
        | BindingSource::Alias { target: expr }) = &binding.source
        else {
            return None;
        };
        let head = external_chain_head(
            index,
            registry,
            (file_id, caller, span),
            expr,
            depth.saturating_add(1),
        )?;
        return Some(head.then(index, registry, file_id, rest, &stripped));
    }
    // An imported workspace module-level binding (`from pkg.logger import logger` where
    // `pkg/logger.py` defines `logger = logging.getLogger("pkg")`).
    let (target_file, target_span, target_expr) =
        imported_module_binding_expr(index, file_id, root)?;
    let head = external_chain_head(
        index,
        registry,
        (target_file, None, target_span),
        &target_expr,
        depth.saturating_add(1),
    )?;
    Some(head.then(index, registry, file_id, rest, &stripped))
}

/// What an untyped receiver chain's external head ([`external_chain_head`]) names: the
/// boundary's origin and the member path its call is named by, and what the chain's value
/// is ([`external_steps`]): `None` when a step's type is unknown (a method's result, a
/// field of a value), so no boundary id may be built from the path.
struct ExternalHead {
    /// Whether the origin is the standard library's.
    is_stdlib: bool,
    /// The external module (or type) the chain starts from.
    origin: String,
    /// The member path after the origin, call arguments dropped.
    tail: String,
    /// What the value the chain reaches is, or `None` when its type is unknown.
    value: Option<HeadValue>,
}

impl ExternalHead {
    /// The head of a chain that continues with `rest` (stripped: `stripped`) on this head's
    /// value (a local bound to it).
    fn then(
        self,
        index: &Workspace,
        registry: &Registry,
        file_id: FileId,
        rest: &str,
        stripped: &str,
    ) -> Self {
        Self {
            is_stdlib: self.is_stdlib,
            value: external_steps(index, registry, file_id, ("", rest), self.value),
            tail: format!("{}{stripped}", self.tail),
            origin: self.origin,
        }
    }
}

/// What a step of an untyped external receiver chain reaches.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum HeadValue {
    /// An external module (`os`, `os.path` in a language whose module members may be modules).
    Module,
    /// A name a module declares, reached without a call: a type or function (`Command`,
    /// `compile` imported from `re`), whose static members a path names.
    Member,
    /// A value of a known external type (`c` of type `http.Client`, `Path("a")`).
    Value,
    /// A package variable or constant of unknown type (Go `os.Stdout`).
    Variable,
}

/// What the steps `rest` (`.compile("x")`, `::new()`, `.URL`) reach from a chain value
/// `start` (named `root`, when a call may follow it directly), or `None` once a step's type is unknown: the result of a method or function call
/// (other than a constructor, [`Adapter::capitalized_calls_construct`]), a field of a value,
/// or a member of a package variable. Steps typed by the adapter never reach here (the
/// receiver was typed); a call on what this returns as `None` or [`HeadValue::Variable`] is
/// reported as [`METHOD_ON_UNTYPED_EXTERNAL_VALUE`] rather than named by its access path.
fn external_steps(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    (root, rest): (&str, &str),
    start: Option<HeadValue>,
) -> Option<HeadValue> {
    let adapter = index
        .files
        .get(file_id.idx())
        .and_then(|file| registry.by_id(file.language_id));
    let namespaces = adapter.is_none_or(Adapter::external_module_members_are_namespaces);
    let constructs = adapter.is_some_and(Adapter::capitalized_calls_construct);
    let mut value = start?;
    let mut last_name: Option<&str> = Some(root).filter(|name| !name.is_empty());
    let bytes = rest.as_bytes();
    let mut idx = 0_usize;
    while let Some(&byte) = bytes.get(idx) {
        match byte {
            b'.' | b':' => {
                let name_start = idx
                    .saturating_add(1)
                    .saturating_add(usize::from(bytes.get(idx.saturating_add(1)) == Some(&b':')));
                let len = rest
                    .get(name_start..)
                    .unwrap_or_default()
                    .find(|ch: char| !(ch.is_alphanumeric() || matches!(ch, '_' | '$')))
                    .unwrap_or_else(|| rest.len().saturating_sub(name_start));
                let name = rest
                    .get(name_start..name_start.saturating_add(len))
                    .unwrap_or_default();
                idx = name_start.saturating_add(len).max(idx.saturating_add(1));
                if name.is_empty() {
                    continue;
                }
                value = match value {
                    HeadValue::Module if namespaces || byte == b':' => HeadValue::Module,
                    HeadValue::Module => HeadValue::Variable,
                    HeadValue::Member => HeadValue::Member,
                    HeadValue::Value | HeadValue::Variable => return None,
                };
                last_name = Some(name);
            }
            b'(' | b'[' | b'<' => {
                let close = matching_close(rest, idx)?;
                if byte == b'(' {
                    let called = last_name.unwrap_or_default();
                    let construct = constructs
                        && called.chars().next().is_some_and(char::is_uppercase)
                        && matches!(value, HeadValue::Module | HeadValue::Member);
                    if !construct {
                        return None;
                    }
                    value = HeadValue::Value;
                } else if byte == b'[' {
                    return None;
                } else {
                    // Type arguments (`::<T>`) change nothing.
                }
                idx = close.saturating_add(1);
            }
            _ => idx = idx.saturating_add(1),
        }
    }
    Some(value)
}

/// Index of the bracket closing the one opening at `open` in `text` (string literals
/// skipped), or `None` when it is unbalanced.
fn matching_close(text: &str, open: usize) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut depth = 0_u32;
    let mut quote: Option<u8> = None;
    let mut escaped = false;
    for (idx, &byte) in bytes.iter().enumerate().skip(open) {
        if let Some(delim) = quote {
            if escaped {
                escaped = false;
            } else if byte == b'\\' {
                escaped = true;
            } else if byte == delim {
                quote = None;
            } else {
                // Inside the literal.
            }
            continue;
        }
        match byte {
            b'"' | b'\'' | b'`' => quote = Some(byte),
            b'(' | b'[' | b'<' | b'{' => depth = depth.saturating_add(1),
            b')' | b']' | b'>' | b'}' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(idx);
                }
            }
            _ => {}
        }
    }
    None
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
) -> Option<ExternalHead> {
    let (is_stdlib, origin, member, dot_idx) = find_external_or_generated_prefix(
        index,
        registry,
        (file_id, caller, span),
        chain,
        root_type,
        has_blocking_tail,
    )?;
    let raw_suffix = chain.get(dot_idx..)?;
    let suffix = strip_call_args(raw_suffix);
    // A workspace field or method result is a value; its own fields are untyped.
    let value = if origin.starts_with("generated::") {
        Some(HeadValue::Value)
    } else {
        external_steps(
            index,
            registry,
            file_id,
            ("", raw_suffix),
            Some(HeadValue::Value),
        )
    };
    // The member path the prefix reached its origin through leads the tail.
    Some(ExternalHead {
        is_stdlib,
        origin,
        tail: member.map_or_else(
            || suffix.clone().into_owned(),
            |path| format!(".{path}{suffix}"),
        ),
        value,
    })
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
/// (`is_builtin_method`). Only on a receiver typed as a builtin, or on an untyped one when no
/// workspace callable of the language declares the name ([`same_language_declares`]), is
/// such a call left out of the unresolved list.
fn is_builtin_method_call(index: &Workspace, registry: &Registry, call: &IndexedCall) -> bool {
    index
        .files
        .get(call.file_id.idx())
        .and_then(|file| registry.by_id(file.language_id))
        .is_some_and(|adapter| adapter.is_builtin_method(&call.callee))
}

/// Whether a workspace member of the call's language may be what the member call
/// `qualifier.callee()` runs: a method named like the callee, or a function named by the
/// member path (`api.get` for a TS object-literal member, `paths.join` for a Starlark struct
/// member) of the qualifier or its last segment.
fn same_language_declares(index: &Workspace, call: &IndexedCall, qualifier: &str) -> bool {
    let Some(language) = index
        .files
        .get(call.file_id.idx())
        .map(|file| file.language_id)
    else {
        return false;
    };
    let of_language = |cid: &CallableId| {
        index.callables.get(cid.idx()).filter(|callable| {
            !callable.is_initializer
                && index
                    .files
                    .get(callable.file_id.idx())
                    .is_some_and(|file| file.language_id == language)
        })
    };
    if index
        .callables_named(&call.callee)
        .into_iter()
        .flatten()
        .filter_map(of_language)
        .any(|callable| callable.owner_type.is_some())
    {
        return true;
    }
    let tail = qualifier.rsplit(['.', ':']).next().unwrap_or(qualifier);
    [qualifier, tail].iter().any(|owner| {
        index
            .callables_named(&format!("{owner}.{}", call.callee))
            .into_iter()
            .flatten()
            .any(|cid| of_language(cid).is_some())
    })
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
    package_values: &PackageValues<'_>,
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
        emit_internal_method_call(
            index,
            registry,
            caller_id,
            call,
            (owner, &ids, &[]),
            package_values,
            out,
        );
    } else if let Some(ResolvedType::External {
        is_stdlib,
        origin,
        member: field_member,
    }) = match_file_import(index, registry, field_file, &clean_type_path(&field_type))
    {
        // `static final String NamespaceXml` (`Parser.java`): `java.lang.String`.
        push_external(
            index,
            registry,
            call,
            caller_id,
            (is_stdlib, &origin, field_member.as_deref()),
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
    package_values: &PackageValues<'_>,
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
            member: _,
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
    emit_internal_method_call(
        index,
        registry,
        caller_id,
        call,
        (&name, &ids, &[]),
        package_values,
        out,
    );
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
    let Some(caller_file) = index
        .callables
        .get(caller_id.idx())
        .and_then(|caller| index.files.get(caller.file_id.idx()))
    else {
        return false;
    };
    let family = uhdiff_index::language_family(caller_file.language_id);
    let mut matched = false;
    for &cid in cids {
        if let Some(callable) = index.callables.get(cid.idx())
            && callable.owner_type.is_none()
            && callable_visible_from(index, callable, caller_file.id)
            && index.files.get(callable.file_id.idx()).is_some_and(|file| {
                file.package.as_deref() == Some(namespace)
                    && uhdiff_index::language_family(file.language_id) == family
            })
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
    package_values: &PackageValues<'_>,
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
            if let ResolvedType::External {
                is_stdlib,
                origin,
                member: ext_member,
            } = member
            {
                let start = out.externals.len();
                push_external(
                    index,
                    registry,
                    call,
                    caller_id,
                    (*is_stdlib, origin, ext_member.as_deref()),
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
            package_values,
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

/// Whether the member `call` names on the workspace type `iface` can only be one a supertype
/// outside the workspace declares: neither `iface` nor a workspace supertype declares it,
/// while a library supertype does or may ([`foreign_base_member`]), in a language whose
/// subtyping is declared ([`Adapter::library_subtype`] answers for a declaration without
/// supertypes). Its boundary is that supertype's method (`save` of a repository interface
/// extending a library's `CrudRepository`), not the workspace type's.
fn member_of_library_supertype(
    index: &Workspace,
    registry: &Registry,
    call: &IndexedCall,
    iface: TypeId,
) -> bool {
    let adapter = call_adapter(index, registry, call);
    adapter.is_some_and(|lang| lang.library_subtype("", "").is_some())
        && !declares(index, iface, call)
        && matches!(
            index.find_type_methods(&[iface], &call.callee, 0),
            MethodLookup::NotFound
        )
        && foreign_base_member(index, adapter, &[iface], &call.callee, 0) != ForeignMember::Absent
}

/// Whether, in Java, the receiver's static type `iface` surely has no member named
/// `call.callee`: neither it nor a workspace supertype declares one, no supertype outside
/// the workspace may ([`foreign_base_member`]), and it is not `java.lang.Object`'s
/// ([`Adapter::provided_method_trait`]). javac rejects such a call, so the receiver was typed
/// wrongly (a field of a type parameter read through its bound) and no implementer's method
/// of that name is its target.
fn lacks_member_statically(
    index: &Workspace,
    registry: &Registry,
    call: &IndexedCall,
    iface: TypeId,
) -> bool {
    let adapter = call_adapter(index, registry, call);
    let java = index
        .files
        .get(call.file_id.idx())
        .is_some_and(|file| file.language_id == "java");
    java && adapter.is_none_or(|lang| lang.provided_method_trait(&call.callee).is_none())
        && !declares(index, iface, call)
        && matches!(
            index.find_type_methods(&[iface], &call.callee, 0),
            MethodLookup::NotFound
        )
        && foreign_base_member(index, adapter, &[iface], &call.callee, 0) == ForeignMember::Absent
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
        if impls.is_empty() || lacks_member_statically(index, registry, call, *iface) {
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
/// workspace implementer the value holds an external type: the caller reports the call
/// unresolved.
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
    clippy::cognitive_complexity,
    reason = "sequential fallback chain for internal receiver method resolution"
)]
fn emit_internal_method_call(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    (owner, ids, owner_type_args): (&str, &[TypeId], &[(FileId, String)]),
    package_values: &PackageValues<'_>,
    out: &mut ResolutionOutput,
) {
    if index.is_generated_reference(call.file_id, ids) {
        if let Some(lang) = index
            .files
            .get(call.file_id.idx())
            .map(|file| file.language_id)
            && index.generated_extras.role_of(ids, lang, owner)
                == Some(GeneratedRole::ServerInterface)
        {
            emit_server_interface_call(
                index,
                registry,
                caller_id,
                call,
                (owner, ids),
                package_values,
                out,
            );
            return;
        }
        emit_generated_member(index, registry, caller_id, call, (owner, ids), out);
        return;
    }
    if emit_checked_in_stub_call(index, caller_id, call, ids, out) {
        return;
    }
    if call.is_field_call {
        push_unresolved(index, call, "call through a function-typed field", out);
        return;
    }
    let (mut found_direct, external_embed) = if ids.is_empty() {
        (owner_methods(index, owner, ids, &call.callee), None)
    } else {
        let lookup = call_adapter(index, registry, call).map_or_else(
            || index.find_type_methods(ids, &call.callee, 0),
            |adapter| {
                index.find_type_methods_matching(ids, &call.callee, 0, &|base, method| {
                    adapter.external_base_member(base, method)
                })
            },
        );
        match lookup {
            MethodLookup::Found(found) => (found, None),
            MethodLookup::ExternalEmbed {
                import_path,
                type_name,
            } => (Vec::new(), Some((import_path, type_name))),
            MethodLookup::NotFound => (Vec::new(), None),
        }
    };
    // Private members are not inherited (JLS 8.2): a bare call that may still reach an
    // enclosing class or a static import skips a supertype's private method, so the search
    // moves outward ([`emit_outer_member`]).
    if !call.outer_receivers().is_empty() {
        found_direct.retain(|cid| {
            index.callables.get(cid.idx()).is_none_or(|callable| {
                callable.visibility != Visibility::File
                    || ids.iter().any(|id| {
                        index.types.get(id.idx()).is_some_and(|decl| {
                            callable.owner_type.as_deref() == Some(decl.name.as_str())
                        })
                    })
            })
        });
    }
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
    let direct = prefer_inherent_methods(
        index,
        registry,
        call,
        prefer_trait_members(index, compatible),
    );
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
                        package_values,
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
            let elem_direct = prefer_inherent_methods(
                index,
                registry,
                call,
                prefer_trait_members(index, elem_compatible),
            );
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
            registry,
            call,
            caller_id,
            (is_stdlib, &import_path, Some(short)),
            &call.callee,
            out,
        );
        return;
    }

    // Go builtin `error` interface promotion: a struct embedding `error` satisfies `.Error()`.
    if call.callee == "Error" && type_embeds_builtin_error(index, owner, ids) {
        out.suppressed.push(Suppression::BuiltinOnBuiltinReceiver);
        return;
    }

    // Abstract interface method with no workspace implementation: a labelled boundary. A
    // Java interface surely without the member names no such method, and one that has it
    // only from a library supertype names that supertype's (below).
    if !ids.iter().any(|id| {
        lacks_member_statically(index, registry, call, *id)
            || member_of_library_supertype(index, registry, call, *id)
    }) && push_interface_boundary(index, caller_id, call, ids, out)
    {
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
        // Whatever function the field holds is only known at run time.
        push_unresolved(index, call, "call through a function-typed field", out);
        return;
    }

    if emit_constructor_or_inherited(index, registry, caller_id, call, (owner, ids), out) {
        return;
    }

    let mut matched_struct_binding = false;
    for &tid in ids {
        let Some(decl) = index.types.get(tid.idx()) else {
            continue;
        };
        if decl.kind != TypeKind::Struct {
            continue;
        }
        let Some(file) = index.files.get(decl.file_id.idx()) else {
            continue;
        };
        let binding_name = format!("{}.{}", decl.name, call.callee);
        matched_struct_binding |= emit_package_function_values_named(
            index,
            registry,
            caller_id,
            call,
            &file.rel_path,
            &binding_name,
            package_values,
            out,
        );
    }
    if matched_struct_binding {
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

/// A call of a generated free function through its module (Go
/// `userpb.NewUserServiceClient(conn)`, [`GeneratedRole::Function`]): a labelled
/// [`ExternalKind::Generated`] boundary named by the service it belongs to. `false` when
/// `qualifier.callee` is no generated function.
fn emit_generated_function(
    index: &Workspace,
    caller_id: CallableId,
    call: &IndexedCall,
    qualifier: &str,
    out: &mut ResolutionOutput,
) -> bool {
    if index.generated_types.is_empty() {
        return false;
    }
    let name = format!("{qualifier}.{}", call.callee);
    let mut ids = index.lookup_generated_as(call.file_id, &name, GeneratedRole::Function);
    if ids.is_empty() {
        // A registration function (`pb.RegisterFooServer(s, impl)`) is one too.
        ids = index.lookup_generated_as(call.file_id, &name, GeneratedRole::Registrar);
    }
    if ids.is_empty() {
        // A generated type called through its module constructs it (Python
        // `user_pb2_grpc.UserServiceStub(channel)`, `user_pb2.GetUserRequest(id = 1)`).
        ids = index.lookup_generated(call.file_id, &name);
    }
    let Some(decl) = ids.first().and_then(|id| index.types.get(id.idx())) else {
        return false;
    };
    // A package-level function of the generated package, beside the service, not in it:
    // `proto/user.proto::user.v1.NewUserServiceClient`.
    let target = match decl.qualified_name.split_once("::") {
        Some((file, path)) => match path.rsplit_once('.') {
            Some((package, _)) => format!("{file}::{package}.{}", call.callee),
            None => format!("{file}::{}", call.callee),
        },
        None => format!("{}.{}", decl.qualified_name, call.callee),
    };
    out.externals.push(ExternalHit {
        from: caller_id,
        id: format!("ext::generated::{target}"),
        kind: ExternalKind::Generated,
        origin: decl.qualified_name.clone(),
        target,
        line: call.span.start_line,
        dispatch: DispatchKind::Direct,
        possible: None,
    });
    true
}

/// A call of an rpc "method" on a checked-in generated client stub that declares no such
/// method (a Python `FooStub`, whose rpcs are attributes its `__init__` assigns): a
/// [`DispatchKind::Generated`] edge to the rpc, as on the stub when it is not checked in.
/// `false` when `ids` are no such stub or declare a method `call.callee` themselves.
fn emit_checked_in_stub_call(
    index: &Workspace,
    caller_id: CallableId,
    call: &IndexedCall,
    ids: &[TypeId],
    out: &mut ResolutionOutput,
) -> bool {
    let extras = &index.generated_extras;
    if extras.counterparts.is_empty() || ids.is_empty() {
        return false;
    }
    let Some(lang) = index
        .files
        .get(call.file_id.idx())
        .map(|file| file.language_id)
    else {
        return false;
    };
    let mut declared: Vec<TypeId> = Vec::new();
    for id in ids {
        let Some(found) = extras.counterparts.get(id) else {
            return false;
        };
        declared.extend(found);
    }
    declared.sort_unstable();
    declared.dedup();
    if !matches!(
        index.find_type_methods(ids, &call.callee, 0),
        MethodLookup::NotFound
    ) {
        return false;
    }
    let possible = declared_in_several_files(index, &declared)
        .then_some(PossibleReason::AlternativeDefinition);
    let start = out.edges.len();
    for id in &declared {
        let key = (*id, lang.to_owned(), call.callee.clone());
        for &rpc in index.generated_rpcs.get(&key).into_iter().flatten() {
            out.edges.push(ResolvedEdge {
                from: caller_id,
                to: rpc,
                dispatch: DispatchKind::Generated,
                line: call.span.start_line,
                possible,
            });
        }
    }
    out.edges.len() > start
}

/// A member call on a value still inside a layer of the generator's runtime library (the
/// wrapped value `spec`, [`generated::WRAPPED_PREFIX`]: a stream handle, a future, a
/// `Result`): a boundary on that runtime type (`ext::google.golang.org/grpc.
/// ServerStreamingClient.Recv`), never a member of the message it carries. `Some(name)`
/// hands back the generated name whose member the call is instead, when every layer is
/// see-through and none yields the member (`""`: the value's own declarations).
fn emit_wrapped_member<'spec>(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    spec: &'spec str,
    out: &mut ResolutionOutput,
) -> Option<&'spec str> {
    let mut rest = spec;
    while let Some((layer, inner)) = generated::split_layer(rest) {
        if layer.transparent && layer.yield_of(&call.callee) == generated::Yield::Opaque {
            rest = inner;
            continue;
        }
        push_external(
            index,
            registry,
            call,
            caller_id,
            (layer.is_stdlib, layer.origin, Some(layer.type_name)),
            &call.callee,
            out,
        );
        return None;
    }
    match generated::target_of(rest) {
        generated::Target::Name(name) => Some(name),
        generated::Target::Message(text) => {
            if !text.is_empty() && index.lookup_generated(call.file_id, text).is_empty() {
                push_unresolved(index, call, METHOD_ON_UNTYPED_EXTERNAL_VALUE, out);
                None
            } else {
                Some("")
            }
        }
        generated::Target::Builtin => {
            out.suppressed.push(Suppression::BuiltinOnBuiltinReceiver);
            None
        }
        generated::Target::Nothing => {
            push_unresolved(index, call, METHOD_ON_UNTYPED_EXTERNAL_VALUE, out);
            None
        }
    }
}

/// Dispatches a call through a generated server interface receiver (`s.local.SplitBlob(...)`
/// on Go `pb.FooServer`) directly to the resolved service implementations via
/// [`DispatchKind::DynamicDispatch`], or to a clean generated boundary when no workspace
/// implementation exists (never routing through `generated_rpcs`).
fn emit_server_interface_call(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    (owner, ids): (&str, &[TypeId]),
    package_values: &PackageValues<'_>,
    out: &mut ResolutionOutput,
) {
    let caller_is_test = index
        .files
        .get(call.file_id.idx())
        .is_some_and(|file| file.is_test);
    let links = package_values.service_links(index, registry);
    let mut targets: BTreeMap<CallableId, Option<PossibleReason>> = BTreeMap::new();
    let mut prod_implementors: BTreeSet<TypeId> = BTreeSet::new();
    for (&(implementor, service), &possible) in &links.found {
        if !ids.contains(&service) {
            continue;
        }
        if !caller_is_test && is_test_type(index, implementor) {
            continue;
        }
        if !is_test_type(index, implementor) {
            let _: bool = prod_implementors.insert(implementor);
        }
        for method in service_handler_methods(index, implementor, &call.callee) {
            let is_proto = index
                .callables
                .get(method.idx())
                .and_then(|callable| index.files.get(callable.file_id.idx()))
                .is_some_and(|file| file.language_id == "proto");
            if is_proto {
                continue;
            }
            let slot = targets.entry(method).or_insert(possible);
            if possible.is_none() {
                *slot = None;
            }
        }
    }
    if !targets.is_empty() {
        let multiple_prod = prod_implementors.len() > 1;
        for (method, base_possible) in targets {
            let possible = base_possible
                .or_else(|| multiple_prod.then_some(PossibleReason::DispatchNoEvidence));
            out.edges.push(ResolvedEdge {
                from: caller_id,
                to: method,
                dispatch: DispatchKind::DynamicDispatch,
                line: call.span.start_line,
                possible,
            });
        }
        return;
    }
    let (_, value_ids) = generated_value(index, registry, call.file_id, owner, ids);
    let boundary_ids = if value_ids.is_empty() {
        ids
    } else {
        value_ids.as_ref()
    };
    let Some(decl) = boundary_ids
        .first()
        .and_then(|id| index.types.get(id.idx()))
    else {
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
        dispatch: DispatchKind::Direct,
        possible: None,
    });
}

/// A member call on a generated value (a proto message or gRPC stub seen from another
/// language; `owner` names the value, [`crate::types::generated_value`]): a
/// [`DispatchKind::Generated`] edge to the rpc a stub method invokes; for a value inside a
/// runtime layer, that layer's boundary ([`emit_wrapped_member`]); else a labelled
/// [`ExternalKind::Generated`] boundary; never unresolved. When the type is declared in more
/// than one `.proto` file (a vendored copy), the rpc edges are `possible`
/// ([`PossibleReason::AlternativeDefinition`]).
fn emit_generated_member(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    (owner, declared_ids): (&str, &[TypeId]),
    out: &mut ResolutionOutput,
) {
    let (value, value_ids) = generated_value(index, registry, call.file_id, owner, declared_ids);
    let ids = value_ids.as_ref();
    if let Some(spec) = value.strip_prefix(generated::WRAPPED_PREFIX)
        && emit_wrapped_member(index, registry, caller_id, call, spec, out).is_none()
    {
        return;
    }
    let lang = index
        .files
        .get(call.file_id.idx())
        .map_or_default(|file| file.language_id.to_owned());
    let suppress_rpc = index
        .generated_extras
        .role_of(ids, &lang, owner)
        .is_some_and(|role| matches!(role, GeneratedRole::Server | GeneratedRole::ServerInterface));
    if !suppress_rpc && !index.generated_rpcs.is_empty() {
        let possible =
            declared_in_several_files(index, ids).then_some(PossibleReason::AlternativeDefinition);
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
                    possible,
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
        dispatch: DispatchKind::Direct,
        possible: None,
    });
}

/// Links each proto rpc to the workspace methods implementing it: methods of a type whose
/// base is a generated *server* base ([`GeneratedRole::Server`]: Java `FooGrpc.FooImplBase`,
/// Go `UnimplementedFooServer`, Rust `foo_server::Foo`), or of a workspace subtype of such a
/// type, named like one of that base's generated rpc methods. A type that only embeds or
/// extends a client stub (a Go `struct{ pb.FooClient }` decorator) implements nothing. The
/// methods come from every file that declares them (Go handlers split across a package,
/// C++ out-of-line definitions). When the base names a service declared twice (a vendored
/// copy of the `.proto`), each edge is `possible` ([`PossibleReason::AlternativeDefinition`]).
///
/// A method set alone proves nothing (a client-side facade has the same rpc-shaped
/// methods), so an implementation needs evidence that the type serves the rpcs:
/// - its base, or a base of a supertype, is a generated server base
///   ([`declared_service_bases`]);
/// - a value of it is converted to the generated server interface
///   ([`GeneratedExtras::server_evidence`]: Go `var _ pb.FooServer = (*T)(nil)`);
/// - a value of it is passed to the service's registration function
///   ([`registered_service_values`]: Go `pb.RegisterFooServer(s, impl)`, Python
///   `add_FooServicer_to_server(impl, server)`).
///
/// Only where a service has no such implementation at all does a type that merely has the
/// method set become a `possible` one ([`structural_service_candidates`]).
///
/// Each edge's line is the rpc's own first line (the edge leaves the rpc, and no call site
/// in the `.proto` file makes it, as for an `override` edge). The pass also adds the edge
/// from each checked-in generated client stub method to its rpc
/// ([`GeneratedExtras::stub_methods`]), so a stub committed to the workspace still leads
/// to the rpc and on to its implementations.
/// Computes service implementations for generated services across declaration bases, server
/// evidence, registration calls, and structural Go fallback candidates.
fn compute_service_links(index: &Workspace, registry: &Registry) -> ServiceLinks {
    let mut links = ServiceLinks::default();
    if index.generated_rpcs.is_empty() {
        return links;
    }
    declared_service_bases(index, &mut links);
    for &(service, implementor) in &index.generated_extras.server_evidence {
        links.add(index, implementor, &[service], None);
    }
    registered_service_values(index, registry, &mut links);
    structural_service_candidates(index, &mut links);
    links
}

/// Links generated `.proto` RPCs to their workspace server implementations and stub methods.
fn link_generated_services(index: &Workspace, registry: &Registry, out: &mut ResolutionOutput) {
    if index.generated_rpcs.is_empty() {
        return;
    }
    let links = compute_service_links(index, registry);

    // Each service's generated method names per language, with the rpcs they stand for.
    let mut methods: BTreeMap<(TypeId, &str), Vec<RpcMethod<'_>>> = BTreeMap::new();
    #[expect(
        clippy::iter_over_hash_type,
        reason = "collected into an ordered map; the edges are sorted below"
    )]
    for ((service, lang, method), rpcs) in &index.generated_rpcs {
        methods
            .entry((*service, lang.as_str()))
            .or_default()
            .push((method.as_str(), rpcs.as_slice()));
    }
    let declared_rpcs: FxHashSet<CallableId> =
        index.generated_rpcs.values().flatten().copied().collect();
    let start = out.edges.len();
    for (&(implementor, service), &possible) in &links.found {
        let Some(lang) = index
            .types
            .get(implementor.idx())
            .and_then(|decl| index.files.get(decl.file_id.idx()))
            .map(|file| file.language_id)
        else {
            continue;
        };
        for &(name, rpcs) in methods.get(&(service, lang)).into_iter().flatten() {
            for method in service_handler_methods(index, implementor, name) {
                // A handler the type leaves to its generated base is found on the base's
                // declaration: the rpc itself, which implements nothing.
                if declared_rpcs.contains(&method) {
                    continue;
                }
                for &rpc in rpcs {
                    let Some(declared) = index.callables.get(rpc.idx()) else {
                        continue;
                    };
                    out.edges.push(ResolvedEdge {
                        from: rpc,
                        to: method,
                        dispatch: DispatchKind::Generated,
                        line: declared.span.start_line,
                        possible,
                    });
                }
            }
        }
    }
    #[expect(
        clippy::iter_over_hash_type,
        reason = "the pass's edges are sorted below"
    )]
    for (&stub, rpcs) in &index.generated_extras.stub_methods {
        let Some(declared) = index.callables.get(stub.idx()) else {
            continue;
        };
        let several = rpcs.len() > 1;
        for &rpc in rpcs {
            out.edges.push(ResolvedEdge {
                from: stub,
                to: rpc,
                dispatch: DispatchKind::Generated,
                line: declared.span.start_line,
                possible: several.then_some(PossibleReason::AlternativeDefinition),
            });
        }
    }
    // The tables above are hash maps: order the pass's edges by what they connect.
    if let Some(added) = out.edges.get_mut(start..) {
        added.sort_unstable_by_key(|edge| (edge.from, edge.to, edge.line));
    }
    let mut seen: FxHashSet<(CallableId, CallableId)> = FxHashSet::default();
    let mut at = 0_usize;
    out.edges.retain(|edge| {
        let keep = at < start || seen.insert((edge.from, edge.to));
        at = at.saturating_add(1);
        keep
    });
}

/// A generated method name of a service, with the rpcs it stands for.
type RpcMethod<'index> = (&'index str, &'index [CallableId]);

/// [`RpcMethod`], its name interned.
type RpcSymbol<'index> = (SymId, &'index [CallableId]);

/// Whether `id`'s declaring file is marked as test code.
fn is_test_type(index: &Workspace, id: TypeId) -> bool {
    index
        .types
        .get(id.idx())
        .and_then(|decl| index.files.get(decl.file_id.idx()))
        .is_some_and(|file| file.is_test)
}

/// The workspace types found to implement generated services, with why each holds only
/// possibly (`None`: certainly). Evidence of any kind makes a link certain, whatever was
/// recorded before.
#[derive(Debug, Default)]
struct ServiceLinks {
    /// `(implementing type, service declaration)` -> why only possible.
    found: BTreeMap<(TypeId, TypeId), Option<PossibleReason>>,
    /// Services with at least one non-test (`!is_test_type`) implementation.
    prod_services: BTreeSet<TypeId>,
}

impl ServiceLinks {
    /// Records that `implementor` implements `services` (one declaration, or the copies of
    /// one declared in several files: then each link is
    /// [`PossibleReason::AlternativeDefinition`] at best).
    fn add(
        &mut self,
        index: &Workspace,
        implementor: TypeId,
        services: &[TypeId],
        unproven: Option<PossibleReason>,
    ) {
        let possible = unproven.or_else(|| {
            declared_in_several_files(index, services)
                .then_some(PossibleReason::AlternativeDefinition)
        });
        let prod = !is_test_type(index, implementor);
        for &service in services {
            let slot = self.found.entry((implementor, service)).or_insert(possible);
            if possible.is_none() {
                *slot = None;
            }
            if prod {
                let _: bool = self.prod_services.insert(service);
            }
        }
    }

    /// Whether any non-test type certainly or possibly implements `service`.
    fn serves_in_production(&self, service: TypeId) -> bool {
        self.prod_services.contains(&service)
    }
}

/// The methods of `implementor` named `name` that handle an rpc: its own, or, when it
/// declares none, the ones it gets from a workspace type it embeds or extends (a Go server
/// whose handlers an embedded struct declares). Never a static method.
fn service_handler_methods(index: &Workspace, implementor: TypeId, name: &str) -> Vec<CallableId> {
    let own: Vec<CallableId> = index
        .methods_of(implementor, name)
        .map_or_else(Vec::new, <[CallableId]>::to_vec);
    let found = if own.is_empty() {
        match index.find_type_methods(&[implementor], name, 0) {
            MethodLookup::Found(found) => found,
            MethodLookup::ExternalEmbed {
                import_path: _,
                type_name: _,
            }
            | MethodLookup::NotFound => Vec::new(),
        }
    } else {
        own
    };
    found
        .into_iter()
        .filter(|method| !is_static_callable(index, *method))
        .collect()
}

/// Service implementations by declaration: a type whose base is a generated *server* base
/// ([`GeneratedRole::Server`]: Java `FooGrpc.FooImplBase`, Go `UnimplementedFooServer`, Rust
/// `foo_server::Foo`, Python `FooServicer`, C++ `Foo::Service`), and each workspace subtype of
/// it. A type that only embeds or extends a client stub (a Go `struct{ pb.FooClient }`
/// decorator) implements nothing.
fn declared_service_bases(index: &Workspace, links: &mut ServiceLinks) {
    for decl in &index.types {
        if decl.kind == TypeKind::Interface {
            continue;
        }
        let mut services: Vec<TypeId> = decl
            .fields
            .iter()
            .filter(|field| field.name.is_none())
            .flat_map(|base| {
                index
                    .lookup_generated_as(decl.file_id, &base.type_name, GeneratedRole::Server)
                    .into_iter()
                    .chain(index.lookup_generated_as(
                        decl.file_id,
                        &base.type_name,
                        GeneratedRole::ServerInterface,
                    ))
            })
            .collect();
        if services.is_empty() {
            continue;
        }
        services.sort_unstable();
        services.dedup();
        for implementor in type_and_subtypes(index, decl.id) {
            if index
                .types
                .get(implementor.idx())
                .is_some_and(|sub| sub.kind == TypeKind::Interface)
            {
                continue;
            }
            links.add(index, implementor, &services, None);
        }
    }
}

/// Service implementations by registration: the type of the value a call hands to a
/// generated registration function ([`GeneratedRole::Registrar`]: Go
/// `pb.RegisterFooServer(s, impl)`, Python `add_FooServicer_to_server(impl, server)`), or to
/// a generic one right after the service's descriptor ([`GeneratedRole::Descriptor`]: Go
/// `s.RegisterService(&pb.Foo_ServiceDesc, impl)`). The extractor records such a call's
/// arguments ([`IndexedCall::arg_types`]) as types or `#expr:` chains
/// ([`ARG_EXPR_PREFIX`]), typed here as a receiver would be: a constructor's result, a
/// local, a field. A value whose static type is a workspace interface registers whichever
/// type implements that interface: certainly where a conversion is evidenced, else possibly.
/// A value typed only as the generated server interface says nothing new.
fn registered_service_values(index: &Workspace, registry: &Registry, links: &mut ServiceLinks) {
    let extras = &index.generated_extras;
    if extras.registrar_names.is_empty() {
        return;
    }
    for call in &index.calls {
        let args = call.arg_types();
        if args.is_empty() {
            continue;
        }
        let Some(lang) = index
            .files
            .get(call.file_id.idx())
            .map(|file| file.language_id)
        else {
            continue;
        };
        let by_registrar = extras
            .registrar_names
            .contains(call.callee.as_str())
            .then(|| {
                let name = call.qualifier.as_deref().map_or_else(
                    || call.callee.clone(),
                    |qual| format!("{qual}.{}", call.callee),
                );
                let found =
                    index.lookup_generated_as(call.file_id, &name, GeneratedRole::Registrar);
                let at = found.iter().find_map(|service| {
                    let key = (*service, lang.to_owned(), call.callee.clone());
                    extras.impl_args.get(&key).copied()
                });
                (found, at)
            });
        let (mut services, mut position): (Vec<TypeId>, Option<u32>) =
            by_registrar.unwrap_or_default();
        if position.is_none() {
            for (at, arg) in args.iter().enumerate() {
                let Some(text) = arg.as_deref() else {
                    continue;
                };
                let named = text
                    .strip_prefix(ARG_EXPR_PREFIX)
                    .unwrap_or(text)
                    .trim_start_matches(['&', '*']);
                if !extras
                    .registrar_names
                    .contains(uhdiff_index::generated_face(named))
                {
                    continue;
                }
                services =
                    index.lookup_generated_as(call.file_id, named, GeneratedRole::Descriptor);
                if !services.is_empty() {
                    position = u32::try_from(at.saturating_add(1)).ok();
                    break;
                }
            }
        }
        let Some(text) = position
            .and_then(|at| args.get(usize::try_from(at).ok()?))
            .and_then(Option::as_deref)
        else {
            continue;
        };
        if services.is_empty() {
            continue;
        }
        services.sort_unstable();
        services.dedup();
        let resolved = text.strip_prefix(ARG_EXPR_PREFIX).map_or_else(
            || super::types::classify_type_expr(index, registry, call.file_id, text),
            |expr| {
                resolve_path_or_expr_type(
                    index,
                    registry,
                    call.file_id,
                    call.enclosing_callable,
                    call.span,
                    expr,
                    false,
                )
            },
        );
        let mut implementors = Vec::new();
        registered_types(index, call.file_id, &resolved, &mut implementors);
        for (implementor, possible) in implementors {
            links.add(index, implementor, &services, possible);
        }
    }
}

/// The workspace types a registered value of static type `resolved` may be, each with why
/// only possibly: the type itself for a concrete one; for a workspace interface, its
/// implementers ([`Workspace::dispatch_possible`]) and declared subtypes.
fn registered_types(
    index: &Workspace,
    file_id: FileId,
    resolved: &ResolvedType,
    out: &mut Vec<(TypeId, Option<PossibleReason>)>,
) {
    match resolved {
        ResolvedType::Internal(inner) => {
            if index.is_generated_reference(file_id, &inner.ids)
                || inner.name.starts_with(generated::WRAPPED_PREFIX)
            {
                return;
            }
            for &id in &inner.ids {
                let Some(decl) = index.types.get(id.idx()) else {
                    continue;
                };
                // A checked-in generated server interface is the generated one.
                if index.generated_extras.counterparts.contains_key(&id) {
                    continue;
                }
                if decl.kind == TypeKind::Interface {
                    let mut seen: BTreeSet<TypeId> = BTreeSet::new();
                    for &implementer in index.interface_impl_ids.get(&id).into_iter().flatten() {
                        if index
                            .types
                            .get(implementer.idx())
                            .is_some_and(|ty_decl| ty_decl.kind == TypeKind::Interface)
                        {
                            continue;
                        }
                        if seen.insert(implementer) {
                            out.push((implementer, index.dispatch_possible(id, implementer)));
                        }
                    }
                    #[expect(
                        clippy::iter_over_hash_type,
                        reason = "deduplicated into BTreeSet for ServiceLinks"
                    )]
                    for &(iface, implementer) in &index.dispatch_evidence {
                        if iface == id
                            && index
                                .types
                                .get(implementer.idx())
                                .is_some_and(|ty_decl| ty_decl.kind != TypeKind::Interface)
                            && seen.insert(implementer)
                        {
                            out.push((implementer, None));
                        }
                    }
                    for sub in type_and_subtypes(index, id).into_iter().skip(1) {
                        if index
                            .types
                            .get(sub.idx())
                            .is_some_and(|ty_decl| ty_decl.kind != TypeKind::Interface)
                            && seen.insert(sub)
                        {
                            out.push((sub, None));
                        }
                    }
                } else {
                    out.push((id, None));
                }
            }
        }
        ResolvedType::Union(members) => {
            for member in members {
                registered_types(index, file_id, member, out);
            }
        }
        ResolvedType::Package(_)
        | ResolvedType::External {
            is_stdlib: _,
            origin: _,
            member: _,
        }
        | ResolvedType::Builtin
        | ResolvedType::InterfaceLiteral(_)
        | ResolvedType::Unknown => {}
    }
}

/// Go, for a service nothing in the workspace is evidenced to implement
/// ([`link_generated_services`]): a workspace type that satisfies the service's generated
/// `FooServer` interface structurally (a server registered somewhere the workspace does not
/// show, or through a value the resolver cannot type). The type has a method for every rpc
/// of the service, one of them taking a generated (proto) parameter and none a
/// `grpc.CallOption` (a client wrapper's signature), and it holds no client of the service:
/// a type with a `pb.FooClient` field forwards the rpcs, it does not serve them. Nothing
/// proves the type is registered, so the link is `possible`
/// ([`PossibleReason::DispatchNoEvidence`]), as for other structural implementations
/// without evidence.
fn structural_service_candidates(index: &Workspace, links: &mut ServiceLinks) {
    // Each Go service's rpc methods, interned: a method name no type has rules it out.
    let grouped: BTreeMap<TypeId, Vec<RpcMethod<'_>>> = index
        .generated_rpcs
        .iter()
        .filter(|((_, lang, _), _)| lang == "go")
        .fold(BTreeMap::new(), |mut acc, ((service, _, method), rpcs)| {
            acc.entry(*service)
                .or_insert_with(Vec::new)
                .push((method.as_str(), rpcs.as_slice()));
            acc
        });
    let services: Vec<(TypeId, Vec<RpcSymbol<'_>>)> = grouped
        .into_iter()
        .filter(|(service, _)| !links.serves_in_production(*service))
        .filter_map(|(service, mut methods)| {
            methods.sort_unstable_by(|left, right| left.0.cmp(right.0));
            let syms: Option<Vec<RpcSymbol<'_>>> = methods
                .into_iter()
                .map(|(name, rpcs)| Some((index.interner.get(name)?, rpcs)))
                .collect();
            Some((service, syms?))
        })
        .collect();
    if services.is_empty() {
        return;
    }
    for (pos, decl) in index.types.iter().enumerate() {
        let is_go = index
            .files
            .get(decl.file_id.idx())
            .is_some_and(|file| file.language_id == "go");
        let embeds_generated = decl.fields.iter().any(|field| {
            field.name.is_none()
                && !index
                    .lookup_generated(decl.file_id, &field.type_name)
                    .is_empty()
        });
        let Ok(raw_id) = u32::try_from(pos) else {
            continue;
        };
        let type_id = TypeId(raw_id);
        let Some(own) = index.methods_of_type.get(type_id.idx()) else {
            continue;
        };
        if !is_go
            || decl.kind == TypeKind::Interface
            || embeds_generated
            || own.is_empty()
            || is_test_type(index, type_id)
        {
            continue;
        }
        // The services whose client the type holds, in a named or an embedded field.
        let held: Vec<TypeId> = decl
            .fields
            .iter()
            .flat_map(|field| {
                index.lookup_generated_as(decl.file_id, &field.type_name, GeneratedRole::Client)
            })
            .collect();
        for (service, methods) in &services {
            if held.contains(service) || !methods.iter().all(|(sym, _)| own.contains(sym)) {
                continue;
            }
            // Every rpc has a handler: a method of its name taking what the rpc is sent.
            let (mut handles_all, mut client_shaped) = (true, false);
            for &(sym, rpcs) in methods {
                let candidates = index
                    .type_methods
                    .get(&(type_id, sym))
                    .map_or(&[][..], Vec::as_slice);
                let mut handles = false;
                for callable in candidates
                    .iter()
                    .filter_map(|method| index.callables.get(method.idx()))
                {
                    handles |= rpcs
                        .iter()
                        .any(|rpc| takes_rpc_request(index, callable, *service, *rpc));
                    client_shaped |= callable
                        .param_types
                        .iter()
                        .any(|param| param.ends_with("CallOption"));
                }
                handles_all &= handles;
            }
            if !handles_all || client_shaped {
                continue;
            }
            links.add(
                index,
                type_id,
                &[*service],
                Some(PossibleReason::DispatchNoEvidence),
            );
        }
    }
}

/// Whether the Go method `method` takes what a handler of `rpc` (of `service`) is handed:
/// the rpc's own request message (`req *pb.FindRequest`: the message of that `.proto`
/// package, not one that shares its name), or the rpc's stream (`pb.Foo_BarServer`, or a
/// `grpc.*StreamingServer[..]` over the request message). A method that merely shares the
/// rpc's name (`Resolver.Resolve(ctx, imageName string, ..)`) handles nothing.
fn takes_rpc_request(
    index: &Workspace,
    method: &IndexedCallable,
    service: TypeId,
    rpc: CallableId,
) -> bool {
    let Some(declared) = index.callables.get(rpc.idx()) else {
        return false;
    };
    let Some(request) = declared.param_types.first() else {
        return false;
    };
    let TypeLookup::Found(mut messages) = index.lookup_type(declared.file_id, request) else {
        return false;
    };
    // The request as written names the message's package (`kythe.proto.FindRequest`): a
    // message of that name in another package (`metadata.FindRequest`) is not it.
    messages.retain(|id| {
        index.types.get(id.idx()).is_some_and(|message| {
            let package = index
                .files
                .get(message.file_id.idx())
                .and_then(|file| file.package.as_deref())
                .unwrap_or("");
            let qualified = if package.is_empty() {
                format!(".{}", message.name)
            } else {
                format!(".{package}.{}", message.name)
            };
            let expected = if request.starts_with('.') {
                request.to_owned()
            } else {
                format!(".{request}")
            };
            qualified == expected || qualified.ends_with(&expected)
        })
    });
    if messages.is_empty() {
        return false;
    }
    let short = request.rsplit('.').next().unwrap_or(request);
    method.param_types.iter().any(|param| {
        let named = index.lookup_generated(method.file_id, param);
        if named.iter().any(|id| messages.contains(id)) || named.contains(&service) {
            return true;
        }
        param
            .split_once("StreamingServer[")
            .is_some_and(|(_, args)| {
                args.split([',', ']', ' ', '*', '.'])
                    .any(|word| word == short)
            })
    })
}

/// `id` and its workspace subtypes, transitively, in discovery order without repeats.
fn type_and_subtypes(index: &Workspace, id: TypeId) -> Vec<TypeId> {
    let mut out = vec![id];
    let mut cursor = 0_usize;
    while let Some(&current) = out.get(cursor) {
        cursor = cursor.saturating_add(1);
        for &sub in index.subtypes.get(&current).map_or(&[][..], Vec::as_slice) {
            if !out.contains(&sub) {
                out.push(sub);
            }
        }
    }
    out
}

/// Whether the generated declarations `ids` come from more than one file (the same `.proto`
/// declarations checked in twice, e.g. a vendored copy).
fn declared_in_several_files(index: &Workspace, ids: &[TypeId]) -> bool {
    let mut files = ids
        .iter()
        .filter_map(|id| index.types.get(id.idx()).map(|decl| decl.file_id));
    files
        .next()
        .is_some_and(|first| files.any(|other| other != first))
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
                    // A more-derived method of the same parameters overrides it
                    // ([`param_overrides_inherited`]); an erased `_` parameter could be either.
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
                                            param_overrides_inherited(
                                                index,
                                                ids,
                                                (base, callable),
                                                (derived, got),
                                                want,
                                            )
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

/// Whether the parameter `got` of the more-derived method `derived` stands where the
/// parameter `want` of the method `inherited` (declared by the supertype `base` of `ids`)
/// does, as an override's must (JLS 8.4.2, 8.4.8.1):
///
/// - where `want` is a type parameter of the inherited method, the override declares one of
///   its own there, or (not generic itself) takes the erasure of its bound: `g(String)` is
///   a different method from `<T extends Number> g(T)`, an overload beside it;
/// - where `want` is a type parameter of `base`, `got` is the argument the receiver's
///   supertype clauses give it (`extends Base<Integer>`); with none written (a raw
///   supertype) any reference type may stand there;
/// - otherwise the same type ([`param_type_overrides`]).
fn param_overrides_inherited(
    index: &Workspace,
    ids: &[TypeId],
    (base, inherited): (&IndexedType, &IndexedCallable),
    (derived, got): (&IndexedCallable, &str),
    want: &str,
) -> bool {
    let none = BTreeSet::new();
    if let Some(entry) = inherited
        .type_params
        .iter()
        .find(|tp| type_param_name(tp) == want)
    {
        return derived
            .type_params
            .iter()
            .any(|tp| type_param_name(tp) == got)
            || (!is_java_primitive(got)
                && param_type_overrides(
                    got,
                    type_param_constraint(entry).unwrap_or("Object"),
                    &none,
                ));
    }
    if let Some(at) = base
        .type_params
        .iter()
        .position(|tp| type_param_name(tp) == want)
    {
        return !is_java_primitive(got)
            && supertype_args(index, ids, base.id, &[], 0).is_none_or(|args| {
                args.get(at).is_some_and(|arg| {
                    // An argument that is the subtype's own type parameter (`Sub<T extends
                    // Date> extends Base<T>`) also stands as the erasure of its bound, which
                    // is any reference type where the declaration records none.
                    let own = ids
                        .iter()
                        .filter_map(|id| index.types.get(id.idx()))
                        .flat_map(|decl| &decl.type_params)
                        .find(|tp| type_param_name(tp) == arg);
                    param_type_overrides(got, arg, &none)
                        || own.is_some_and(|tp| {
                            type_param_constraint(tp)
                                .is_none_or(|bound| param_type_overrides(got, bound, &none))
                        })
                })
            });
    }
    let generics: BTreeSet<&str> = inherited
        .type_params
        .iter()
        .chain(&base.type_params)
        .map(|param| generic_name(param))
        .collect();
    !(is_java_primitive(got) && want == "_") && param_type_overrides(got, want, &generics)
}

/// The type arguments that `ids`, or a workspace supertype on the way, write for their
/// workspace supertype `target` (`extends Base<Integer>` gives `["Integer"]`), with the type
/// parameters of the types walked through replaced by their own arguments (`env`). `None`
/// when the clause that names `target` writes none.
pub(crate) fn supertype_args(
    index: &Workspace,
    ids: &[TypeId],
    target: TypeId,
    env: &[(String, String)],
    depth: u8,
) -> Option<Vec<String>> {
    if depth > 8 {
        return None;
    }
    for decl in ids.iter().filter_map(|id| index.types.get(id.idx())) {
        for field in decl.fields.iter().filter(|field| field.name.is_none()) {
            let TypeLookup::Found(bases) = index.lookup_type(decl.file_id, &field.type_name) else {
                continue;
            };
            let mut args: Vec<String> = Vec::new();
            for_each_bracket_arg(&field.type_name, |arg| {
                args.push(
                    env.iter()
                        .find(|(param, _)| param == arg)
                        .map_or_else(|| arg.to_owned(), |(_, bound)| bound.clone()),
                );
            });
            if bases.contains(&target) {
                return (!args.is_empty()).then_some(args);
            }
            for base in bases {
                let Some(base_decl) = index.types.get(base.idx()) else {
                    continue;
                };
                let base_env: Vec<(String, String)> = base_decl
                    .type_params
                    .iter()
                    .map(|param| type_param_name(param).to_owned())
                    .zip(args.iter().cloned())
                    .collect();
                if let Some(found) =
                    supertype_args(index, &[base], target, &base_env, depth.saturating_add(1))
                {
                    return Some(found);
                }
            }
        }
    }
    None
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
/// from a workspace type to the first of [`IndexedCall::outer_receivers`] (enclosing
/// classes, then statically imported types) whose workspace hierarchy declares it.
///
/// A supertype the workspace cannot list, of `this` or of a receiver passed over, is asked
/// whether it has the name ([`foreign_base_member`]). When none can, the edges are certain.
/// When one surely declares it (a JDK base: `TimerTask.cancel`), that inherited method is
/// the call's boundary and nothing further out is searched. When one may (a library base
/// whose members cannot be known), the edges found are possible and no boundary is invented
/// for the base. A receiver that is not a workspace type is a statically imported external
/// class: when no workspace receiver declares the name, the single such class is the call's
/// boundary (possible when a base may hide it), and two or more leave it unresolved.
#[expect(
    clippy::too_many_lines,
    reason = "outer enclosing receiver and static external import lookup"
)]
fn emit_outer_member(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    ids: &[TypeId],
    out: &mut ResolutionOutput,
) -> bool {
    let adapter = call_adapter(index, registry, call);
    let mut shadow = foreign_base_member(index, adapter, ids, &call.callee, 0);
    let mut external: Vec<ExternalOrigin> = Vec::new();
    for receiver in call.outer_receivers() {
        // A class that surely inherits the name is the one searched (JLS 15.12.1: the
        // innermost enclosing class with a member of the name, whatever its parameters):
        // no class further out, and no static import, is looked at.
        if matches!(shadow, ForeignMember::Declared(_)) {
            break;
        }
        let outer_ids = owner_type_ids(index, call.file_id, receiver);
        if outer_ids.is_empty() {
            let origin = external_origin(index, registry, call, call.file_id, receiver);
            if !external.contains(&origin) {
                external.push(origin);
            }
            continue;
        }
        let targets = prefer_compatible_overloads(
            index,
            registry,
            &outer_ids,
            call,
            owner_methods(index, receiver, &outer_ids, &call.callee),
        );
        if targets.is_empty() {
            shadow = shadow.or(foreign_base_member(
                index,
                adapter,
                &outer_ids,
                &call.callee,
                0,
            ));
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
        if shadow != ForeignMember::Absent {
            mark_externally_shadowed(out, before, narrowed);
        }
        return true;
    }
    match (&shadow, external.as_slice()) {
        (ForeignMember::Declared(base), _) => {
            push_inherited_external(index, registry, caller_id, call, base, out);
            true
        }
        // Only a base can hold the name: the inherited-method boundary decides it.
        (ForeignMember::Unknown | ForeignMember::Absent, []) => false,
        (_, [(is_stdlib, origin, member)]) => {
            let first = out.externals.len();
            push_external(
                index,
                registry,
                call,
                caller_id,
                (*is_stdlib, origin, member.as_deref()),
                &call.callee,
                out,
            );
            if shadow == ForeignMember::Unknown {
                for hit in out.externals.get_mut(first..).into_iter().flatten() {
                    hit.possible = Some(PossibleReason::ExternalShadowing);
                }
            }
            true
        }
        (_, [_, _, ..]) => {
            let first = out.externals.len();
            for (is_stdlib, origin, member) in &external {
                push_external(
                    index,
                    registry,
                    call,
                    caller_id,
                    (*is_stdlib, origin, member.as_deref()),
                    &call.callee,
                    out,
                );
            }
            for hit in out.externals.get_mut(first..).into_iter().flatten() {
                hit.possible = Some(PossibleReason::ExternalShadowing);
            }
            if out.externals.len() == first {
                push_unresolved(
                    index,
                    call,
                    if shadow == ForeignMember::Unknown {
                        "name imported on demand from several external types, or inherited from an \
                         external base"
                    } else {
                        "name imported on demand from several external types"
                    },
                    out,
                );
            }
            true
        }
    }
}

/// Pushes the boundary of the method `call` inherits from the external base `base` (a
/// dotted path, as [`ForeignMember::Declared`] holds it), classified by the call's adapter.
fn push_inherited_external(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    base: &str,
    out: &mut ResolutionOutput,
) {
    let is_stdlib = call_adapter(index, registry, call)
        .is_some_and(|adapter| adapter.is_stdlib_qualifier(base));
    push_external(
        index,
        registry,
        call,
        caller_id,
        (is_stdlib, base, None),
        &call.callee,
        out,
    );
}

/// An external boundary's `(is_stdlib, origin, member)`, as [`push_external`] takes it.
type ExternalOrigin = (bool, String, Option<String>);

/// The external type `name` (as written in `file_id`) names: through the file's import of
/// it when it has one (Java's `org/mockito/Mockito` key is imported as `org.mockito.Mockito`),
/// otherwise `name` itself, classified by the call's adapter.
fn external_origin(
    index: &Workspace,
    registry: &Registry,
    call: &IndexedCall,
    file_id: FileId,
    name: &str,
) -> ExternalOrigin {
    if let Some(ResolvedType::External {
        is_stdlib,
        origin,
        member,
    }) = match_file_import(index, registry, file_id, name)
    {
        return (is_stdlib, origin, member);
    }
    let is_stdlib = call_adapter(index, registry, call)
        .is_some_and(|adapter| adapter.is_stdlib_qualifier(name));
    (is_stdlib, name.to_owned(), None)
}

/// Resolves a call on a chain rooted at a member of the implicit `this` that `this`'s own
/// type cannot type (`this.repo.save()` in an inner class whose hierarchy has no `repo`) on
/// each workspace class of [`IndexedCall::outer_receivers`] in turn (Java: the field or
/// method of an enclosing instance, JLS 6.5.6.1 and 15.12.1). The first that resolves the
/// call without leaving it unresolved runs it; its edges are possible when a base of
/// `this` that the workspace cannot list might declare the member instead.
fn emit_outer_chain(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    qualifier: &str,
    package_values: &PackageValues<'_>,
    out: &mut ResolutionOutput,
) -> bool {
    let Some(rest) = qualifier.strip_prefix("this.") else {
        return false;
    };
    if call.outer_receivers().is_empty() {
        return false;
    }
    let hidden = index
        .callables
        .get(caller_id.idx())
        .and_then(|caller| {
            let owner = caller.owner_type.as_deref()?;
            Some(has_foreign_base(
                index,
                &owner_type_ids(index, caller.file_id, owner),
                0,
            ))
        })
        .unwrap_or(true);
    for receiver in call.outer_receivers() {
        if owner_type_ids(index, call.file_id, receiver).is_empty() {
            continue;
        }
        let mut found = ResolutionOutput::default();
        resolve_qualified_or_method(
            index,
            registry,
            caller_id,
            call,
            &format!("{receiver}.{rest}"),
            package_values,
            &mut found,
        );
        if !found.unresolved.is_empty()
            || found.edges.is_empty() && found.externals.is_empty() && found.narrowed.is_empty()
        {
            continue;
        }
        if hidden {
            for edge in found
                .edges
                .iter_mut()
                .chain(found.narrowed.iter_mut().map(|narrowed| &mut narrowed.edge))
            {
                edge.possible = Some(PossibleReason::ExternalShadowing);
            }
        }
        out.edges.append(&mut found.edges);
        out.externals.append(&mut found.externals);
        out.narrowed.append(&mut found.narrowed);
        out.suppressed.append(&mut found.suppressed);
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

    if emit_provided_external(index, registry, caller_id, call, ids, out) {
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
        push_external(
            index,
            registry,
            call,
            caller_id,
            (is_stdlib, &base, None),
            &call.callee,
            out,
        );
        // `super.getMessage()` names the inherited method itself and runs no override.
        if !call.non_virtual && adapter.is_some_and(Adapter::self_calls_dispatch_to_overrides) {
            emit_external_member_overrides(index, caller_id, call, ids, out);
        }
        return true;
    }

    if !ids.is_empty()
        && index
            .files
            .get(call.file_id.idx())
            .is_some_and(|file| file.language_id == "java")
    {
        return emit_java_inherited_external(index, registry, caller_id, call, ids, out);
    }
    false
}

/// In a language whose types have methods the HIR cannot list (Rust derives and blanket
/// impls), a method the workspace type `ids` does not declare: on an alias of an external
/// type (`type Map<K, V> = HashMap<K, V>`), that type's method (`ext::std::collections.
/// HashMap.get`, std like the unaliased type); otherwise a well-known std trait method
/// (`Conn::default()` of `#[derive(Default)]`) is that trait's (`ext::core::default.Default.
/// default`), never one of whatever other traits the type implements (`impl From<u16>`).
fn emit_provided_external(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    ids: &[TypeId],
    out: &mut ResolutionOutput,
) -> bool {
    let Some(adapter) = call_adapter(index, registry, call)
        .filter(|adapter| !ids.is_empty() && adapter.types_have_provided_methods())
    else {
        return false;
    };
    let aliased = ids.iter().find_map(|id| {
        let decl = index.types.get(id.idx())?;
        let target = decl.alias_target.as_deref()?;
        match super::types::classify_type_expr(index, registry, decl.file_id, target) {
            external @ ResolvedType::External {
                is_stdlib: _,
                origin: _,
                member: _,
            } => Some(external),
            ResolvedType::Internal(_)
            | ResolvedType::Package(_)
            | ResolvedType::Union(_)
            | ResolvedType::Builtin
            | ResolvedType::InterfaceLiteral(_)
            | ResolvedType::Unknown => None,
        }
    });
    if let Some(ResolvedType::External {
        is_stdlib,
        origin,
        member,
    }) = aliased
    {
        push_external(
            index,
            registry,
            call,
            caller_id,
            (is_stdlib, &origin, member.as_deref()),
            &call.callee,
            out,
        );
        return true;
    }
    // `Color.valueOf(s)`, `c.ordinal()` on a workspace enum: the language's enum base type.
    if let Some((enum_base, _)) = adapter.enum_provided_method(&call.callee)
        && ids.iter().all(|id| {
            index
                .types
                .get(id.idx())
                .is_some_and(|decl| decl.kind == TypeKind::Enum)
        })
    {
        push_external(
            index,
            registry,
            call,
            caller_id,
            (true, enum_base, None),
            &call.callee,
            out,
        );
        return true;
    }
    let Some(trait_name) = adapter.provided_method_trait(&call.callee) else {
        return false;
    };
    push_external(
        index,
        registry,
        call,
        caller_id,
        (true, trait_name, None),
        &call.callee,
        out,
    );
    true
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

/// Whether the Rust trait named `trait_name` (as an impl writes it: `ResultExt<T>`,
/// `ext::ResultExt`) may be in scope at `call`, so its methods are callable there: declared
/// in the call's file, imported by name (`use crate::ext::ResultExt;`, `use ext::ResultExt as
/// _;`), or brought in by a glob of a workspace module that declares it. A glob the index
/// cannot list (an external or cross-crate path) may bring it in too.
#[expect(
    clippy::too_many_lines,
    reason = "matches resolved trait TypeIds across same-file declarations, imports, and globs"
)]
fn rust_trait_in_scope(
    index: &Workspace,
    call: &IndexedCall,
    trait_file: FileId,
    trait_name: &str,
) -> bool {
    let normalized = normalize_type_name(trait_name);
    let short = normalized.rsplit("::").next().unwrap_or(normalized);
    let target_traits: BTreeSet<TypeId> = match index.lookup_type(trait_file, normalized) {
        TypeLookup::Found(ids) => ids
            .into_iter()
            .filter(|id| {
                index
                    .types
                    .get(id.idx())
                    .is_some_and(|ty| ty.kind == TypeKind::Interface)
            })
            .collect(),
        TypeLookup::External { import_path: _ } | TypeLookup::NotFound => BTreeSet::new(),
    };
    let matches_trait = |id: &TypeId| {
        if target_traits.is_empty() {
            index
                .types
                .get(id.idx())
                .is_some_and(|ty| normalize_type_name(&ty.name) == short)
        } else {
            target_traits.contains(id)
        }
    };
    if interfaces_in(index, call.file_id).any(|id| matches_trait(&id)) {
        return true;
    }
    let Some(file) = index.files.get(call.file_id.idx()) else {
        return true;
    };
    with_file_import_scopes(index, call.file_id, |scopes| {
        file.imports
            .iter()
            .enumerate()
            .filter(|&(import_idx, import)| {
                !records_call_site(import) && scopes.import_binds_at(import_idx, import, call.span)
            })
            .any(|(import_idx, import)| {
                if !import.is_glob {
                    let sym = import
                        .symbol
                        .as_deref()
                        .unwrap_or_else(|| import.path.rsplit("::").next().unwrap_or(&import.path));
                    if !target_traits.is_empty() {
                        if let TypeLookup::Found(ids) =
                            index.lookup_type(call.file_id, import_local_name(import))
                            && ids.iter().any(&matches_trait)
                        {
                            return true;
                        }
                        match index.import_target(call.file_id, import_idx) {
                            ImportTarget::File(target) => {
                                if let TypeLookup::Found(ids) = index.lookup_type(target, sym)
                                    && ids.iter().any(&matches_trait)
                                {
                                    return true;
                                }
                            }
                            ImportTarget::Dir(dir) => {
                                if index.scope_types(&dir).iter().any(|id| {
                                    matches_trait(id)
                                        && index
                                            .types
                                            .get(id.idx())
                                            .is_some_and(|ty| normalize_type_name(&ty.name) == sym)
                                }) {
                                    return true;
                                }
                            }
                            ImportTarget::External => {}
                        }
                        return false;
                    }
                    let last = import.path.rsplit("::").next().unwrap_or(&import.path);
                    return import_local_name(import) == short
                        || import.symbol.as_deref() == Some(short)
                        || last == short;
                }
                match index.import_target(call.file_id, import_idx) {
                    // The module declares it, or re-exports something that may be it.
                    ImportTarget::File(target) => {
                        interfaces_in(index, target).any(|id| matches_trait(&id))
                            || index.files.get(target.idx()).is_some_and(|module| {
                                module.imports.iter().enumerate().any(|(sub_idx, reexport)| {
                                    if reexport.is_glob {
                                        return true;
                                    }
                                    if !index.import_visible(call.file_id, target, sub_idx) {
                                        return false;
                                    }
                                    let local = import_local_name(reexport);
                                    if target_traits.is_empty() {
                                        local == short
                                    } else {
                                        matches!(
                                            index.lookup_type(target, local),
                                            TypeLookup::Found(ids) if ids.iter().any(&matches_trait)
                                        )
                                    }
                                })
                            })
                    }
                    ImportTarget::Dir(dir) => {
                        target_traits.is_empty()
                            || index.scope_types(&dir).iter().any(matches_trait)
                    }
                    ImportTarget::External => true,
                }
            })
    })
}

/// Links a call on a builtin or external receiver (`name.trimmed()` on a `String`) to workspace
/// extension methods of that type (Swift `extension String`, Kotlin `fun String.x()`, Rust
/// `impl Ext for String`): same-language methods named `callee` whose owner is the receiver's
/// type name and is not itself a workspace type. A Rust trait method is callable only where
/// its trait is in scope ([`rust_trait_in_scope`]). Returns `true` if any edge was emitted.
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
    // A Rust inherent method of the receiver's standard type (`Vec::len`) is found before any
    // trait method a workspace impl adds to it.
    if names.is_empty()
        || (lang == Some("rust")
            && names
                .iter()
                .any(|name| rust_std_inherent_method(name, &call.callee)))
    {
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
                    && (lang != Some("rust")
                        || callable.implements.as_deref().is_none_or(|implemented| {
                            rust_trait_in_scope(index, call, callable.file_id, implemented)
                        }))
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
                                                                member: _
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
        index.types.get(id.idx()).is_some_and(|decl| {
            // A Java local class's binary name numbers it (`Outer$1Local` is `Local`).
            decl.name
                .rsplit(['/', '.', '$', ':'])
                .next()
                .is_some_and(|last| {
                    last == callee
                        || last.trim_start_matches(|ch: char| ch.is_ascii_digit()) == callee
                })
        })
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
                    // A name the file imports under its written form (Java's deferred
                    // `com/acme/RuntimeException`, imported as `java.lang.RuntimeException`)
                    // is named by that import.
                    let written = clean_type_path(&field.type_name);
                    let imported = index
                        .find_import(decl.file_id, &written)
                        .and_then(|idx| index.files.get(decl.file_id.idx())?.imports.get(idx))
                        .map(|import| import.path.clone());
                    return Some(imported.unwrap_or_else(|| written.into_owned()));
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

/// Marks the edges emitted from `before` (and the narrowed ones from `narrowed`)
/// [`PossibleReason::ExternalShadowing`]: a base outside the workspace may declare the name.
fn mark_externally_shadowed(out: &mut ResolutionOutput, before: usize, narrowed: usize) {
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
}

/// A Java method the types `ids` do not list is inherited from a base outside the
/// workspace: the call's boundary is named after the base that declares it (or may), never
/// a `provided` invention. With no such base the type has no such method (`false`).
fn emit_java_inherited_external(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    ids: &[TypeId],
    out: &mut ResolutionOutput,
) -> bool {
    let adapter = call_adapter(index, registry, call);
    let found = match foreign_base_member(index, adapter, ids, &call.callee, 0) {
        ForeignMember::Declared(base) => Some(base),
        ForeignMember::Unknown => first_foreign_base_path(index, ids, 0),
        ForeignMember::Absent => None,
    };
    let Some(base) = found else {
        return false;
    };
    push_inherited_external(index, registry, caller_id, call, &base, out);
    true
}

/// The dotted path of the first base of `ids` (walking workspace bases) that the workspace
/// cannot list whose members are unknown: the import it resolves through, else as written.
fn first_foreign_base_path(index: &Workspace, ids: &[TypeId], depth: u8) -> Option<String> {
    if depth > 4 {
        return None;
    }
    for (id, decl) in ids
        .iter()
        .filter_map(|id| index.types.get(id.idx()).map(|decl| (id, decl)))
    {
        for field in decl.fields.iter().filter(|field| field.name.is_none()) {
            match index.lookup_type(decl.file_id, &field.type_name) {
                TypeLookup::Found(found_ids) => {
                    let bases: Vec<TypeId> =
                        found_ids.into_iter().filter(|base| base != id).collect();
                    if let Some(found) =
                        first_foreign_base_path(index, &bases, depth.saturating_add(1))
                    {
                        return Some(found);
                    }
                }
                TypeLookup::External { import_path } if !import_path.is_empty() => {
                    return Some(import_path);
                }
                TypeLookup::External { import_path: _ } | TypeLookup::NotFound => {
                    let written = clean_type_path(&field.type_name);
                    let imported = index
                        .find_import(decl.file_id, &written)
                        .and_then(|idx| index.files.get(decl.file_id.idx())?.imports.get(idx))
                        .map(|import| import.path.clone());
                    return Some(imported.unwrap_or_else(|| written.into_owned()));
                }
            }
        }
    }
    None
}

/// What the bases of a type that the workspace cannot list say about one method name
/// ([`foreign_base_member`]).
#[derive(Debug, Clone, PartialEq, Eq)]
enum ForeignMember {
    /// No base outside the workspace has the name (or there is no such base).
    Absent,
    /// A base outside the workspace whose method set the language fixes declares the name:
    /// its dotted path (the import it resolves through, else as written).
    Declared(String),
    /// A base outside the workspace may declare the name: its members cannot be known.
    Unknown,
}

impl ForeignMember {
    /// The stronger of two findings: a sure declaration, then an unknown, then absence.
    fn or(self, other: Self) -> Self {
        match (self, other) {
            (declared @ Self::Declared(_), _) | (_, declared @ Self::Declared(_)) => declared,
            (Self::Unknown, _) | (_, Self::Unknown) => Self::Unknown,
            (Self::Absent, Self::Absent) => Self::Absent,
        }
    }
}

/// [`has_foreign_base`] for one method: whether a base of `ids` (walking workspace bases)
/// that the workspace cannot list surely declares `method`, surely lacks it, or may hold it
/// ([`Adapter::external_base_member`]; a base whose language says nothing may hold any name).
fn foreign_base_member(
    index: &Workspace,
    adapter: Option<&dyn Adapter>,
    ids: &[TypeId],
    method: &str,
    depth: u8,
) -> ForeignMember {
    if depth > 4 {
        return ForeignMember::Unknown;
    }
    let mut found = ForeignMember::Absent;
    for (id, decl) in ids
        .iter()
        .filter_map(|id| index.types.get(id.idx()).map(|decl| (id, decl)))
    {
        for field in decl.fields.iter().filter(|field| field.name.is_none()) {
            let member = match index.lookup_type(decl.file_id, &field.type_name) {
                TypeLookup::Found(found_ids) => {
                    let bases: Vec<TypeId> =
                        found_ids.into_iter().filter(|base| base != id).collect();
                    foreign_base_member(index, adapter, &bases, method, depth.saturating_add(1))
                }
                TypeLookup::External { import_path } => {
                    foreign_member_of(adapter, &import_path, &field.type_name, method)
                }
                TypeLookup::NotFound => {
                    // A name the file imports under its written form (Java's deferred
                    // `com/acme/Runnable`, imported as `java.lang.Runnable`) is that import.
                    let written = clean_type_path(&field.type_name);
                    let import_path = index
                        .find_import(decl.file_id, &written)
                        .and_then(|idx| index.files.get(decl.file_id.idx())?.imports.get(idx))
                        .map_or("", |import| import.path.as_str());
                    foreign_member_of(adapter, import_path, &written, method)
                }
            };
            found = found.or(member);
        }
    }
    found
}

/// [`ForeignMember`] for one base outside the workspace, named by the import it resolves
/// through (`import_path`, empty when none) or as written (`written`).
fn foreign_member_of(
    adapter: Option<&dyn Adapter>,
    import_path: &str,
    written: &str,
    method: &str,
) -> ForeignMember {
    let path = if import_path.is_empty() {
        clean_type_path(written).into_owned()
    } else {
        import_path.to_owned()
    };
    match adapter.and_then(|lang| lang.external_base_member(&path, method)) {
        Some(true) => ForeignMember::Declared(path),
        Some(false) => ForeignMember::Absent,
        None => ForeignMember::Unknown,
    }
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
            out.suppressed.push(Suppression::ImplicitConstructor);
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
            dispatch: DispatchKind::Direct,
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
    /// How many [`emit_local_alias_call`] are resolving on this thread: an alias of an alias
    /// nests them, and a cycle of aliases (`a = b; b = a`) stops at [`MAX_RETURN_DEPTH`].
    static ALIAS_DEPTH: Cell<u8> = const { Cell::new(0) };
}

/// A bare call through a local alias of a name (TS `const h = a; h()`, `const s = save;
/// s()`, `const log = console.log; log()`): it runs what a call of the aliased name or
/// member path at the same place would run, found by the ordinary call ladder. Returns
/// `false`, and emits nothing, when the binding is no alias or the aliased name reaches no
/// workspace callable or external boundary (it may be a plain value).
fn emit_local_alias_call(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    package_values: &PackageValues<'_>,
    scoped_binding: Option<&IndexedBinding>,
    out: &mut ResolutionOutput,
) -> bool {
    let Some(binding) = scoped_binding else {
        return false;
    };
    let BindingSource::Alias { target: written } = &binding.source else {
        return false;
    };
    let target = trim_fast(written);
    let is_name = |part: &str| {
        !part.is_empty()
            && part
                .chars()
                .all(|ch| ch.is_alphanumeric() || matches!(ch, '_' | '$'))
    };
    let (qualifier, name) = match target.rsplit_once('.') {
        Some((path, last)) if path.split('.').all(is_name) && is_name(last) => (Some(path), last),
        None if is_name(target) => (None, target),
        _ => return false,
    };
    // A call inside the declaration is the one that makes the value.
    if name == call.callee && qualifier.is_none() || call.span.start_byte < binding.span.end_byte {
        return false;
    }
    let depth = ALIAS_DEPTH.get();
    if depth >= MAX_RETURN_DEPTH {
        return false;
    }
    let mut via = call.clone();
    via.qualifier = qualifier.map(str::to_owned);
    via.qualifier_is_path = false;
    name.clone_into(&mut via.callee);
    let mut found = ResolutionOutput::default();
    ALIAS_DEPTH.set(depth.saturating_add(1));
    if let Some(path) = qualifier {
        resolve_qualified_or_method(
            index,
            registry,
            caller_id,
            &via,
            path,
            package_values,
            &mut found,
        );
    } else {
        resolve_bare(index, registry, caller_id, &via, package_values, &mut found);
    }
    ALIAS_DEPTH.set(depth);
    if found.edges.is_empty() && found.externals.is_empty() {
        return false;
    }
    out.edges.append(&mut found.edges);
    out.externals.append(&mut found.externals);
    out.narrowed.append(&mut found.narrowed);
    true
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
    let Some((binding, (targets, uncertain))) = bound_returned_functions(
        index,
        registry,
        caller_id,
        call,
        &call.callee,
        package_values,
    ) else {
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

/// A bare call of a name imported from a workspace module whose module-level binding of it
/// holds a call's result (`import ky from './index.js'` with `const ky = createInstance();
/// export default ky;` there; `from m import handler` with `handler = make()` in `m.py`)
/// reaches the functions that call returns, as [`emit_returned_functions`] gives them for a
/// local: an alias chain in the module (`default` -> `ky`) is followed first. Returns `false`,
/// and emits nothing, when the import names no such binding (a function the module declares
/// under the name resolves through the import tiers instead) or no returned function is known.
#[expect(
    clippy::too_many_lines,
    reason = "follows module alias hops and unwinds curried CallReturn bindings"
)]
fn emit_imported_returned_functions(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    package_values: &PackageValues<'_>,
    out: &mut ResolutionOutput,
) -> bool {
    let BareImport::At(import_idx) = bare_call_import(index, call) else {
        return false;
    };
    let ImportTarget::File(target) = index.import_target(call.file_id, import_idx) else {
        return false;
    };
    let Some(import) = index
        .files
        .get(call.file_id.idx())
        .and_then(|file| file.imports.get(import_idx))
    else {
        return false;
    };
    let mut symbol = import.symbol.clone().unwrap_or_else(|| call.callee.clone());
    for _ in 0..MAX_RETURN_DEPTH {
        let declares_function = index
            .callables_by_file
            .get(target.idx())
            .into_iter()
            .flatten()
            .filter_map(|cid| index.callables.get(cid.idx()))
            .any(|callable| callable.owner_type.is_none() && callable.name == symbol);
        if declares_function {
            return false;
        }
        let Some(binding) = index
            .file_bindings_named(target, &symbol)
            .filter(|binding| binding.enclosing_callable.is_none())
            .last()
        else {
            return false;
        };
        match &binding.source {
            BindingSource::Alias { target: next }
                if !next.is_empty()
                    && next
                        .chars()
                        .all(|ch| ch.is_alphanumeric() || ch == '_' || ch == '$') =>
            {
                symbol.clone_from(next);
            }
            BindingSource::CallReturn { expr, return_index } => {
                let Some((made, extra_hops)) = bound_call_site(index, target, binding.span, expr)
                else {
                    return false;
                };
                let depth = RETURN_DEPTH.get();
                if depth >= MAX_RETURN_DEPTH {
                    return false;
                }
                RETURN_DEPTH.set(depth.saturating_add(1));
                let found = returned_functions(
                    index,
                    registry,
                    target,
                    binding.span,
                    made,
                    extra_hops,
                    *return_index,
                    package_values,
                );
                RETURN_DEPTH.set(depth);
                let Some((targets, uncertain)) = found else {
                    return false;
                };
                let reassignable = index
                    .files
                    .get(target.idx())
                    .and_then(|file| registry.by_id(file.language_id))
                    .is_some_and(Adapter::package_function_values_reassignable);
                let several = targets.len() > 1;
                for (to, reason) in targets {
                    let possible = reason.or_else(|| {
                        (uncertain || several || reassignable)
                            .then_some(PossibleReason::ReassignableBinding)
                    });
                    out.edges.push(ResolvedEdge {
                        from: caller_id,
                        to,
                        dispatch: DispatchKind::Direct,
                        line: call.span.start_line,
                        possible,
                    });
                }
                return true;
            }
            BindingSource::ExplicitType { type_name: _ }
            | BindingSource::Alias { target: _ }
            | BindingSource::FieldAccess { expr: _ }
            | BindingSource::CollectionElem { collection: _ }
            | BindingSource::CollectionKey { collection: _ }
            | BindingSource::Merged { targets: _ }
            | BindingSource::FunctionValue { target: _ }
            | BindingSource::OrFallback {
                declared: _,
                fallback: _,
            }
            | BindingSource::LambdaParam {
                call: _,
                arg_index: _,
                param_index: _,
                declared: _,
            } => return false,
        }
    }
    false
}

/// The functions a call returns, each with its possible reason, and whether any is
/// uncertain ([`returned_functions`]).
type ReturnedFunctions = (BTreeMap<CallableId, Option<PossibleReason>>, bool);

/// The local `name` in scope at `call`, bound to a call's result, and the functions that
/// call returns ([`returned_functions`]); `None` when it is no such local or no returned
/// function is known.
fn bound_returned_functions<'idx>(
    index: &'idx Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    name: &str,
    package_values: &PackageValues<'_>,
) -> Option<(&'idx IndexedBinding, ReturnedFunctions)> {
    let binding = find_binding_in_scope(index, call.file_id, Some(caller_id), call.span, name)?;
    let BindingSource::CallReturn { expr, return_index } = &binding.source else {
        return None;
    };
    // A call inside the declaration (`guard let retrier = retrier(for: request)`) is the one
    // that makes the value, not a call through it.
    if call.span.start_byte < binding.span.end_byte {
        return None;
    }
    let (made, extra_hops) = bound_call_site(index, binding.file_id, binding.span, expr)?;
    let depth = RETURN_DEPTH.get();
    if depth >= MAX_RETURN_DEPTH {
        return None;
    }
    RETURN_DEPTH.set(depth.saturating_add(1));
    let found = returned_functions(
        index,
        registry,
        binding.file_id,
        binding.span,
        made,
        extra_hops,
        *return_index,
        package_values,
    );
    RETURN_DEPTH.set(depth);
    Some((binding, found?))
}

/// Returns the bare `f()` call recorded beside `f.__call__()` at the exact same span, if any.
fn beside_bare_call_site<'idx>(
    index: &'idx Workspace,
    call: &IndexedCall,
) -> Option<&'idx IndexedCall> {
    if call.callee != "__call__" {
        return None;
    }
    let name = call.qualifier.as_deref()?;
    index
        .calls_in_byte_range(call.file_id, call.span.start_byte, call.span.end_byte)
        .iter()
        .filter_map(|&(_, idx)| index.calls.get(idx))
        .find(|site| {
            site.qualifier.is_none()
                && site.callee == name
                && site.span == call.span
                && site.enclosing_callable == call.enclosing_callable
                && !site.function_reference
                && !site.is_property_access
        })
}

/// Returns the `__enter__`/`__aenter__` call recorded beside `__exit__`/`__aexit__` at the
/// exact same span for a Python `with`/`async with` statement, if any.
fn beside_with_enter_site<'idx>(
    index: &'idx Workspace,
    call: &IndexedCall,
) -> Option<&'idx IndexedCall> {
    let enter_name = match call.callee.as_str() {
        "__exit__" => "__enter__",
        "__aexit__" => "__aenter__",
        _ => return None,
    };
    let qualifier = call.qualifier.as_deref()?;
    index
        .calls_in_byte_range(call.file_id, call.span.start_byte, call.span.end_byte)
        .iter()
        .filter_map(|&(_, idx)| index.calls.get(idx))
        .find(|site| {
            site.qualifier.as_deref() == Some(qualifier)
                && site.callee == enter_name
                && site.span == call.span
                && site.enclosing_callable == call.enclosing_callable
                && !site.function_reference
                && !site.is_property_access
        })
}

/// Whether `call` is the `f.__call__()` an extractor records beside a bare `f()` through a
/// local bound to a call's result (in case the result is an instance), when that call is
/// known to return functions: the bare call reaches them, and the value is no instance.
fn returned_function_dunder_call(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    package_values: &PackageValues<'_>,
) -> bool {
    call.callee == "__call__"
        && call.qualifier.as_deref().is_some_and(|name| {
            !name.is_empty()
                && name.chars().all(|ch| ch.is_alphanumeric() || ch == '_')
                && bound_returned_functions(index, registry, caller_id, call, name, package_values)
                    .is_some()
        })
}

/// Splits a direct or curried call expression (`make(x)`, `pkg.make<T>(x)`,
/// `create<State>()(() => ...)`) into its base callable path and the number of extra trailing
/// `(...)` call hops beyond the innermost call. Rejects member chains like `make(x).other()`.
fn parse_curried_call_expr(expr: &str) -> Option<(&str, usize)> {
    let mut head = expr.trim();
    if !head.ends_with(')') {
        return None;
    }
    let first_open = trailing_call_open(head)?;
    head = head.get(..first_open)?.trim();
    let mut extra_hops = 0_usize;
    while head.ends_with(')') && extra_hops < usize::from(MAX_RETURN_DEPTH) {
        let Some(open) = trailing_call_open(head) else {
            break;
        };
        head = head.get(..open)?.trim();
        extra_hops = extra_hops.saturating_add(1);
    }
    let (base_path, _) = split_member_type_args(head);
    if base_path.is_empty() || base_path.contains(['(', ')']) {
        return None;
    }
    Some((base_path, extra_hops))
}

/// The innermost call site written as `expr` within `within` (the declaration of a local bound
/// to its result) in `file_id`, paired with any extra curried `(...)` hop count (`0` for a
/// single `callee(..)` or `qualifier.callee(..)` call).
fn bound_call_site<'idx>(
    index: &'idx Workspace,
    file_id: FileId,
    within: Span,
    expr: &str,
) -> Option<(&'idx IndexedCall, usize)> {
    let (path, extra_hops) = parse_curried_call_expr(expr)?;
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
    sites.next().is_none().then_some((site, extra_hops))
}

/// Resolves the workspace functions returned by one step over `makers` at `return_index`.
fn returned_step_targets(
    index: &Workspace,
    registry: &Registry,
    sample_call: &IndexedCall,
    makers: &BTreeMap<CallableId, Option<PossibleReason>>,
    return_index: u32,
    package_values: &PackageValues<'_>,
) -> (BTreeMap<CallableId, Option<PossibleReason>>, bool) {
    let mut uncertain = makers.len() > 1 || makers.values().any(Option::is_some);
    let mut targets: BTreeMap<CallableId, Option<PossibleReason>> = BTreeMap::new();
    for (&maker_id, &maker_possible) in makers {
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
            let mut via = sample_call.clone();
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
    (targets, uncertain)
}

/// The callables `made` (or a curried chain of `extra_hops` further calls starting at `made`)
/// certainly or possibly returns, each with the reason its own resolution is only possible, and
/// whether any of them is uncertain beyond that. `None` when none returns a known function.
#[expect(
    clippy::too_many_arguments,
    reason = "curried call unwinding context across files and hops"
)]
fn returned_functions(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    within: Span,
    made: &IndexedCall,
    extra_hops: usize,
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
    let mut makers: BTreeMap<CallableId, Option<PossibleReason>> = bound
        .edges
        .iter()
        .map(|edge| (edge.to, edge.possible))
        .collect();
    let mut uncertain = false;
    for _ in 0..extra_hops {
        let (next, step_uncertain) =
            returned_step_targets(index, registry, made, &makers, 0, package_values);
        uncertain |= step_uncertain;
        if next.is_empty() {
            // Fall back to a pre-lowered outer curried call site recorded at the same
            // starting byte (`resolve_curried_callee` in TypeScript).
            let mut outer_sites = index
                .calls_in_byte_range(file_id, within.start_byte, within.end_byte)
                .iter()
                .filter_map(|&(_, idx)| index.calls.get(idx))
                .filter(|site| {
                    !site.function_reference
                        && !site.is_property_access
                        && site.span.start_byte == made.span.start_byte
                        && site.span.end_byte > made.span.end_byte
                        && site.callee != made.callee
                });
            let outer = outer_sites.next()?;
            if outer_sites.next().is_some() {
                return None;
            }
            return returned_functions(
                index,
                registry,
                file_id,
                within,
                outer,
                0,
                return_index,
                package_values,
            );
        }
        makers = next;
    }
    let (targets, final_uncertain) =
        returned_step_targets(index, registry, made, &makers, return_index, package_values);
    (!targets.is_empty()).then_some((targets, uncertain | final_uncertain))
}

/// Stage 4: Bare calls (`helper()`, closures/fn-tables, same-file, same-package, dot-imports, builtins).
#[expect(
    clippy::too_many_lines,
    reason = "one ordered ladder of bare-call rules, each ending the call's resolution"
)]
fn resolve_bare(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    package_values: &PackageValues<'_>,
    out: &mut ResolutionOutput,
) {
    if index.callables.get(caller_id.idx()).is_some_and(|caller| {
        index
            .file_bindings_named(caller.file_id, &format!("{{cgo}}{}", caller.name))
            .any(|binding| binding.enclosing_callable.is_none())
    }) {
        if emit_cgo_call(index, call, caller_id, &call.callee, out)
            || emit_c_to_go_export_call(index, call, caller_id, &call.callee, out)
        {
            return;
        }
        if registry
            .by_id("cpp")
            .is_some_and(|lang| lang.is_builtin(&call.callee))
        {
            out.suppressed.push(Suppression::BuiltinFunction);
        } else {
            push_unresolved(index, call, "unresolved bare call", out);
        }
        return;
    }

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

    if emit_returned_functions(index, registry, caller_id, call, package_values, out)
        || emit_local_alias_call(
            index,
            registry,
            caller_id,
            call,
            package_values,
            scoped_binding,
            out,
        )
        || (scoped_binding.is_none()
            && emit_imported_returned_functions(
                index,
                registry,
                caller_id,
                call,
                package_values,
                out,
            ))
    {
        return;
    }

    // Indirect invocation of a variable/parameter/receiver with a function type (`fn(x)`):
    // the binding shadows any same-named function, and the target is only known at run time.
    if is_callable_typed_binding(
        index,
        registry,
        call.file_id,
        Some(caller_id),
        call.span,
        &call.callee,
        scoped_binding,
    ) {
        push_unresolved(index, call, "call through a function-typed value", out);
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

    // An external glob in scope (`use rayon::*; join(..)`) is real evidence for a name the
    // scope tiers missed: it outranks every name-only guess below.
    if emit_glob_call(index, registry, caller_id, call, true, out) {
        return;
    }
    let (builtin, external_linkage) =
        index
            .files
            .get(call.file_id.idx())
            .map_or((false, false), |file| {
                (
                    registry
                        .by_id(file.language_id)
                        .is_some_and(|lang| lang.is_builtin(&call.callee)),
                    file.language_id == "cpp",
                )
            });
    // A builtin (`drop`, `print`) outranks a workspace function nothing in scope names. Under
    // C/C++ external linkage a definition of the caller's language links in place of the
    // library's (`strlcpy` in a compat file), so it is still looked for, but never one of
    // another language.
    if (!builtin || external_linkage)
        && emit_global_unique_call(
            index,
            registry,
            caller_id,
            (call.file_id, !builtin),
            &call.callee,
            call.span.start_line,
            package_values,
            out,
        )
    {
        return;
    }
    if index
        .files
        .get(call.file_id.idx())
        .is_some_and(|file| uhdiff_index::language_family(file.language_id) == "cpp")
        && emit_c_to_go_export_call(index, call, caller_id, &call.callee, out)
    {
        return;
    }
    if builtin {
        out.suppressed.push(Suppression::BuiltinFunction);
        return;
    }

    // A local parameter or variable of the same name (`function _any(Class: SchemaClass<T>) {
    // return new Class(...); }` in `api.ts`) shadows any workspace class of that name:
    // constructing it is dynamic, never a direct call to `util.ts::Class.constructor`.
    if scoped_binding.is_some() {
        // A value external code made or supplied (a callback's parameter `done`), called.
        if let Some(found) = opaque::callee(index, registry, call, caller_id) {
            opaque::emit(index, registry, caller_id, call, &found, out);
            return;
        }
        push_unresolved(index, call, "call through a local value", out);
        return;
    }

    // A function a workspace file defines on the runtime's global object
    // (`window.track = function () {..}` elsewhere, then `track()`).
    if let Some((declaring, symbol)) = global_value_name(index, call.file_id, &call.callee)
        && emit_package_call(
            index,
            caller_id,
            &declaring,
            &symbol,
            call.span.start_line,
            out,
        )
    {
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

    // A global of the runtime or a test framework (`describe(..)`), where the language has
    // such names: external code no module can be named for.
    if let Some(found) = opaque::callee(index, registry, call, caller_id) {
        opaque::emit(index, registry, caller_id, call, &found, out);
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
                    && index
                        .resolve_workspace_import_dir(file.language_id, &import.path)
                        .is_none())
                .then_some(import)
            })
    }) else {
        return false;
    };
    push_external(
        index,
        registry,
        call,
        caller_id,
        (
            adapter.is_some_and(|lang| lang.is_stdlib_import(&import.path)),
            &import.path,
            None,
        ),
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
    // A name the language's globs leave out (Python `_private`) is bound by none of them,
    // unless the module's own export list (`__all__`) names it.
    let exported_by_default = registry
        .by_id(file.language_id)
        .is_none_or(|lang| lang.glob_import_exports(&call.callee));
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
                glob_file_exports(index, target, &call.callee, exported_by_default)
                    && (emit_file_call(index, caller_id, target, &call.callee, line, &mut found)
                        || (file.language_id == "python"
                            && glob_reexport_call(
                                index,
                                caller_id,
                                target,
                                &call.callee,
                                line,
                                &mut found,
                            )))
            }
            ImportTarget::Dir(_) | ImportTarget::External if !exported_by_default => false,
            ImportTarget::Dir(dir) => {
                emit_module_dir_call(index, caller_id, call, &dir, &mut found)
            }
            ImportTarget::External => {
                if crate_paths && is_crate_relative_path(&import.path) {
                    false
                } else if let Some(dir) =
                    index.resolve_workspace_import_dir(file.language_id, &import.path)
                {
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

/// Whether a glob import of the workspace module `target` brings in `name`: the names its
/// export list states ([`uhdiff_index::IndexedFile::glob_exports`], Python's `__all__`, which
/// may list `_private` names), else what the language's globs bring in (`by_default`).
fn glob_file_exports(index: &Workspace, target: FileId, name: &str, by_default: bool) -> bool {
    index
        .files
        .get(target.idx())
        .and_then(|file| file.glob_exports.as_ref())
        .map_or(by_default, |names| {
            names.iter().any(|listed| listed == name)
        })
}

/// Links a bare call brought in by a Python glob import of `target` that does not declare
/// `callee` but re-exports it: `pkg/__init__.py` holding `from .impl import *` or
/// `from .impl import callee` (a chain of such modules is followed). Returns `true` if any
/// edge was emitted.
fn glob_reexport_call(
    index: &Workspace,
    caller_id: CallableId,
    target: FileId,
    callee: &str,
    line: u32,
    out: &mut ResolutionOutput,
) -> bool {
    let Some(target_file) = index.files.get(target.idx()) else {
        return false;
    };
    if !target_file.imports.iter().any(|import| {
        import.is_glob || import.alias.as_deref().or(import.symbol.as_deref()) == Some(callee)
    }) {
        return false;
    }
    emit_package_call_depth(
        index,
        caller_id,
        (&target_file.rel_path, PackageRef::Imported),
        callee,
        line,
        0,
        out,
    )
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
    // `crate::exported!()` (a path-scoped invocation) names a `#[macro_export]` macro, which
    // sits at the crate root wherever the crate's module tree declares it.
    if found.is_empty() && call.qualifier_is_path {
        crate_tree_macros_matching(
            index,
            call.file_id,
            &call.callee,
            |vis| !matches!(vis, Visibility::File | Visibility::Module),
            &mut found,
        );
    }
    // `use pkg::ensure; ensure!()` / `use pkg::*; ensure!()`: `#[macro_export]` macros sit at
    // the crate root (`Visibility::Public`), even when a private module shares the name.
    if found.is_empty() && !call.qualifier_is_path {
        imported_crate_macros(index, call, &mut found);
    }
    found.sort_unstable();
    found.dedup();
    if found.is_empty() {
        let builtin = index
            .files
            .get(call.file_id.idx())
            .and_then(|file| registry.by_id(file.language_id))
            .is_some_and(|lang| lang.is_builtin(&call.callee));
        if builtin {
            out.suppressed.push(Suppression::BuiltinFunction);
        } else {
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

/// Resolves a qualified macro invocation (`pkg::ensure!()`, `crate::exported!()`) against
/// `#[macro_export]` crate-tree macros; returns `false` when no workspace macro matches so
/// external std/third-party macro paths (`std::println!`) still resolve normally.
fn resolve_qualified_macro(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    qualifier: &str,
    out: &mut ResolutionOutput,
) -> bool {
    let mut found = Vec::new();
    if qualifier == "crate" || qualifier.starts_with("crate::") {
        crate_tree_macros_matching(
            index,
            call.file_id,
            &call.callee,
            |vis| !matches!(vis, Visibility::File | Visibility::Module),
            &mut found,
        );
    } else if let Some(ResolvedType::Package(dir)) =
        match_file_import(index, registry, call.file_id, qualifier)
    {
        let lang = index
            .files
            .get(call.file_id.idx())
            .map_or("", |file| file.language_id);
        for file in index.files.iter().filter(|file| {
            file.language_id == lang && (file.dir_path == dir || file.rel_path == dir)
        }) {
            crate_tree_macros_matching(
                index,
                file.id,
                &call.callee,
                |vis| vis == Visibility::Public,
                &mut found,
            );
        }
    } else if let Some(file) = index.files.get(call.file_id.idx())
        && let Some(first_idx) = index.find_import(call.file_id, qualifier)
    {
        for (offset, import) in file
            .imports
            .get(first_idx..)
            .unwrap_or_default()
            .iter()
            .enumerate()
        {
            if import.is_glob || import_local_name(import) != qualifier {
                continue;
            }
            if let ImportTarget::File(target_file) =
                index.import_target(call.file_id, first_idx.saturating_add(offset))
            {
                crate_tree_macros_matching(
                    index,
                    target_file,
                    &call.callee,
                    |vis| vis == Visibility::Public,
                    &mut found,
                );
            }
        }
    } else {
        return false;
    }
    found.sort_unstable();
    found.dedup();
    if found.is_empty() {
        return false;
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
    true
}

/// Collects `#[macro_export]` (`Visibility::Public`) macros reachable through in-scope named or
/// glob imports (`use anyhow::ensure`, `use anyhow::*`).
fn imported_crate_macros(index: &Workspace, call: &IndexedCall, found: &mut Vec<CallableId>) {
    let Some(file) = index.files.get(call.file_id.idx()) else {
        return;
    };
    let callee_bare = call.callee.trim_end_matches('!');
    let targets: Vec<(usize, String)> = with_file_import_scopes(index, call.file_id, |scopes| {
        file.imports
            .iter()
            .enumerate()
            .filter(|&(import_idx, import)| {
                !records_call_site(import)
                    && scopes.import_binds_at(import_idx, import, call.span)
                    && (import.is_glob || import_local_name(import) == callee_bare)
            })
            .map(|(import_idx, import)| {
                let macro_name = if import.is_glob {
                    call.callee.clone()
                } else {
                    import
                        .symbol
                        .as_deref()
                        .map_or_else(|| call.callee.clone(), |sym| format!("{sym}!"))
                };
                (import_idx, macro_name)
            })
            .collect()
    });
    for (import_idx, macro_name) in targets {
        match index.import_target(call.file_id, import_idx) {
            ImportTarget::File(target_file) => {
                crate_tree_macros_matching(
                    index,
                    target_file,
                    &macro_name,
                    |vis| vis == Visibility::Public,
                    found,
                );
            }
            ImportTarget::Dir(dir) => {
                for other in index.files.iter().filter(|candidate| {
                    candidate.language_id == file.language_id
                        && (candidate.dir_path == dir || candidate.rel_path == dir)
                }) {
                    crate_tree_macros_matching(
                        index,
                        other.id,
                        &macro_name,
                        |vis| vis == Visibility::Public,
                        found,
                    );
                }
            }
            ImportTarget::External => {}
        }
    }
}

/// Collects the macros named `name` satisfying `allow_visibility` anywhere in the module tree
/// (`mod` items, from the crate root down) that holds `file_id`.
fn crate_tree_macros_matching(
    index: &Workspace,
    file_id: FileId,
    name: &str,
    allow_visibility: impl Fn(Visibility) -> bool,
    found: &mut Vec<CallableId>,
) {
    let mut visited = FxHashSet::default();
    let mut roots = Vec::new();
    let mut up = vec![file_id];
    while let Some(current) = up.pop() {
        if !visited.insert(current) {
            continue;
        }
        let parents = index.mod_parents_of(current);
        if parents.is_empty() {
            roots.push(current);
        }
        up.extend(parents.iter().map(|(parent, _)| *parent));
    }
    let mut seen = FxHashSet::default();
    while let Some(current) = roots.pop() {
        if !seen.insert(current) {
            continue;
        }
        for cid in index
            .callables_by_file
            .get(current.idx())
            .into_iter()
            .flatten()
        {
            if let Some(callable) = index.callables.get(cid.idx())
                && callable.kind == CallableKind::Macro
                && callable.name == name
                && allow_visibility(callable.visibility)
            {
                found.push(*cid);
            }
        }
        if let Some(file) = index.files.get(current.idx()) {
            roots.extend(file.mod_files.iter().flatten().copied());
        }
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
        dispatch: DispatchKind::Direct,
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
                // An override below the receiver runs only by virtual dispatch on the value's
                // runtime class (docs/graph.md: the receiver admits only some
                // implementations).
                dispatch: if dispatched || below_receiver {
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
    let Some(owner) = base.owner_type.as_deref().filter(|_| !base.is_initializer) else {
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
    // An initializer neither overrides nor is overridden ([`reaches_callable`]).
    overrides.retain(|(found, _)| !is_initializer(index, *found));
    // A subtype's method of another signature is an overload beside the inherited one.
    if index
        .files
        .get(base.file_id.idx())
        .and_then(|file| registry.by_id(file.language_id))
        .is_some_and(Adapter::overloads_accumulate_across_bases)
    {
        overrides.retain(|(found, _)| override_equivalent(index, base, &ids, *found));
    }
    // An inherent method (`impl Page { fn title }`) implements no trait member, even when
    // named like one (`Render::title`), in a language whose impl members record their trait.
    if has_interface
        && index
            .files
            .get(base.file_id.idx())
            .and_then(|file| registry.by_id(file.language_id))
            .is_some_and(Adapter::trait_members_record_implements)
    {
        overrides.retain(|(found, _)| {
            index
                .callables
                .get(found.idx())
                .is_none_or(|callable| callable.implements.is_some())
        });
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

/// Whether the method `found` of a subtype has a signature override-equivalent to that of
/// `base`, a method of the types `ids` (JLS 8.4.2): each parameter stands where the inherited
/// one does once the type parameters of `base`'s owner are replaced by the arguments the
/// subtype's supertype clauses give them ([`param_overrides_inherited`]). `Sub.g(String)` of
/// `Sub extends G<Integer>` is an overload beside `G<T>.g(T)`, which `Sub.g(Integer)`
/// overrides. A method the index cannot place on a type is left to its own judgement.
fn override_equivalent(
    index: &Workspace,
    base: &IndexedCallable,
    ids: &[TypeId],
    found: CallableId,
) -> bool {
    let Some(derived) = index.callables.get(found.idx()) else {
        return true;
    };
    let Some(owner) = derived.owner_type.as_deref() else {
        return true;
    };
    if derived.param_types.len() != base.param_types.len() {
        return true;
    }
    let derived_ids = owner_type_ids(index, derived.file_id, owner);
    let mut owners = ids
        .iter()
        .filter_map(|id| index.types.get(id.idx()))
        .peekable();
    owners.peek().is_none()
        || owners.any(|base_owner| {
            derived
                .param_types
                .iter()
                .zip(&base.param_types)
                .all(|(got, want)| {
                    param_overrides_inherited(
                        index,
                        &derived_ids,
                        (base_owner, base),
                        (derived, got),
                        want,
                    )
                })
        })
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

/// Rust method lookup: an inherent method (`impl Page { fn render }`) is found before any
/// trait method of the same name (`impl Render for Page { fn render }`), so a method call
/// `p.render()` that finds both runs the inherent one. Only in a language whose trait impl
/// members all record their trait ([`Adapter::trait_members_record_implements`]), so a member
/// without one is known to be inherent.
///
/// The same holds for a path call `Page::render(p)`. A fully qualified call
/// `<Page as Render>::render(p)` records its trait ([`IndexedCall::via_trait`]) and keeps only
/// that trait's impl.
fn prefer_inherent_methods(
    index: &Workspace,
    registry: &Registry,
    call: &IndexedCall,
    targets: Vec<CallableId>,
) -> Vec<CallableId> {
    // `<Page as Render>::render(p)` names the trait: only `Render`'s impl runs, never an
    // inherent `Page::render` (nor another trait's same-named method).
    if let Some(via_trait) = call.via_trait() {
        let (named, others): (Vec<CallableId>, Vec<CallableId>) =
            targets.into_iter().partition(|cid| {
                index.callables.get(cid.idx()).is_some_and(|callable| {
                    callable
                        .implements
                        .as_deref()
                        .is_some_and(|implements| trait_base_name(implements) == via_trait)
                })
            });
        if !named.is_empty() {
            return named;
        }
        return others
            .into_iter()
            .filter(|cid| is_trait_member(index, *cid))
            .collect();
    }
    if targets.len() < 2
        || !call_adapter(index, registry, call)
            .is_some_and(Adapter::trait_members_record_implements)
    {
        return targets;
    }
    let (inherent, trait_members): (Vec<CallableId>, Vec<CallableId>) = targets
        .iter()
        .copied()
        .partition(|cid| !is_trait_member(index, *cid));
    if !inherent.is_empty() && !trait_members.is_empty() {
        return inherent;
    }
    // Same-named methods of several traits one type implements (`impl Pretty for A`,
    // `impl Pretty2 for A`): a trait lends its method only where it is in scope. With every
    // trait in scope, or none the index can see, the call stays as ambiguous as it reads;
    // a target that is a trait's own declaration (a bound or `dyn` receiver, callable
    // without an import) leaves the set alone.
    if inherent.is_empty() {
        let implemented = |cid: &CallableId| {
            let callable = index.callables.get(cid.idx())?;
            Some((callable.file_id, callable.implements.as_deref()?))
        };
        if trait_members.iter().all(|cid| implemented(cid).is_some()) {
            let scoped: Vec<CallableId> = trait_members
                .iter()
                .copied()
                .filter(|cid| {
                    implemented(cid).is_some_and(|(trait_file, name)| {
                        rust_trait_in_scope(index, call, trait_file, name)
                    })
                })
                .collect();
            if !scoped.is_empty() && scoped.len() < trait_members.len() {
                return scoped;
            }
        }
    }
    targets
}

/// RUST-12: an operator the Rust adapter records as a call on its left operand (`a + b` as
/// `#add` on `a`): the workspace impl of the operator trait (`Add`) for the operand's type,
/// or, when there is none (a primitive, std or derived impl), the language's own operator,
/// counted as [`Suppression::BuiltinOperator`]. Never an external boundary.
fn resolve_operator_call(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    qualifier: &str,
    (methods, op_trait): (&[&str], &str),
    out: &mut ResolutionOutput,
) {
    let scoped_binding =
        find_binding_in_scope(index, call.file_id, Some(caller_id), call.span, qualifier);
    let recv_type = resolve_path_or_expr_type_with_hints(
        index,
        registry,
        call.file_id,
        Some(caller_id),
        call.span,
        qualifier,
        false,
        RootHints::new(LookupHint::Known(scoped_binding), LookupHint::Unknown),
    );
    let start = out.edges.len();
    let filter_owner_ref =
        !matches!(op_trait, "PartialEq" | "PartialOrd" | "Index") && !op_trait.ends_with("Assign");
    if let ResolvedType::Internal(inner) = &recv_type
        && !inner.ids.is_empty()
    {
        for method in methods {
            let MethodLookup::Found(found) = index.find_type_methods(&inner.ids, method, 0) else {
                continue;
            };
            let direct: Vec<CallableId> = found
                .into_iter()
                .filter(|cid| {
                    index.callables.get(cid.idx()).is_some_and(|callable| {
                        callable
                            .implements
                            .as_deref()
                            .is_some_and(|written| trait_base_name(written) == op_trait)
                            && (!filter_owner_ref
                                || call
                                    .receiver_is_ref
                                    .is_none_or(|lhs_ref| callable.owner_is_ref == lhs_ref))
                    })
                })
                .collect();
            if !direct.is_empty() {
                emit_overload_set(index, registry, caller_id, call, &inner.ids, &direct, out);
                break;
            }
        }
    }
    if out.edges.len() == start {
        out.suppressed.push(Suppression::BuiltinOperator);
    }
}

/// The methods an operator call names itself, for an adapter that records an operator as a
/// call of the methods implementing it on its operand, in lookup order (Python `a != b` as
/// `#__ne__,__eq__` on `a`, `a[k]` as `#__getitem__`). `None` for any other callee.
fn operator_method_names(callee: &str) -> Option<&str> {
    callee
        .strip_prefix('#')
        .filter(|names| names.starts_with("__"))
}

/// An operator recorded as a call of `methods` ([`operator_method_names`]) on its operand
/// `qualifier`: the first of them a workspace type of the operand declares or inherits is
/// the call's target, as for a method call written out (one target per member of a union
/// operand, each only possible). An operand of any other type (a builtin or library value,
/// or one the workspace cannot type) has the language's own operator, counted as
/// [`Suppression::BuiltinOperator`]: never an external boundary nor an unresolved call.
#[expect(
    clippy::too_many_arguments,
    reason = "operator method resolution plus threaded package values"
)]
fn resolve_operator_methods(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    qualifier: &str,
    methods: &str,
    package_values: &PackageValues<'_>,
    out: &mut ResolutionOutput,
) {
    let scoped_binding =
        find_binding_in_scope(index, call.file_id, Some(caller_id), call.span, qualifier);
    let recv_type = resolve_path_or_expr_type_with_hints(
        index,
        registry,
        call.file_id,
        Some(caller_id),
        call.span,
        qualifier,
        false,
        RootHints::new(LookupHint::Known(scoped_binding), LookupHint::Unknown),
    );
    let members = match recv_type {
        ResolvedType::Union(members) => members,
        internal @ ResolvedType::Internal(_) => vec![internal],
        ResolvedType::Package(_)
        | ResolvedType::External {
            is_stdlib: _,
            origin: _,
            member: _,
        }
        | ResolvedType::Builtin
        | ResolvedType::InterfaceLiteral(_)
        | ResolvedType::Unknown => Vec::new(),
    };
    let (edges, narrowed) = (out.edges.len(), out.narrowed.len());
    let rest = (
        out.externals.len(),
        out.unresolved.len(),
        out.opaque.len(),
        out.suppressed.len(),
    );
    if members
        .iter()
        .any(|member| matches!(member, ResolvedType::Internal(_)))
    {
        for entry in methods.split(',') {
            // `__iter__>__next__`: the operator also runs `__next__` on what `__iter__`
            // returns (a `for` loop asks its iterable for an iterator, then that for items).
            let (method, follow) = entry
                .split_once('>')
                .map_or((entry, None), |(first, then)| (first, Some(then)));
            let mut written_out = call.clone();
            method.clone_into(&mut written_out.callee);
            written_out.arg_count = None;
            if let [ResolvedType::Internal(inner)] = members.as_slice() {
                emit_internal_method_call(
                    index,
                    registry,
                    caller_id,
                    &written_out,
                    (&inner.name, &inner.ids, &inner.type_args),
                    package_values,
                    out,
                );
            } else {
                emit_union_method_call(
                    index,
                    registry,
                    caller_id,
                    &written_out,
                    &members,
                    package_values,
                    out,
                );
            }
            // Only a workspace method is a target: whatever else the lookup found is the
            // language's own operator.
            out.externals.truncate(rest.0);
            out.unresolved.truncate(rest.1);
            out.opaque.truncate(rest.2);
            out.suppressed.truncate(rest.3);
            if out.edges.len() > edges || out.narrowed.len() > narrowed {
                if let Some(then) = follow {
                    let returned = format!("{qualifier}.{method}()");
                    resolve_operator_methods(
                        index,
                        registry,
                        caller_id,
                        call,
                        &returned,
                        then,
                        package_values,
                        out,
                    );
                    // The site already has its outcome: the first method's edge.
                    out.suppressed.truncate(rest.3);
                }
                return;
            }
        }
    }
    out.suppressed.push(Suppression::BuiltinOperator);
}

/// The trait methods an operator call the Rust adapter records (`#add` for `a + b`) may run,
/// in lookup order, and the operator trait they belong to: `a < b` runs `PartialOrd::lt`,
/// whose default calls the impl's `partial_cmp`; `a != b` runs `PartialEq::ne`, whose default
/// calls `eq`. `None` for any other callee.
fn operator_trait_methods(callee: &str) -> Option<(&'static [&'static str], &'static str)> {
    Some(match callee.strip_prefix('#')? {
        "add" => (&["add"], "Add"),
        "sub" => (&["sub"], "Sub"),
        "mul" => (&["mul"], "Mul"),
        "div" => (&["div"], "Div"),
        "rem" => (&["rem"], "Rem"),
        "neg" => (&["neg"], "Neg"),
        "not" => (&["not"], "Not"),
        "bitand" => (&["bitand"], "BitAnd"),
        "bitor" => (&["bitor"], "BitOr"),
        "bitxor" => (&["bitxor"], "BitXor"),
        "shl" => (&["shl"], "Shl"),
        "shr" => (&["shr"], "Shr"),
        "add_assign" => (&["add_assign"], "AddAssign"),
        "sub_assign" => (&["sub_assign"], "SubAssign"),
        "mul_assign" => (&["mul_assign"], "MulAssign"),
        "div_assign" => (&["div_assign"], "DivAssign"),
        "rem_assign" => (&["rem_assign"], "RemAssign"),
        "bitand_assign" => (&["bitand_assign"], "BitAndAssign"),
        "bitor_assign" => (&["bitor_assign"], "BitOrAssign"),
        "bitxor_assign" => (&["bitxor_assign"], "BitXorAssign"),
        "shl_assign" => (&["shl_assign"], "ShlAssign"),
        "shr_assign" => (&["shr_assign"], "ShrAssign"),
        "eq" => (&["eq"], "PartialEq"),
        "ne" => (&["ne", "eq"], "PartialEq"),
        "lt" => (&["lt", "partial_cmp"], "PartialOrd"),
        "le" => (&["le", "partial_cmp"], "PartialOrd"),
        "gt" => (&["gt", "partial_cmp"], "PartialOrd"),
        "ge" => (&["ge", "partial_cmp"], "PartialOrd"),
        "index" => (&["index", "index_mut"], "Index"),
        _ => return None,
    })
}

/// The bare name of a trait as written on an impl (`fmt::Display` -> `Display`,
/// `From<u16>` -> `From`, the Rust adapter's `std.Add#ext` -> `Add`).
fn trait_base_name(written: &str) -> &str {
    let base = written.split(['<', '#']).next().unwrap_or(written);
    base.rsplit([':', '.']).next().unwrap_or(base).trim()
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
///
/// An override edge is no call: its line is the overridden declaration's own first line, in
/// the `from` node's file like every edge line, never the override's.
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
                line: base.span.start_line,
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
                line: base.span.start_line,
                possible: *possible,
            });
        }
    }
    out
}

/// Collects generated-service edges (`link_generated_services`) into a standalone vector.
///
/// They depend on call sites too (a registration call is what proves an implementation), so
/// a body-only edit can change them: callers recompute them whenever the workspace has
/// generated rpcs rather than reuse a cached set.
#[must_use]
pub fn compute_generated_service_edges(
    index: &Workspace,
    registry: &Registry,
) -> Vec<ResolvedEdge> {
    let mut tmp = ResolutionOutput::default();
    link_generated_services(index, registry, &mut tmp);
    tmp.edges.retain(|edge| keep_resolved_edge(index, edge));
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
        out.opaque.extend_from_slice(&rec.output.opaque);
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
            if let Ok(raw_id) = u32::try_from(fidx) {
                emit_file_annotated_deps(
                    index,
                    registry,
                    FileId(raw_id),
                    &package_values,
                    &mut out,
                );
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
                        opaque: Vec::new(),
                        narrowed: Vec::new(),
                        suppressed: Vec::new(),
                    };
                    for call in slice {
                        resolve_call(index, registry, call, &package_values, &mut part);
                    }
                    if let Ok(raw_id) = u32::try_from(fidx) {
                        emit_file_annotated_deps(
                            index,
                            registry,
                            FileId(raw_id),
                            &package_values,
                            &mut part,
                        );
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
        out.opaque.extend(part.opaque);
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
        let start = out.edges.len();
        emit_same_named_free_callable(index, caller_id, ids, line, out);
        // A workspace type with no constructor body (a Go conversion `base.Kind(x)`, a struct
        // literal-like construction): nothing runs, and the call is accounted for.
        if out.edges.len() == start {
            out.suppressed.push(Suppression::ImplicitConstructor);
        }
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
#[expect(
    clippy::too_many_arguments,
    reason = "merged binding call resolution plus threaded package values"
)]
fn emit_merged_binding_call(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    qualifier: &str,
    scoped_binding: Option<&IndexedBinding>,
    package_values: &PackageValues<'_>,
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
                        package_values,
                        out,
                    );
                    return true;
                }
            }
            ResolvedType::External {
                is_stdlib: _,
                origin: _,
                member: _,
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
                .and_then(|types| types.get(&sym))
                .is_some_and(|ids| {
                    symbol != "default"
                        || matches!(
                            index.find_type_methods(ids, &call.callee, 0),
                            MethodLookup::Found(_)
                        )
                })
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
    let alternatives = alternative_imports(index, call.file_id, import_idx, Some(call.span));
    if alternatives.is_empty() {
        return resolve_bare_import_at(index, registry, caller_id, call, import_idx, out);
    }
    // The name is imported from several places (one per branch): each is only possible.
    let (edges, externals) = (out.edges.len(), out.externals.len());
    let mut matched = false;
    for idx in iter::once(import_idx).chain(alternatives) {
        matched |= resolve_bare_import_at(index, registry, caller_id, call, idx, out);
    }
    for edge in out.edges.iter_mut().skip(edges) {
        edge.possible = edge
            .possible
            .or(Some(PossibleReason::AlternativeDefinition));
    }
    for ext in out.externals.iter_mut().skip(externals) {
        ext.possible = ext.possible.or(Some(PossibleReason::AlternativeDefinition));
    }
    matched
}

/// [`resolve_bare_import`] for the one import `import_idx` of the call's file.
fn resolve_bare_import_at(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    import_idx: usize,
    out: &mut ResolutionOutput,
) -> bool {
    // A name the imported module itself imports from several places (one per branch) is
    // any of them: the module's own lookup marks each possible.
    if let ImportTarget::File(target) = index.import_target(call.file_id, import_idx)
        && target != call.file_id
        && let Some(symbol) = index
            .files
            .get(call.file_id.idx())
            .and_then(|file| file.imports.get(import_idx))
            .filter(|import| !import.is_glob)
            .and_then(|import| import.symbol.as_deref())
        && let Some(first) = index.find_reexport(call.file_id, target, symbol)
        && !alternative_imports(index, target, first, None).is_empty()
        && let Some(target_file) = index.files.get(target.idx())
        && emit_package_call(
            index,
            caller_id,
            &target_file.rel_path,
            symbol,
            call.span.start_line,
            out,
        )
    {
        return true;
    }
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
        ResolvedType::External {
            is_stdlib,
            origin,
            member: _,
        } => {
            push_external(
                index,
                registry,
                call,
                caller_id,
                (is_stdlib, &origin, None),
                &symbol,
                out,
            );
            true
        }
        ResolvedType::Package(dir) => emit_import_package_call(
            index,
            caller_id,
            call,
            (Some(import_idx), &dir),
            &symbol,
            out,
        ),
        ResolvedType::Internal(_)
        | ResolvedType::Union(_)
        | ResolvedType::Builtin
        | ResolvedType::InterfaceLiteral(_)
        | ResolvedType::Unknown => false,
    }
}

/// Emits the call of the free function `symbol` of the module import `import_idx` of
/// `file_id` names, when the workspace's module tree shows that module to be an inline `mod`
/// ([`Workspace::import_module`]: `crate::m::deep` with `pub use inner::deep;` in `m.rs` is
/// `m.rs`'s `mod deep` inside `mod inner`). `Some(found)` then: the function is one written
/// in that module or re-exported there, never a same-named function elsewhere in the file.
/// `None` when the import names a whole file or its path cannot be walked.
fn emit_inline_mod_import_call(
    index: &Workspace,
    caller_id: CallableId,
    (file_id, import_idx): (FileId, usize),
    symbol: &str,
    line: u32,
    out: &mut ResolutionOutput,
) -> Option<bool> {
    let (target, scope) = index.import_module(file_id, import_idx)?;
    let _: Span = scope?;
    Some(emit_scoped_mod_fn(
        index,
        caller_id,
        (target, scope),
        symbol,
        (line, 0),
        out,
    ))
}

/// Emits edges to the free function `symbol` of the module `(target, scope)` (a file and an
/// inline `mod` of it, `None` for the file's own module): the one written directly in that
/// module, else the ones its `use` items bring in under that name, for
/// [`emit_inline_mod_import_call`].
fn emit_scoped_mod_fn(
    index: &Workspace,
    caller_id: CallableId,
    (target, scope): (FileId, Option<Span>),
    symbol: &str,
    (line, depth): (u32, u8),
    out: &mut ResolutionOutput,
) -> bool {
    let mut seen = FxHashMap::default();
    emit_scoped_mod_fn_unseen(
        index,
        caller_id,
        (target, scope),
        symbol,
        (line, depth),
        &mut seen,
        out,
    )
}

/// [`emit_scoped_mod_fn`], going into each module once: `seen` has the modules already looked
/// into for each name and how deep. A crate root that re-exports its modules by globs, each of
/// which imports the root by a glob, would otherwise be walked in full from every one.
fn emit_scoped_mod_fn_unseen<'name>(
    index: &'name Workspace,
    caller_id: CallableId,
    (target, scope): (FileId, Option<Span>),
    symbol: &'name str,
    (line, depth): (u32, u8),
    seen: &mut FxHashMap<(FileId, Option<Span>, &'name str), u8>,
    out: &mut ResolutionOutput,
) -> bool {
    let key = (target, scope, symbol);
    if seen.get(&key).is_some_and(|&before| before <= depth) {
        return false;
    }
    let _deeper: Option<u8> = seen.insert(key, depth);
    let caller_file = index
        .callables
        .get(caller_id.idx())
        .and_then(|caller| index.files.get(caller.file_id.idx()));
    let mut matched = false;
    for cid in index
        .callables_by_file
        .get(target.idx())
        .into_iter()
        .flatten()
    {
        if let Some(callable) = index.callables.get(cid.idx())
            && callable.owner_type.is_none()
            && (callable.name == symbol
                || scope.is_some() && callable.name.rsplit('.').next() == Some(symbol))
            && index.enclosing_inline_mod(target, callable.span) == scope
            && caller_file.is_none_or(|caller| {
                package_member_reachable(index, caller, callable, PackageRef::Imported)
            })
        {
            out.edges.push(ResolvedEdge {
                from: caller_id,
                to: *cid,
                dispatch: DispatchKind::Direct,
                line,
                possible: None,
            });
            matched = true;
        }
    }
    if matched || depth >= 4 {
        return matched;
    }
    let Some(file) = index.files.get(target.idx()) else {
        return false;
    };
    let viewer = caller_file.map_or(target, |caller| caller.id);
    for (idx, import) in file.imports.iter().enumerate() {
        let name = if import.is_glob {
            symbol
        } else if import_local_name(import) == symbol {
            import.symbol.as_deref().unwrap_or(symbol)
        } else {
            continue;
        };
        if index.enclosing_inline_mod(target, import.span) != scope
            || !index.import_visible(viewer, target, idx)
        {
            continue;
        }
        if let Some(base) = index.import_module(target, idx)
            && base != (target, scope)
            && emit_scoped_mod_fn_unseen(
                index,
                caller_id,
                base,
                name,
                (line, depth.saturating_add(1)),
                seen,
                out,
            )
        {
            matched = true;
        }
    }
    matched
}

/// The call of `symbol` through the module import `import_idx` of the call's file, which
/// resolved to the file or directory `dir`: the function of the inline `mod` the path names
/// ([`emit_inline_mod_import_call`]), else the file's own function of that name.
fn emit_import_package_call(
    index: &Workspace,
    caller_id: CallableId,
    call: &IndexedCall,
    (maybe_import, dir): (Option<usize>, &str),
    symbol: &str,
    out: &mut ResolutionOutput,
) -> bool {
    let line = call.span.start_line;
    let Some(import_idx) = maybe_import else {
        return emit_package_call(index, caller_id, dir, symbol, line, out);
    };
    if let Some(found) = emit_inline_mod_import_call(
        index,
        caller_id,
        (call.file_id, import_idx),
        symbol,
        line,
        out,
    ) {
        return found;
    }
    inline_module_fn_names(index, call.file_id, import_idx, symbol)
        .iter()
        .any(|dotted| emit_package_call(index, caller_id, dir, dotted, line, out))
        || emit_package_call(index, caller_id, dir, symbol, line, out)
        // A name the file re-exports from one of its inline modules
        // (`pub use hidden::rfn as rf;`).
        || index
            .import_module(call.file_id, import_idx)
            .is_some_and(|module| {
                emit_scoped_mod_fn(index, caller_id, module, symbol, (line, 0), out)
            })
}

/// A call `qualifier.callee()` through a module import (`crate__v2.setup()` for
/// `crate::v2::setup()`) that resolved to the file or directory `dir`: the callee of the
/// module the import names ([`emit_import_package_call`]), or, when `qualifier` is no module
/// import, the function `dir` declares.
fn emit_module_qualified_call(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    (qualifier, dir): (&str, &str),
    package_values: &PackageValues<'_>,
    out: &mut ResolutionOutput,
) -> bool {
    let whole_import = index.find_import(call.file_id, qualifier).and_then(|idx| {
        let import = index.files.get(call.file_id.idx())?.imports.get(idx)?;
        (!import.is_glob).then_some((idx, import))
    });
    let import_idx = whole_import
        .filter(|(_, import)| import.symbol.is_none())
        .map(|(idx, _)| idx);
    let default_ns_idx = whole_import
        .filter(|(_, import)| {
            import.symbol.is_none() || import.symbol.as_deref() == Some("default")
        })
        .map(|(idx, _)| idx);
    emit_import_package_call(index, caller_id, call, (import_idx, dir), &call.callee, out)
        || emit_imported_member_function(
            index,
            registry,
            caller_id,
            call,
            (qualifier, dir),
            package_values,
            out,
        )
        || default_ns_idx.is_some_and(|idx| {
            emit_default_namespace_export_call(
                index,
                registry,
                caller_id,
                call,
                idx,
                dir,
                package_values,
                out,
            )
        })
}

/// Resolves `M.callee()` when `import` is a whole-module/namespace import (`require('./a')`
/// or `import * as M from './a'`) and the target module default-exports an object or type
/// (`module.exports = API`, `export default { renamed, inline }`).
#[expect(
    clippy::too_many_arguments,
    reason = "threaded resolution context for default namespace export call"
)]
#[expect(
    clippy::too_many_lines,
    reason = "checks default export type, binding alias, member table, and fallback function values"
)]
fn emit_default_namespace_export_call(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    import_idx: usize,
    dir: &str,
    package_values: &PackageValues<'_>,
    out: &mut ResolutionOutput,
) -> bool {
    let ImportTarget::File(target) = index.import_target(call.file_id, import_idx) else {
        return false;
    };
    if let TypeLookup::Found(ids) = index.lookup_type(target, "default")
        && !ids.is_empty()
        && matches!(
            index.find_type_methods(&ids, &call.callee, 0),
            MethodLookup::Found(_)
        )
    {
        emit_internal_method_call(
            index,
            registry,
            caller_id,
            call,
            ("default", &ids, &[]),
            package_values,
            out,
        );
        return true;
    }
    if let Some(binding) = index
        .file_bindings_named(target, "default")
        .filter(|binding| binding.enclosing_callable.is_none())
        .last()
        && let BindingSource::Alias { target: aliased }
        | BindingSource::FunctionValue { target: aliased } = &binding.source
    {
        let member = format!("{aliased}.{}", call.callee);
        if emit_package_call(index, caller_id, dir, &member, call.span.start_line, out)
            || emit_package_function_values_named(
                index,
                registry,
                caller_id,
                call,
                dir,
                &member,
                package_values,
                out,
            )
        {
            return true;
        }
    }
    let Some(target_file) = index.files.get(target.idx()) else {
        return false;
    };
    let Some(member) = target_file
        .default_export_members
        .iter()
        .rev()
        .find(|entry| entry.key.as_deref().is_none_or(|key| key == call.callee))
    else {
        return false;
    };
    let (Some(_), Some(value)) = (&member.key, &member.value) else {
        return false;
    };
    let mut top_level: Vec<CallableId> = index
        .file_callables_named(target, value)
        .iter()
        .copied()
        .filter(|cid| {
            index
                .callables
                .get(cid.idx())
                .is_some_and(|callable| callable.owner_type.is_none())
        })
        .collect();
    if top_level.len() == 1
        && let Some(callee) = top_level.pop()
    {
        out.edges.push(ResolvedEdge {
            from: caller_id,
            to: callee,
            dispatch: DispatchKind::Direct,
            line: call.span.start_line,
            possible: None,
        });
        return true;
    }
    if let Some((owner, method)) = value.rsplit_once('.') {
        let mut via = call.clone();
        via.file_id = target;
        via.qualifier = Some(owner.to_owned());
        method.clone_into(&mut via.callee);
        let start = out.edges.len();
        let unres = out.unresolved.len();
        follow_function_value(index, registry, caller_id, &via, owner, package_values, out);
        out.unresolved.truncate(unres);
        if out.edges.len() > start {
            for edge in out.edges.get_mut(start..).into_iter().flatten() {
                edge.line = call.span.start_line;
            }
            return true;
        }
    }
    emit_package_function_values_named(
        index,
        registry,
        caller_id,
        call,
        dir,
        value,
        package_values,
        out,
    )
}

/// A call `name.callee()` through a name imported from the module `dir` (`import { f } from
/// './a'; f.create()`), where that module assigns a function to the member
/// (`f.create = (n) => ..` at module level, lowered as the function `f.create`, or a
/// `{symbol}.{callee}` function-value binding): that function. Returns `false` when the
/// qualifier is no named import or the module declares no such member function.
fn emit_imported_member_function(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    (qualifier, dir): (&str, &str),
    package_values: &PackageValues<'_>,
    out: &mut ResolutionOutput,
) -> bool {
    let Some(symbol) = index
        .find_import(call.file_id, qualifier)
        .and_then(|idx| index.files.get(call.file_id.idx())?.imports.get(idx))
        .filter(|import| !import.is_glob)
        .and_then(|import| import.symbol.as_deref())
    else {
        return false;
    };
    let member_name = format!("{symbol}.{}", call.callee);
    emit_package_call(
        index,
        caller_id,
        dir,
        &member_name,
        call.span.start_line,
        out,
    ) || emit_package_function_values_named(
        index,
        registry,
        caller_id,
        call,
        dir,
        &member_name,
        package_values,
        out,
    )
}

/// The names the index may give the function `symbol` that the Rust import `import_idx` of
/// `file_id` reaches inside an inline module (`use crate::lib::v2::setup` reaching `lib.rs`
/// only as the file enclosing `pub mod v2 { pub fn setup() }`): `v2.setup`, the module path
/// within that file joined by `.`, longest first. Empty when the import names the file
/// itself.
fn inline_module_fn_names(
    index: &Workspace,
    file_id: FileId,
    import_idx: usize,
    symbol: &str,
) -> Vec<String> {
    let ImportTarget::File(target) = index.import_target(file_id, import_idx) else {
        return Vec::new();
    };
    if index.import_names_file(file_id, import_idx, target) {
        return Vec::new();
    }
    let Some(import) = index
        .files
        .get(file_id.idx())
        .and_then(|file| file.imports.get(import_idx))
    else {
        return Vec::new();
    };
    let segments: Vec<&str> = import
        .path
        .split("::")
        .map(str::trim)
        .filter(|segment| !matches!(*segment, "crate" | "self" | "super" | ""))
        .collect();
    (1..=segments.len().min(3))
        .rev()
        .filter_map(|take| segments.get(segments.len().saturating_sub(take)..))
        .map(|tail| format!("{}.{symbol}", tail.join(".")))
        .collect()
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

/// The spans of the callables of `file_id` that are lexical scopes. The synthetic
/// module-level initializer is none: its span runs from the first through the last
/// module-level statement holding a call, so an import or a `def` written inside it
/// (`if sys.platform.startswith("win"): from .win import f` / `else: def f(): ...`) is
/// still a module-level one.
fn callable_spans(index: &Workspace, file_id: FileId) -> Vec<Span> {
    index
        .callables_by_file
        .get(file_id.idx())
        .into_iter()
        .flatten()
        .filter_map(|cid| index.callables.get(cid.idx()))
        .filter(|callable| !(callable.is_initializer && callable.owner_type.is_none()))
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

    /// Whether the import at `import_idx` is written outside every function of the file.
    fn is_module_level(&self, import_idx: usize) -> bool {
        self.per_import
            .get(import_idx)
            .is_some_and(|(_, imp_fn)| imp_fn.is_none())
    }
}

/// The module-level imports of `file_id` after `first_idx` that bind the same local name as
/// the module-level import `first_idx` to another target, visible from the inline module
/// holding `at` (anywhere when `None`): the name's other alternatives. One module-level name
/// imported from several places is bound by whichever import ran (`try: from ._fast import
/// f` / `except ImportError: from ._slow import f`): an adapter drops an import a later one
/// of the same block replaces. Empty when `first_idx` is function-local.
fn alternative_imports(
    index: &Workspace,
    file_id: FileId,
    first_idx: usize,
    at: Option<Span>,
) -> Vec<usize> {
    let Some(file) = index.files.get(file_id.idx()) else {
        return Vec::new();
    };
    let Some(first) = file.imports.get(first_idx) else {
        return Vec::new();
    };
    if first.is_glob || records_call_site(first) {
        return Vec::new();
    }
    let local = import_local_name(first);
    let mut seen: Vec<(&str, Option<&str>)> = vec![(first.path.as_str(), first.symbol.as_deref())];
    let mut found = Vec::new();
    with_file_import_scopes(index, file_id, |scopes| {
        if !scopes.is_module_level(first_idx) {
            return;
        }
        for (offset, import) in file
            .imports
            .iter()
            .enumerate()
            .skip(first_idx.saturating_add(1))
        {
            if import.is_glob
                || records_call_site(import)
                || import_local_name(import) != local
                || !scopes.is_module_level(offset)
                || at.is_some_and(|span| !scopes.import_binds_at(offset, import, span))
            {
                continue;
            }
            let target = (import.path.as_str(), import.symbol.as_deref());
            if !seen.contains(&target) {
                seen.push(target);
                found.push(offset);
            }
        }
    });
    found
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

/// Whether the Rust standard type `type_name` (`Vec<u8>`, `std::string::String`) has an
/// inherent method `method`, which Rust method lookup finds before any trait method of that
/// name (`v.len()` on a `Vec` never runs a workspace `impl<T> Describe for T { fn len }`).
/// Covers the common collection, string and option types; `false` for anything else.
#[expect(
    clippy::too_many_lines,
    reason = "one flat table of standard inherent method names per type"
)]
fn rust_std_inherent_method(type_name: &str, method: &str) -> bool {
    let norm = normalize_type_name(type_name);
    let short = norm.rsplit(['.', ':']).next().unwrap_or(norm);
    match short {
        "Vec" | "VecDeque" => matches!(
            method,
            "len"
                | "is_empty"
                | "push"
                | "pop"
                | "insert"
                | "remove"
                | "clear"
                | "truncate"
                | "capacity"
                | "reserve"
                | "iter"
                | "iter_mut"
                | "get"
                | "get_mut"
                | "first"
                | "last"
                | "contains"
                | "sort"
                | "sort_by"
                | "sort_by_key"
                | "sort_unstable"
                | "dedup"
                | "retain"
                | "drain"
                | "split_off"
                | "append"
                | "as_slice"
                | "swap"
                | "reverse"
                | "join"
                | "concat"
                | "starts_with"
                | "ends_with"
                | "binary_search"
                | "windows"
                | "chunks"
                | "to_vec"
                | "resize"
                | "push_back"
                | "push_front"
                | "pop_back"
                | "pop_front"
                | "front"
                | "back"
                | "extend_from_slice"
        ),
        "String" | "str" => matches!(
            method,
            "len"
                | "is_empty"
                | "push"
                | "push_str"
                | "as_str"
                | "as_bytes"
                | "chars"
                | "bytes"
                | "lines"
                | "split"
                | "split_once"
                | "split_whitespace"
                | "trim"
                | "trim_start"
                | "trim_end"
                | "starts_with"
                | "ends_with"
                | "strip_prefix"
                | "strip_suffix"
                | "contains"
                | "find"
                | "replace"
                | "to_lowercase"
                | "to_uppercase"
                | "parse"
                | "char_indices"
                | "capacity"
                | "clear"
                | "insert"
                | "remove"
                | "truncate"
                | "pop"
                | "get"
                | "repeat"
        ),
        "HashMap" | "BTreeMap" | "HashSet" | "BTreeSet" => matches!(
            method,
            "len"
                | "is_empty"
                | "insert"
                | "remove"
                | "get"
                | "get_mut"
                | "contains_key"
                | "contains"
                | "entry"
                | "keys"
                | "values"
                | "values_mut"
                | "iter"
                | "iter_mut"
                | "clear"
                | "retain"
                | "drain"
        ),
        "Option" | "Result" => matches!(
            method,
            "map"
                | "and_then"
                | "unwrap"
                | "expect"
                | "unwrap_or"
                | "unwrap_or_else"
                | "unwrap_or_default"
                | "ok"
                | "err"
                | "is_some"
                | "is_none"
                | "is_ok"
                | "is_err"
                | "as_ref"
                | "as_mut"
                | "take"
                | "ok_or"
                | "ok_or_else"
                | "map_err"
                | "or_else"
                | "filter"
                | "cloned"
                | "copied"
                | "iter"
                | "unwrap_err"
        ),
        _ => false,
    }
}

/// [`emit_unconstrained_blanket_method_call`] on a receiver of a type the workspace does not
/// declare (`type_name`, when known). Its inherent methods win over a blanket trait's, so a
/// known standard inherent method ([`rust_std_inherent_method`]) never reaches the blanket
/// impl: the call stays on the external type.
fn emit_blanket_on_foreign_receiver(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    type_name: Option<&str>,
    out: &mut ResolutionOutput,
) -> bool {
    !type_name.is_some_and(|name| rust_std_inherent_method(name, &call.callee))
        && emit_unconstrained_blanket_method_call(index, registry, caller_id, call, out)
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
        for (import_idx, import) in
            file.imports
                .iter()
                .enumerate()
                .filter(|&(import_idx, import)| {
                    !records_call_site(import)
                        && scopes.import_binds_at(import_idx, import, call.span)
                })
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
    let supp_start = out.suppressed.len();
    for (import_idx, _, symbol) in &targets {
        match match_import_at_with_symbol(
            index,
            registry,
            call.file_id,
            *import_idx,
            &call.callee,
            0,
        ) {
            Some((
                ResolvedType::External {
                    is_stdlib,
                    origin,
                    member: _,
                },
                resolved_symbol,
            )) => {
                let effective = resolved_symbol.as_deref().unwrap_or(symbol);
                push_external(
                    index,
                    registry,
                    call,
                    caller_id,
                    (is_stdlib, &origin, None),
                    effective,
                    out,
                );
            }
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
    if out.edges.len() == start
        && out.externals.len() == externals
        && out.suppressed.len() == supp_start
    {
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
        && let Some(ResolvedType::External {
            is_stdlib,
            origin,
            member: _,
        }) = match_file_import(index, registry, target, alias)
    {
        push_external(
            index,
            registry,
            call,
            caller_id,
            (is_stdlib, &origin, None),
            alias,
            out,
        );
    }
    true
}

/// Returns `true` if `name` is bound in scope to a function type (`func(...)` or an alias to one),
/// or is a local bound from a member read (`run := ext.Run`, a method value or function-typed
/// field) that [`emit_function_values`] could not follow: the local shadows every same-named
/// function, so the call goes through the value.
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
    if matches!(binding.source, BindingSource::FieldAccess { expr: _ })
        && binding.enclosing_callable.is_some()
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
    emit_package_call_depth(
        index,
        caller_id,
        (dir, PackageRef::Imported),
        callee,
        line,
        0,
        out,
    )
}

/// How a call reaches the package directory [`emit_package_call_depth`] searches.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PackageRef {
    /// A bare call naming a function of the caller's own package (its directory).
    Own,
    /// A call through an import or a package-typed value (`foo.Run()`).
    Imported,
}

/// Whether `callable`, declared in a module or package other than (or besides) the caller's
/// file, is visible from `from_file` under the access rules its language enforces: a
/// file-private callable (C `static`, Swift `private`, Java `private`, Rust private item of
/// a leaf module) only from its own file; a module-internal one (Go unexported, Rust
/// `pub(crate)`, Java package-private, Swift `internal`) only from its module. Python's
/// `_name` is a naming convention the interpreter never enforces, so it does not hide.
fn callable_visible_from(index: &Workspace, callable: &IndexedCallable, from_file: FileId) -> bool {
    match callable.visibility {
        Visibility::Module => {
            callable.visible_from_module(index, from_file)
                || index
                    .files
                    .get(callable.file_id.idx())
                    .is_some_and(|file| file.language_id == "python")
        }
        Visibility::File => callable.file_id == from_file,
        Visibility::Unknown | Visibility::Public => true,
    }
}

/// Whether a free function found by name in a package directory is one a call from
/// `caller` can reach: written in the caller's language family (a directory scope never
/// crosses languages), visible from the caller ([`callable_visible_from`]), and, in Go, of
/// the package the call names. A bare Go call names its own `package` clause (a `foo_test`
/// or `main` file shares the directory, not the package) and never a `_test.go` file from a
/// non-test file; an imported Go package is the directory's non-test, non-`main` package
/// (plus the package's own `_test.go` exports for an external test package in that
/// directory).
fn package_member_reachable(
    index: &Workspace,
    caller: &IndexedFile,
    callable: &IndexedCallable,
    via: PackageRef,
) -> bool {
    let Some(target) = index.files.get(callable.file_id.idx()) else {
        return false;
    };
    if uhdiff_index::language_family(target.language_id)
        != uhdiff_index::language_family(caller.language_id)
        || !callable_visible_from(index, callable, caller.id)
    {
        return false;
    }
    if target.language_id != "go" {
        return true;
    }
    let test_visible = !target.is_test || (caller.is_test && caller.dir_path == target.dir_path);
    match via {
        PackageRef::Own => target.package == caller.package && test_visible,
        PackageRef::Imported => {
            test_visible
                && target
                    .package
                    .as_deref()
                    .is_none_or(|package| package != "main" && !package.ends_with("_test"))
        }
    }
}

/// Recursive helper for [`emit_package_call`], bounded by `depth`.
#[expect(
    clippy::too_many_lines,
    reason = "resolves direct callables, cfg-gated re-export alternatives, and module aliases"
)]
fn emit_package_call_depth(
    index: &Workspace,
    caller_id: CallableId,
    (dir, via): (&str, PackageRef),
    callee: &str,
    line: u32,
    depth: u8,
    out: &mut ResolutionOutput,
) -> bool {
    let start_edge_idx = out.edges.len();
    let mut matched = false;
    let caller_file = index
        .callables
        .get(caller_id.idx())
        .and_then(|caller| index.files.get(caller.file_id.idx()));
    for cid in index.scope_callables_named(dir, callee) {
        if let Some(callable) = index.callables.get(cid.idx())
            && callable.owner_type.is_none()
            && caller_file
                .is_none_or(|caller| package_member_reachable(index, caller, callable, via))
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
        // Likewise a Python module that defines the function in one branch and imports it
        // in another (`if WIN: from ._win import f` / `else: def f(): ...`): an importer
        // of `f` gets either. A module-level import a later `def` rebinds outright is
        // dropped by the adapter, so one still listed is such an alternative.
        {
            let mut any_reexport = false;
            for (import_idx, import) in file.imports.iter().enumerate() {
                if import.is_glob || import.is_private {
                    continue;
                }
                if import.alias.as_deref().or(import.symbol.as_deref()) != Some(callee) {
                    continue;
                }
                if !with_file_import_scopes(index, scope_file, |scopes| {
                    scopes.is_module_level(import_idx)
                }) {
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
                        (&target_file.rel_path, via),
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
                (dir, via),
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
    // Explicit module-level imports of the name from different places that each led to a
    // function: the name's alternatives (one per branch of a `try` / `if`).
    let mut explicit: Vec<(&str, Option<&str>)> = Vec::new();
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
            && (!import.is_glob || index.glob_export_listed(target_id, target_name))
            && let Some(target_file) = index.files.get(target_id.idx())
            && emit_package_call_depth(
                index,
                caller_id,
                (&target_file.rel_path, via),
                target_name,
                line,
                depth.saturating_add(1),
                out,
            )
        {
            matched = true;
            let target = (import.path.as_str(), import.symbol.as_deref());
            if !import.is_glob
                && !explicit.contains(&target)
                && with_file_import_scopes(index, scope_file, |scopes| {
                    scopes.is_module_level(import_idx)
                })
            {
                explicit.push(target);
            }
        }
    }
    if explicit.len() > 1 {
        for edge in out.edges.iter_mut().skip(start_edge_idx) {
            edge.possible = edge
                .possible
                .or(Some(PossibleReason::AlternativeDefinition));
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
        // An import that names the very function the file declares (`use super::foo` in an
        // inline `mod tests` of the file declaring `foo`) is no alternative to it.
        let local: Vec<CallableId> = out
            .edges
            .get(before..)
            .unwrap_or_default()
            .iter()
            .map(|edge| edge.to)
            .collect();
        if resolve_bare_import(index, registry, caller_id, call, &mut imported)
            && !(imported.externals.is_empty()
                && imported.edges.iter().all(|edge| local.contains(&edge.to)))
        {
            imported.edges.retain(|edge| !local.contains(&edge.to));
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
    if emit_rebound_file_call(index, caller_id, file_id, callee, line, out) {
        return true;
    }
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

/// Links a call made by `file_id`'s own module initializer (a module-level statement) at
/// `line` to the definitions of `callee` that are bound at that point when one of them is
/// later superseded ([`uhdiff_index::IndexedCallable::superseded_at`]): `def f(): ...`,
/// `f()`, `def f(): ...` runs the first. Name lookups otherwise never see a superseded
/// definition. Returns `false` (nothing emitted) when no superseded definition is involved.
fn emit_rebound_file_call(
    index: &Workspace,
    caller_id: CallableId,
    file_id: FileId,
    callee: &str,
    line: u32,
    out: &mut ResolutionOutput,
) -> bool {
    if !index
        .callables
        .get(caller_id.idx())
        .is_some_and(|caller| caller.is_initializer && caller.file_id == file_id)
    {
        return false;
    }
    let bound: Vec<&IndexedCallable> = index
        .callables_by_file
        .get(file_id.idx())
        .into_iter()
        .flatten()
        .filter_map(|cid| index.callables.get(cid.idx()))
        .filter(|callable| {
            callable.owner_type.is_none()
                && !callable.is_initializer
                && callable.name == callee
                && callable.span.start_line < line
                && callable.superseded_at.is_none_or(|at| line < at)
        })
        .collect();
    if !bound
        .iter()
        .any(|callable| callable.superseded_at.is_some())
    {
        return false;
    }
    for callable in bound {
        out.edges.push(ResolvedEdge {
            from: caller_id,
            to: callable.id,
            dispatch: DispatchKind::Direct,
            line,
            possible: None,
        });
    }
    true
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
        && emit_package_call_depth(
            index,
            caller_id,
            (&file.dir_path, PackageRef::Own),
            callee,
            line,
            0,
            out,
        )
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
                    && (callable.visible_from_module(index, file.id)
                        || target.is_some_and(|other| is_header_path(&other.rel_path)))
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
#[expect(
    clippy::too_many_arguments,
    reason = "package-scoped then global fallback with C-ABI export index"
)]
fn emit_same_package_or_global(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    file_id: FileId,
    callee: &str,
    line: u32,
    package_values: &PackageValues<'_>,
    out: &mut ResolutionOutput,
) -> bool {
    emit_scoped_bare_call(index, registry, caller_id, file_id, callee, line, out)
        || emit_global_unique_call(
            index,
            registry,
            caller_id,
            (file_id, true),
            callee,
            line,
            package_values,
            out,
        )
}

/// Whether a bare call written in `caller` may link, by name, to `callable` declared in
/// `target` (another language) through the C ABI, the one bridge a bare call crosses: Rust
/// (`extern "C" { fn f(); }`), Swift (a bridging header) and Zig (`extern fn`) call C
/// functions, and C calls Rust `#[no_mangle]`/`#[export_name]` and Zig `export fn`
/// definitions. Private (`File` / `Module`) items never link across the C ABI.
fn links_over_c_abi(
    caller: &IndexedFile,
    callable: &IndexedCallable,
    target: &IndexedFile,
    symbol: &str,
) -> bool {
    if matches!(callable.visibility, Visibility::File | Visibility::Module) {
        return false;
    }
    match target.language_id {
        "cpp" => matches!(caller.language_id, "rust" | "swift" | "zig"),
        "rust" => {
            caller.language_id == "cpp"
                && (callable.is_c_exported || callable.c_abi_export.is_some())
                && callable.c_abi_export.as_deref().unwrap_or(&callable.name) == symbol
        }
        "zig" => caller.language_id == "cpp",
        _ => false,
    }
}

/// Global-unique fallback, after every scope tier missed: the only free function of that name
/// in the caller's language family, else (with `ffi`: C calling a Rust `#[no_mangle]` or Zig
/// `export fn`, Rust calling C) the only one reachable over the C ABI ([`links_over_c_abi`]).
/// Methods and functions hidden from the caller never match. Nothing in scope names the
/// target, so the edge is possible (`fallback-name-match`).
#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "global fallback lookup across same-language and C-ABI export symbols"
)]
fn emit_global_unique_call(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    (file_id, ffi): (FileId, bool),
    callee: &str,
    line: u32,
    package_values: &PackageValues<'_>,
    out: &mut ResolutionOutput,
) -> bool {
    let Some(file) = index.files.get(file_id.idx()) else {
        return false;
    };
    let adapter = registry.by_id(file.language_id);
    let family = uhdiff_index::language_family(file.language_id);
    let mut same_lang_count = 0_u8;
    let mut same_lang_target = None;
    let mut ffi_count = 0_u8;
    let mut ffi_target = None;
    let mut seen_ffi: Vec<CallableId> = Vec::new();
    for cid in index.callables_named(callee).into_iter().flatten() {
        let Some(callable) = index.callables.get(cid.idx()) else {
            continue;
        };
        if callable.kind != CallableKind::Function
            || callable.owner_type.is_some()
            || !callable_visible_from(index, callable, file_id)
        {
            continue;
        }
        let Some(target) = index.files.get(callable.file_id.idx()) else {
            continue;
        };
        if uhdiff_index::language_family(target.language_id) == family {
            if same_lang_count == 0 {
                same_lang_target = Some(*cid);
            }
            same_lang_count = same_lang_count.saturating_add(1);
            if same_lang_count >= 2 {
                break;
            }
            continue;
        }
        if ffi && links_over_c_abi(file, callable, target, callee) && !seen_ffi.contains(cid) {
            seen_ffi.push(*cid);
            if ffi_count == 0 {
                ffi_target = Some(*cid);
            }
            ffi_count = ffi_count.saturating_add(1);
        }
    }
    if ffi
        && same_lang_count == 0
        && file.language_id == "cpp"
        && let Some(cids) = package_values.c_abi_exports.get(callee)
    {
        for &cid in cids {
            if seen_ffi.contains(&cid) {
                continue;
            }
            let Some(callable) = index.callables.get(cid.idx()) else {
                continue;
            };
            let Some(target) = index.files.get(callable.file_id.idx()) else {
                continue;
            };
            if callable.kind == CallableKind::Function
                && callable.owner_type.is_none()
                && callable_visible_from(index, callable, file_id)
                && links_over_c_abi(file, callable, target, callee)
            {
                seen_ffi.push(cid);
                if ffi_count == 0 {
                    ffi_target = Some(cid);
                }
                ffi_count = ffi_count.saturating_add(1);
            }
        }
    }
    let (pool_count, pool_target) = if same_lang_count > 0 {
        (same_lang_count, same_lang_target)
    } else {
        (ffi_count, ffi_target)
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

/// Whether `rel_path` names a C/C++ header, whose text an `#include` pastes into the
/// including file.
fn is_header_path(rel_path: &str) -> bool {
    let ext = rel_path.rsplit_once('.').map_or("", |(_, ext)| ext);
    matches!(
        ext.to_ascii_lowercase().as_str(),
        "h" | "hh" | "hpp" | "hxx" | "h++" | "inc" | "inl" | "ipp" | "tcc"
    )
}

/// Searches files imported by `file_id` breadth-first (transitively, nearest level first) for
/// free functions named `callee`, returning `true` once a level matched. A file-local
/// function of a companion source file never matches ([`is_header_path`]).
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
        let level_start = out.edges.len();
        for target in &next {
            let _matched = emit_file_call(index, caller_id, *target, callee, line, out);
        }
        // An `#include` pastes a header's text, `static` functions included; a companion
        // source file (`foo.cc` for `foo.h`) is another translation unit, whose `static`
        // (file-local) functions the caller never sees.
        retain_from(&mut out.edges, level_start, |edge| {
            index.callables.get(edge.to.idx()).is_none_or(|target| {
                target.visible_from_file(file_id)
                    || index
                        .files
                        .get(target.file_id.idx())
                        .is_some_and(|target_file| is_header_path(&target_file.rel_path))
            })
        });
        if out.edges.len() > level_start {
            return true;
        }
        if next.is_empty() {
            return false;
        }
        frontier = next;
    }
    false
}

/// `(origin, member)` with a stdlib type named without its module ([`push_external`]) moved
/// into the module the adapter says declares it ([`Adapter::stdlib_type_module`]): `Option`
/// (no member) becomes `core::option` + `Option`; `std` + `HashMap.m` becomes
/// `std::collections` + `HashMap.m`. A stdlib alias type is moved into the module that
/// declares it under the same name ([`Adapter::stdlib_type_alias`]): Go `os` + `FileInfo.Mode`
/// becomes `io/fs` + `FileInfo.Mode`.
fn stdlib_type_origin<'name>(
    index: &Workspace,
    registry: &Registry,
    call: &IndexedCall,
    origin: &'name str,
    member: Option<&'name str>,
) -> (&'name str, Option<&'name str>) {
    if let Some(path) = member
        && let Some(adapter) = call_adapter(index, registry, call)
        && adapter.is_stdlib_import(origin)
    {
        let ty = path.split('.').next().unwrap_or(path);
        if let Some((module, name)) = adapter.stdlib_type_alias(origin, ty)
            && name == ty
        {
            return (module, Some(path));
        }
    }
    if origin.contains(['.', '/', ':']) {
        return (origin, member);
    }
    let Some(adapter) = call_adapter(index, registry, call) else {
        return (origin, member);
    };
    member.map_or_else(
        || {
            adapter
                .stdlib_type_module(origin)
                .map_or((origin, None), |module| (module, Some(origin)))
        },
        |path| {
            let ty = path.split('.').next().unwrap_or(path);
            match adapter.stdlib_type_module(ty) {
                Some(module) if adapter.is_stdlib_import(origin) => (module, Some(path)),
                _ => (origin, Some(path)),
            }
        },
    )
}

/// The boundary target `{origin}.{member}.{callee}` of `callee` reached through the type or
/// member path `member` of the external module `origin` (`net/http.Client.Get`,
/// `std::collections.HashMap.insert`), or `{origin}.{callee}` for a function of the module
/// itself (`net/http.Get`). A `member` that `origin` already ends with (Java's
/// `java.util.List`) is not repeated; one that only equals it is a member of that name
/// (Python `datetime` + `datetime` -> `datetime.datetime.now`).
pub(crate) fn external_target(origin: &str, member: Option<&str>, callee: &str) -> String {
    member
        .filter(|path| {
            !path.is_empty()
                && !origin
                    .strip_suffix(*path)
                    .is_some_and(|head| head.ends_with(['.', '/', ':', '$']))
        })
        .map_or_else(
            || format!("{origin}.{callee}"),
            |path| format!("{origin}.{path}.{callee}"),
        )
}

/// cgo: `C.f(..)` in a Go file calls the C function `f` its preamble declares. When the
/// workspace defines such a function (a free C or C++ function with a body, visible outside
/// its file), the call is an edge to it: certain when exactly one is defined in the Go
/// package's own directory, whose C sources cgo compiles into the package; else `possible`
/// ([`PossibleReason::FallbackNameMatch`]) to the only one in the workspace, since which
/// library the preamble links is not known. `false` when there is none, or several (the
/// call stays the `ext::C.f` boundary), and for a function the preamble itself defines.
fn emit_cgo_call(
    index: &Workspace,
    call: &IndexedCall,
    caller_id: CallableId,
    callee: &str,
    out: &mut ResolutionOutput,
) -> bool {
    let Some(file) = index.files.get(call.file_id.idx()) else {
        return false;
    };
    if file.language_id != "go" {
        return false;
    }
    let cgo_key = format!("{{cgo}}{callee}");
    let find_preamble = |search_file: FileId| -> Option<CallableId> {
        let target = index
            .file_bindings_named(search_file, &cgo_key)
            .filter(|binding| binding.enclosing_callable.is_none())
            .find_map(|binding| {
                if let BindingSource::FunctionValue { target } = &binding.source {
                    Some(target.as_str())
                } else {
                    None
                }
            })?;
        index
            .file_callables_named(search_file, target)
            .iter()
            .copied()
            .find(|cid| {
                index.callables.get(cid.idx()).is_some_and(|callable| {
                    callable.kind == CallableKind::Function
                        && callable.owner_type.is_none()
                        && callable.has_body
                })
            })
    };
    if let Some(target) = find_preamble(call.file_id).or_else(|| {
        index
            .files_in_dir(&file.dir_path)
            .iter()
            .copied()
            .filter(|&fid| {
                fid != call.file_id
                    && index
                        .files
                        .get(fid.idx())
                        .is_some_and(|other| other.language_id == "go")
            })
            .find_map(find_preamble)
    }) {
        out.edges.push(ResolvedEdge {
            from: caller_id,
            to: target,
            dispatch: DispatchKind::Direct,
            line: call.span.start_line,
            possible: None,
        });
        return true;
    }
    let mut beside: Vec<CallableId> = Vec::new();
    let mut anywhere: Vec<CallableId> = Vec::new();
    for &cid in index.callables_named(callee).into_iter().flatten() {
        let Some(callable) = index.callables.get(cid.idx()) else {
            continue;
        };
        let Some(target) = index.files.get(callable.file_id.idx()) else {
            continue;
        };
        if callable.kind != CallableKind::Function
            || callable.owner_type.is_some()
            || !callable.has_body
            || callable.visibility == Visibility::File
            || uhdiff_index::language_family(target.language_id) != "cpp"
        {
            continue;
        }
        if target.dir_path == file.dir_path {
            beside.push(cid);
        }
        anywhere.push(cid);
    }
    let (target, possible) = match (beside.as_slice(), anywhere.as_slice()) {
        (&[only], _) => (only, None),
        (&[], &[only]) => (only, Some(PossibleReason::FallbackNameMatch)),
        _ => return false,
    };
    out.edges.push(ResolvedEdge {
        from: caller_id,
        to: target,
        dispatch: DispatchKind::Direct,
        line: call.span.start_line,
        possible,
    });
    true
}

/// Resolves a bare C/C++ (or cgo preamble) call `callee(...)` to a `//export <callee>` Go
/// function in the same directory (`{export}<callee>` binding emitted by `uhdiff-go`).
fn emit_c_to_go_export_call(
    index: &Workspace,
    call: &IndexedCall,
    caller_id: CallableId,
    callee: &str,
    out: &mut ResolutionOutput,
) -> bool {
    let Some(file) = index.files.get(call.file_id.idx()) else {
        return false;
    };
    let export_key = format!("{{export}}{callee}");
    let mut targets: Vec<CallableId> = Vec::new();
    for &fid in index.files_in_dir(&file.dir_path) {
        if index
            .files
            .get(fid.idx())
            .is_none_or(|other| other.language_id != "go")
        {
            continue;
        }
        for binding in index
            .file_bindings_named(fid, &export_key)
            .filter(|binding| binding.enclosing_callable.is_none())
        {
            let BindingSource::FunctionValue { target } = &binding.source else {
                continue;
            };
            for &cid in index.file_callables_named(fid, target) {
                if index.callables.get(cid.idx()).is_some_and(|callable| {
                    callable.kind == CallableKind::Function
                        && callable.owner_type.is_none()
                        && callable.has_body
                }) && !targets.contains(&cid)
                {
                    targets.push(cid);
                }
            }
        }
    }
    if targets.is_empty() {
        return false;
    }
    let possible = (targets.len() > 1).then_some(PossibleReason::AlternativeDefinition);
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

/// Records an external boundary hit.
/// Records `call`, which reaches `callee` of the external `origin` (through its type or member
/// path `member`, [`external_target`]), as an external hit; or, when `origin` is a relative
/// import path (`.mod`, `./mod`), which names workspace code it did not find, as unresolved;
/// so is a package of one of the workspace's own modules that is not indexed (a Go package
/// below `testdata/`, which the go tool builds only when it is imported).
#[expect(
    clippy::too_many_lines,
    reason = "each kind of workspace origin that is no boundary is checked in turn"
)]
fn push_external(
    index: &Workspace,
    registry: &Registry,
    call: &IndexedCall,
    caller_id: CallableId,
    (is_stdlib, written_origin, written_member): (bool, &str, Option<&str>),
    callee: &str,
    out: &mut ResolutionOutput,
) {
    if written_origin.starts_with('.') {
        push_unresolved(
            index,
            call,
            "relative import not found in the workspace",
            out,
        );
        return;
    }
    // A property of the runtime's global object (`window.Model.build()`, `globalThis.run()`)
    // is a global name: the workspace's own when it declares one, else a value of the
    // runtime's whose type nothing supplies. Neither is a boundary named by the path.
    match opaque::global_property(
        index,
        registry,
        call,
        (written_origin, written_member),
        callee,
        false,
    ) {
        opaque::GlobalProperty::Workspace => {
            push_unresolved(index, call, GLOBAL_OBJECT_PROPERTY, out);
            return;
        }
        opaque::GlobalProperty::Runtime(found) => {
            opaque::emit(index, registry, caller_id, call, &found, out);
            return;
        }
        opaque::GlobalProperty::Boundary => {}
    }
    // A Bazel label of the workspace's own repository (`//pkg:defs.bzl`) that names no
    // indexed file, or a file without the symbol: workspace code that is missing.
    if index.names_workspace_label(call.file_id, written_origin) {
        let reason = "label of the workspace's own repository not found";
        // A loaded symbol is recorded as its exported name on its local one
        // (`load(.., lib = "go_library")`: `lib.go_library`); the source calls `lib()`.
        let loaded_as = call.qualifier.as_deref().filter(|local| {
            index.files.get(call.file_id.idx()).is_some_and(|file| {
                file.imports.iter().any(|import| {
                    import.symbol.as_deref() == Some(call.callee.as_str())
                        && import.alias.as_deref().or(import.symbol.as_deref()) == Some(*local)
                })
            })
        });
        if let Some(local) = loaded_as
            && let Some(file) = index.files.get(call.file_id.idx())
        {
            out.unresolved.push(UnresolvedCall {
                file: file.rel_path.clone(),
                line: call.span.start_line,
                expression: format!("{local}()"),
                reason: reason.to_owned(),
            });
        } else {
            push_unresolved(index, call, reason, out);
        }
        return;
    }
    if written_origin == "C"
        && written_member.is_none()
        && emit_cgo_call(index, call, caller_id, callee, out)
    {
        return;
    }
    if index
        .files
        .get(call.file_id.idx())
        .is_some_and(|file| file.language_id == "go")
        && index
            .generated_extras
            .is_generated_go_module(written_origin)
    {
        let target = external_target(written_origin, written_member, callee);
        out.externals.push(ExternalHit {
            from: caller_id,
            id: format!("ext::generated::{target}"),
            kind: ExternalKind::Generated,
            origin: written_origin.to_owned(),
            target,
            line: call.span.start_line,
            dispatch: DispatchKind::Direct,
            possible: None,
        });
        return;
    }
    if let Some(dir) = index
        .files
        .get(call.file_id.idx())
        .and_then(|file| index.workspace_module_package(file.language_id, written_origin))
        .filter(|dir| go_tool_ignored_dir(dir))
    {
        push_unresolved(
            index,
            call,
            &format!("package of the workspace module not indexed: {dir}/"),
            out,
        );
        return;
    }
    // A specifier a workspace manifest maps (`tsconfig.json` `paths`, a workspace package)
    // to a file the workspace does not hold: missing workspace code, not a dependency.
    if let Some(mapping) = index.unmapped_workspace_import(call.file_id, written_origin) {
        push_unresolved(
            index,
            call,
            &format!("import mapped by {mapping} names no workspace file"),
            out,
        );
        return;
    }
    // A builtin class no import brings in (Python `class AppError(Exception)`, whose
    // `super().__init__()` reaches `Exception`): the method is the language's own, as on a
    // value of the builtin type, and no library boundary.
    if let Some(adapter) = call_adapter(index, registry, call)
        && adapter.is_builtin_type(written_origin)
        && written_member.is_none_or(|member| member == written_origin)
    {
        if adapter.is_builtin_type_method(callee) {
            out.suppressed.push(Suppression::BuiltinOnBuiltinReceiver);
        } else {
            push_unresolved(index, call, "method not found on receiver type", out);
        }
        return;
    }
    let line = call.span.start_line;
    let kind = if is_stdlib {
        ExternalKind::Stdlib
    } else {
        ExternalKind::Dependency
    };
    let (origin, target) = external_boundary_name(
        index,
        registry,
        call,
        written_origin,
        written_member,
        callee,
    );
    // A method the stdlib type surely lacks (`Vec.idx`): the receiver's type was misjudged,
    // and the boundary would name an API that does not exist. In Java, JDK version gaps
    // (`Stream.gather`, `Reader.of`, `Thread.destroy`) become condensed opaque stdlib chains.
    if is_stdlib
        && call_adapter(index, registry, call)
            .is_some_and(|adapter| adapter.lacks_stdlib_member(&target))
    {
        if index
            .files
            .get(call.file_id.idx())
            .is_some_and(|file| file.language_id == "java")
        {
            opaque::emit_stdlib_gap(index, registry, caller_id, call, &target, out);
        } else {
            push_unresolved(index, call, "method not found on receiver type", out);
        }
        return;
    }
    let id = format!("ext::{target}");
    out.externals.push(ExternalHit {
        from: caller_id,
        id,
        kind,
        origin,
        target,
        line,
        dispatch: DispatchKind::Direct,
        possible: None,
    });
}

/// The `(origin, target)` a boundary of `callee`, reached through the member path
/// `written_member` of the external `written_origin`, is named by ([`external_target`]).
fn external_boundary_name(
    index: &Workspace,
    registry: &Registry,
    call: &IndexedCall,
    written_origin: &str,
    written_member: Option<&str>,
    callee: &str,
) -> (String, String) {
    // A stdlib type the language makes available without an import (Rust `Option`, `Vec`),
    // or names by its crate root alone (`std.HashMap`), is named by the module that declares
    // it, as when it is imported (`ext::std::collections.HashMap.insert`).
    // A path on such a type (`Option` + `iter.any`) is the type's own member path.
    let typed_path = written_member
        .filter(|_| !written_origin.contains(['.', '/', ':']))
        .and_then(|path| {
            let module = call_adapter(index, registry, call)?.stdlib_type_module(written_origin)?;
            Some((module, format!("{written_origin}.{path}")))
        });
    let (origin, member) = match &typed_path {
        Some((module, path)) => (*module, Some(path.as_str())),
        None => stdlib_type_origin(index, registry, call, written_origin, written_member),
    };
    (origin.to_owned(), external_target(origin, member, callee))
}

/// Unresolved reason for a member call whose receiver has no inferred type, so the method it
/// runs cannot be chosen.
pub const UNKNOWN_RECEIVER_TYPE: &str = "unknown receiver type";

/// Unresolved reason for a call through a property of the runtime's global object.
///
/// The property's name is one the workspace declares ([`Adapter::is_global_object`]:
/// `window.Model.build()`, `globalThis.run()`): a workspace value reached through the global
/// object, not a boundary.
pub const GLOBAL_OBJECT_PROPERTY: &str = "property of the global object the workspace declares";

/// Unresolved reason for a method call on an external value whose type is unknown.
///
/// The value is the result of an external call (`re.compile("x").get()` without a known
/// return type), a field of an external value (`resp.Body.Close()`), or a package variable
/// (`os.Stdout.Stat()`). Its boundary would have to be named by the access path
/// (`ext::re.compile.get`), which names nothing real; the first, typed step keeps its own
/// boundary (`ext::re.compile`).
pub const METHOD_ON_UNTYPED_EXTERNAL_VALUE: &str = "method on untyped external value";

/// Unresolved reason for a builtin-named method call on a receiver with no inferred type.
///
/// The method name is also a builtin/standard-library method of the caller's language
/// (`push`, `len`, `is_empty`) while some workspace callable of that language declares a
/// method of that name: most likely a standard-library call, but not provably one. Distinct
/// from [`UNKNOWN_RECEIVER_TYPE`] so consumers can count or filter these separately.
pub const BUILTIN_NAME_UNTYPED_RECEIVER: &str = "builtin method name on untyped receiver";

/// Reason prefix of an unresolved call on a workspace value a standard-library step lost the
/// type of (the step's boundary follows, in backquotes).
///
/// The library's signature is known, so the value is one that flowed in, and no external
/// code hides it ([`opaque`]).
pub const TYPE_LOST_IN_STDLIB: &str = "receiver type lost in standard-library call";

/// Whether the module-relative package directory `dir` is one the Go tool ignores
/// (a `testdata` segment, or a segment starting with `_` or `.`): its code exists but is
/// never indexed, so a call into it is missing workspace code. A module package outside
/// those directories that the workspace lacks is out-of-tree code (generated, not checked
/// in) and stays a boundary.
fn go_tool_ignored_dir(dir: &str) -> bool {
    dir.split('/')
        .any(|seg| seg == "testdata" || seg.starts_with('_') || seg.starts_with('.'))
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
        // A bare callee may be a call result named through a path alias
        // (`pkg.make(1)()`): spelled as written, like a qualifier.
        || format!("{}()", source_spelling(index, call.file_id, &call.callee)),
        |qual| {
            let spelled = source_spelling(index, call.file_id, qual);
            // A value called in place (`table[key]()`), which an extractor records as its
            // `__call__`, is reported as written.
            if call.callee == "__call__" {
                format!("{spelled}()")
            } else {
                format!("{spelled}.{}()", call.callee)
            }
        },
    );
    out.unresolved.push(UnresolvedCall {
        file,
        line: call.span.start_line,
        expression,
        reason: reason.to_owned(),
    });
}

/// `qualifier` as the source spells it: an extractor names a path written in an expression
/// (`crate::x::Gone::make()`) through a synthetic import whose alias is the path with its
/// separators replaced (`crate__x__Gone`), so that the chain splits on `.` only. Reported
/// text names the path, never the alias.
fn source_spelling<'qual>(
    index: &Workspace,
    file_id: FileId,
    qualifier: &'qual str,
) -> Cow<'qual, str> {
    let head_len = qualifier
        .find(['.', '(', '#', '?'])
        .unwrap_or(qualifier.len());
    let (head, rest) = qualifier.split_at(head_len);
    if !head.contains("__") {
        return Cow::Borrowed(qualifier);
    }
    let spelled = head.replace("__", "::");
    let is_path_alias = index.files.get(file_id.idx()).is_some_and(|file| {
        file.imports.iter().any(|import| {
            import.alias.as_deref() == Some(head)
                && import.symbol.as_deref().map_or_else(
                    || import.path == spelled,
                    |symbol| {
                        spelled
                            .strip_suffix(symbol)
                            .and_then(|path| path.strip_suffix("::"))
                            == Some(import.path.as_str())
                    },
                )
        })
    });
    // Only a language that reaches modules through `::` writes the path that way; one that
    // writes `pkg.missing.run()` is spelled with dots below.
    if is_path_alias && marks_path_qualifiers(index, file_id) {
        return Cow::Owned(format!("{spelled}{rest}"));
    }
    // A dotted chain written in an expression (`pkg.sub.run()`, alias `pkg__sub`) is spelled
    // with the dots its import path uses; the alias ends in the name the import ends in.
    let last = head.rsplit("__").next().unwrap_or(head);
    let is_dotted_alias = index.files.get(file_id.idx()).is_some_and(|file| {
        file.imports.iter().any(|import| {
            import.alias.as_deref() == Some(head)
                && !head.starts_with('_')
                && !import.path.contains("::")
                && import.symbol.as_deref().map_or_else(
                    || import.path.rsplit(['.', '/']).next() == Some(last),
                    |symbol| symbol == last,
                )
        })
    });
    if is_dotted_alias {
        Cow::Owned(format!("{}{rest}", head.replace("__", ".")))
    } else {
        Cow::Borrowed(qualifier)
    }
}
