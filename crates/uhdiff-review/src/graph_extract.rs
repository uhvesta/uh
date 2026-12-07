//! Graph & diff extraction helpers powering `uhdiff review` and `uhdiff explore`.

use alloc::borrow::Cow;
use alloc::collections::{BTreeMap, BTreeSet, VecDeque};
use alloc::sync::Arc;
use core::num::NonZero;
use core::slice;
use std::collections::{HashMap, HashSet};
use std::fs;
use std::io::{self, BufRead as _, BufReader, BufWriter, Read as _, Write as _};
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::RwLock;
use std::thread;

use uhdiff_hir::edge::{DispatchKind, ExternalKind, PossibleReason, UnresolvedCall};
use uhdiff_hir::hir::{Callable, TypeDecl, TypeKind};
use uhdiff_hir::language::Registry;
use uhdiff_hir::parse::discover;
use uhdiff_index::ExtractedFile;
use uhdiff_pipeline::diff as core_diff;
use uhdiff_pipeline::pipeline::{self, BoundaryMode, DagLayer, DagOptions, DualDagRequest};
use uhdiff_report::{Dag, DagEdge, DagMember, DagNode, DagNodeKind, ExternalBoundary};

use super::model::{
    DiffHunk, DiffLine, LayerDag, LinksResponse, PeekNode, PeekResponse, RefsResponse,
    RepoLineLink, RepoReference, RepoSymbol, RepoSymbolIndex, ReviewDagEdge, ReviewDagNode,
    ReviewExternal, ReviewFile, ReviewInlayDiff, ReviewInternalCall, ReviewMember,
    ReviewMemberDiff, ReviewUnresolved,
};
use super::patch::{classify_path, is_generated_path};

/// Combined output of [`build_diff_layers`].
pub(crate) struct DiffLayersOutput {
    /// Diffed callable call graph DAG.
    pub functions_dag: LayerDag,
    /// Diffed type/schema dependency DAG.
    pub types_dag: LayerDag,
    /// Head-side source lines for unchanged bridge/neighbor files not in `files`.
    pub source_cache: BTreeMap<String, Vec<String>>,
    /// Base-side source lines for removed files and files containing removed symbols.
    pub base_source_cache: BTreeMap<String, Vec<String>>,
    /// Full head-revision repository symbol & link index for on-demand click-to-peek.
    pub symbol_index: RepoSymbolIndex,
}

/// Combined output of [`build_explore_layers`].
pub(crate) struct ExploreLayersOutput {
    /// Discovered files with source lines.
    pub files: Vec<ReviewFile>,
    /// Full callable call graph DAG.
    pub functions_dag: LayerDag,
    /// Full type/schema dependency DAG.
    pub types_dag: LayerDag,
    /// Full repository symbol & link index for on-demand click-to-peek.
    pub symbol_index: RepoSymbolIndex,
}

/// Stack-allocated path of 1..=4 unchanged bridge hops (zero heap allocations per BFS step).
#[derive(Clone, Copy)]
struct SmallPath<'id> {
    /// Intermediate node IDs in traversal order (only `0..usize::from(len)` are valid).
    hops: [&'id str; 4],
    /// Number of valid entries in `hops` (`1..=4`).
    len: u8,
}

impl<'id> SmallPath<'id> {
    /// Creates a 1-hop path.
    const fn single(hop: &'id str) -> Self {
        Self {
            hops: [hop, "", "", ""],
            len: 1,
        }
    }

    /// Returns the valid slice of intermediate hop IDs.
    fn as_slice(&self) -> &[&'id str] {
        self.hops.get(..usize::from(self.len)).unwrap_or(&[])
    }

    /// Appends `hop` onto a copy of this path when `len < 4`.
    fn pushed(mut self, hop: &'id str) -> Self {
        let idx = usize::from(self.len);
        if let Some(slot) = self.hops.get_mut(idx) {
            *slot = hop;
            self.len = self.len.saturating_add(1);
        }
        self
    }
}

/// Queue state item during unchanged-intermediate bridge synthesis.
type BridgeStep<'id> = (
    &'id str,
    SmallPath<'id>,
    &'id [u32],
    bool,
    Option<PossibleReason>,
);

/// Lightweight directed edge used for generic bridge BFS on both head and base graphs.
struct SimpleEdge<'edge> {
    /// Canonical source node ID.
    from: Cow<'edge, str>,
    /// Canonical target node ID.
    to: Cow<'edge, str>,
    /// 1-based call/reference lines.
    call_lines: &'edge [u32],
    /// Whether the edge is only possible.
    possible: bool,
    /// Reason when `possible` is `true`.
    reason: Option<PossibleReason>,
}

/// Per-file HIR lookup tables eliminating O(N * F) linear scans in `find_type_decl`/`find_callable`.
struct FileHirIndex<'files> {
    /// Type declarations grouped by short name.
    types_by_name: HashMap<&'files str, Vec<&'files TypeDecl>>,
    /// Callables grouped by short name.
    callables_by_name: HashMap<&'files str, Vec<&'files Callable>>,
}

/// Pre-indexed HIR lookup across all extracted files.
struct HirLookupIndex<'files> {
    /// Per-file lookup tables keyed by relative path.
    by_file: HashMap<&'files str, FileHirIndex<'files>>,
}

impl<'files> HirLookupIndex<'files> {
    /// Builds O(1) per-file `(name -> decls)` lookup tables in a single linear pass.
    fn build(files: &'files BTreeMap<String, ExtractedFile>) -> Self {
        let mut by_file = HashMap::with_capacity(files.len());
        for (path, ef) in files {
            let mut types_by_name: HashMap<&'files str, Vec<&'files TypeDecl>> =
                HashMap::with_capacity(ef.hir.types.len());
            for ty in &ef.hir.types {
                types_by_name.entry(ty.name.as_str()).or_default().push(ty);
            }
            let mut callables_by_name: HashMap<&'files str, Vec<&'files Callable>> =
                HashMap::with_capacity(ef.hir.callables.len());
            for cb in &ef.hir.callables {
                callables_by_name
                    .entry(cb.name.as_str())
                    .or_default()
                    .push(cb);
            }
            drop(by_file.insert(
                path.as_str(),
                FileHirIndex {
                    types_by_name,
                    callables_by_name,
                },
            ));
        }
        Self { by_file }
    }

    /// Finds the [`TypeDecl`] matching `node` in O(1) amortized time.
    fn find_type_decl(&self, node: &DagNode) -> Option<&'files TypeDecl> {
        let file_idx = self.by_file.get(node.file.as_str())?;
        let candidates = file_idx.types_by_name.get(node.name.as_str())?;
        candidates
            .iter()
            .copied()
            .find(|ty| ty.span.start_line == node.start_line)
            .or_else(|| candidates.first().copied())
    }

    /// Finds the [`Callable`] matching `node` in O(1) amortized time.
    fn find_callable(&self, node: &DagNode) -> Option<&'files Callable> {
        let file_idx = self.by_file.get(node.file.as_str())?;
        let candidates = file_idx.callables_by_name.get(node.name.as_str())?;
        candidates
            .iter()
            .copied()
            .find(|cb| cb.span.start_line == node.start_line)
            .or_else(|| candidates.first().copied())
    }
}

/// Pre-indexed per-DAG lookup tables eliminating O(N * E) and O(N * U) scans.
struct DagNodeIndices<'dag> {
    /// Outgoing external boundary edges grouped by source node ID.
    ext_edges_by_from: HashMap<&'dag str, Vec<(&'dag ExternalBoundary, &'dag DagEdge)>>,
    /// Unresolved internal calls grouped by file path and sorted by 1-based line number.
    unresolved_by_file: HashMap<&'dag str, Vec<&'dag UnresolvedCall>>,
}

impl<'dag> DagNodeIndices<'dag> {
    /// Builds external-edge and line-sorted unresolved-call indices for one [`Dag`] in O(E + U log U).
    fn build(dag: &'dag Dag, ext_map: &HashMap<&'dag str, &'dag ExternalBoundary>) -> Self {
        let mut ext_edges_by_from: HashMap<
            &'dag str,
            Vec<(&'dag ExternalBoundary, &'dag DagEdge)>,
        > = HashMap::new();
        for edge in &dag.edges {
            if let Some(&ext) = ext_map.get(edge.to.as_str()) {
                ext_edges_by_from
                    .entry(edge.from.as_str())
                    .or_default()
                    .push((ext, edge));
            }
        }
        let mut unresolved_by_file: HashMap<&'dag str, Vec<&'dag UnresolvedCall>> = HashMap::new();
        for call in &dag.unresolved_internal {
            unresolved_by_file
                .entry(call.file.as_str())
                .or_default()
                .push(call);
        }
        #[expect(
            clippy::iter_over_hash_type,
            reason = "sorts each file's unresolved-call list independently in place"
        )]
        for calls in unresolved_by_file.values_mut() {
            if calls.len() > 1 {
                calls.sort_unstable_by_key(|call| call.line);
            }
        }
        Self {
            ext_edges_by_from,
            unresolved_by_file,
        }
    }
}

/// Per-file `(language, is_generated)` cache avoiding repeated path classification per node.
struct FileMetaCache<'reg> {
    /// Registered language adapters.
    registry: &'reg Registry,
    /// Cached `(language, is_generated)` keyed by repo-relative path.
    cache: HashMap<String, (String, bool)>,
}

impl<'reg> FileMetaCache<'reg> {
    /// Creates an empty per-file classification cache.
    fn new(registry: &'reg Registry) -> Self {
        Self {
            registry,
            cache: HashMap::new(),
        }
    }

    /// Returns `(language, is_generated)` for `rel_path`, computing at most once per unique path.
    fn get_or_classify(&mut self, rel_path: &str) -> (String, bool) {
        if let Some((lang, is_gen)) = self.cache.get(rel_path) {
            return (lang.clone(), *is_gen);
        }
        let (lang, _) = classify_path(rel_path, self.registry);
        let is_gen = is_generated_path(rel_path);
        drop(
            self.cache
                .insert(rel_path.to_owned(), (lang.clone(), is_gen)),
        );
        (lang, is_gen)
    }
}

/// Shared diff context passed into [`diff_dags`] for both function and type layers.
struct DiffContext<'ctx> {
    /// Whether this layer is `types_dag` (`true`) or `functions_dag` (`false`).
    is_types: bool,
    /// Registered language adapters.
    registry: &'ctx Registry,
    /// Head-side paths modified, added, or renamed-to.
    changed_paths: &'ctx BTreeSet<String>,
    /// Base-side paths deleted or renamed-from or modified.
    base_touched_paths: &'ctx BTreeSet<String>,
    /// Map of `head_path -> base_path` for renamed files.
    old_paths: &'ctx BTreeMap<String, String>,
    /// Ids of this layer's base nodes containing a deleted line (every member of a recursive
    /// group counts; an initializer only for lines outside the file's other callables).
    base_touched_ids: &'ctx HashSet<String>,
    /// Pre-indexed head HIR lookup.
    head_hir: &'ctx HirLookupIndex<'ctx>,
    /// Pre-indexed base HIR lookup.
    base_hir: &'ctx HirLookupIndex<'ctx>,
    /// Loaded head-side source lines keyed by head file path (for moved-symbol detection).
    head_lines_by_path: &'ctx HashMap<&'ctx str, &'ctx [String]>,
    /// Loaded base-side source lines keyed by base file path (for moved-symbol detection).
    base_lines_by_path: &'ctx HashMap<String, Vec<String>>,
    /// Precomputed Base -> Head return-type, field-type, and type-alias diffs for inline inlays.
    inlay_index: &'ctx ChangedTypeInlayIndex,
}

/// Precomputed language-agnostic diffs of callable return types, struct/class field types, and
/// type-alias targets between Base and Head HIR for inline LSP-style diff inlays.
struct ChangedTypeInlayIndex {
    /// `(head_file, callable_name) -> (old_return_type, new_return_type)`.
    returns: BTreeMap<(String, String), (String, String)>,
    /// Unambiguous `field_name -> (old_field_type, new_field_type)`.
    fields: BTreeMap<String, (String, String)>,
    /// Unambiguous `alias_name -> (old_alias_target, new_alias_target)`.
    aliases: BTreeMap<String, (String, String)>,
}

impl ChangedTypeInlayIndex {
    /// Builds the inlay diff lookup tables in a single pass over Base and Head HIR.
    #[expect(
        clippy::iter_over_hash_type,
        reason = "results are stored in deterministic BTreeMaps with unambiguous conflict handling"
    )]
    fn build(
        base_hir: &HirLookupIndex<'_>,
        head_hir: &HirLookupIndex<'_>,
        old_paths: &BTreeMap<String, String>,
    ) -> Self {
        let mut returns: BTreeMap<(String, String), (String, String)> = BTreeMap::new();
        let mut field_candidates: BTreeMap<String, Option<(String, String)>> = BTreeMap::new();
        let mut alias_candidates: BTreeMap<String, Option<(String, String)>> = BTreeMap::new();

        for (&head_file, head_idx) in &head_hir.by_file {
            let base_file = old_paths.get(head_file).map_or(head_file, String::as_str);
            let Some(base_idx) = base_hir.by_file.get(base_file) else {
                continue;
            };

            // 1. Callable return-type diffs.
            for (&cb_name, head_cbs) in &head_idx.callables_by_name {
                let Some(base_cbs) = base_idx.callables_by_name.get(cb_name) else {
                    continue;
                };
                if head_cbs.len() != 1 || base_cbs.len() != 1 {
                    continue;
                }
                let (Some(h_cb), Some(b_cb)) = (head_cbs.first(), base_cbs.first()) else {
                    continue;
                };
                let old_ret = format_return_types(&b_cb.return_types);
                let new_ret = format_return_types(&h_cb.return_types);
                if !old_ret.is_empty() && !new_ret.is_empty() && old_ret != new_ret {
                    drop(returns.insert(
                        (head_file.to_owned(), cb_name.to_owned()),
                        (old_ret, new_ret),
                    ));
                }
            }

            // 2. Field-type diffs and type-alias target diffs.
            for (&ty_name, head_tys) in &head_idx.types_by_name {
                let Some(base_tys) = base_idx.types_by_name.get(ty_name) else {
                    continue;
                };
                if head_tys.len() != 1 || base_tys.len() != 1 {
                    continue;
                }
                let (Some(h_ty), Some(b_ty)) = (head_tys.first(), base_tys.first()) else {
                    continue;
                };

                // Type alias target change (`type UserId = i32` -> `type UserId = u64`).
                if h_ty.kind == TypeKind::Alias
                    && b_ty.kind == TypeKind::Alias
                    && let (Some(old_t), Some(new_t)) = (&b_ty.alias_target, &h_ty.alias_target)
                {
                    let ot = old_t.trim();
                    let nt = new_t.trim();
                    if !ot.is_empty() && !nt.is_empty() && ot != nt {
                        record_unambiguous(
                            &mut alias_candidates,
                            ty_name,
                            (ot.to_owned(), nt.to_owned()),
                        );
                    }
                }

                // Struct/class field type change (`client: HttpClient` -> `client: GrpcClient`).
                for h_fld in &h_ty.fields {
                    let Some(fname) = h_fld.name.as_deref() else {
                        continue;
                    };
                    if fname.len() < 2 || h_fld.type_name.trim().is_empty() {
                        continue;
                    }
                    let Some(b_fld) = b_ty
                        .fields
                        .iter()
                        .find(|bf| bf.name.as_deref() == Some(fname))
                    else {
                        continue;
                    };
                    let ot = b_fld.type_name.trim();
                    let nt = h_fld.type_name.trim();
                    if !ot.is_empty() && ot != nt {
                        record_unambiguous(
                            &mut field_candidates,
                            fname,
                            (ot.to_owned(), nt.to_owned()),
                        );
                    }
                }
            }
        }

        let fields = field_candidates
            .into_iter()
            .filter_map(|(key, val)| val.map(|pair| (key, pair)))
            .collect();
        let aliases = alias_candidates
            .into_iter()
            .filter_map(|(key, val)| val.map(|pair| (key, pair)))
            .collect();
        Self {
            returns,
            fields,
            aliases,
        }
    }
}

/// Inserts `(old, new)` into `map` if unambiguous; marks `None` on conflicting diffs for the same key.
fn record_unambiguous(
    map: &mut BTreeMap<String, Option<(String, String)>>,
    key: &str,
    pair: (String, String),
) {
    match map.get_mut(key) {
        None => {
            drop(map.insert(key.to_owned(), Some(pair)));
        }
        Some(Some(existing)) if *existing == pair => {}
        Some(slot) => {
            *slot = None;
        }
    }
}

/// Formats a callable's return types into a compact deduplicated display label.
fn format_return_types(types: &[String]) -> String {
    let mut unique: Vec<&str> = Vec::new();
    for raw in types {
        let trimmed = raw.trim();
        if !trimmed.is_empty() && !unique.contains(&trimmed) {
            unique.push(trimmed);
        }
    }
    match unique.as_slice() {
        [] => String::new(),
        [single] => (*single).to_owned(),
        many => format!("({})", many.join(", ")),
    }
}

/// Result of matching nodes between `base_dag` and `head_dag`.
struct NodeAlignment {
    /// `head_node.id -> base_node.id`.
    head_to_base: HashMap<String, String>,
    /// `base_node.id -> head_node.id`.
    base_to_head: HashMap<String, String>,
    /// Base node IDs that exist only in base and represent removed symbols (deterministic order).
    removed_base_order: Vec<String>,
    /// Fast O(1) membership set for removed base node IDs.
    removed_base_ids: HashSet<String>,
}

/// Builds `functions_dag`, `types_dag`, `source_cache`, `base_source_cache`, and enriched `files`
/// for a diff review using true dual-graph diffing (`base_dag ⊕ head_dag`).
#[expect(
    clippy::too_many_arguments,
    reason = "coordinates repo root, revisions, patch text, and optional preloaded PR file maps"
)]
#[expect(
    clippy::too_many_lines,
    reason = "orchestrates dual-DAG extraction, source loading, diffing, and cache population"
)]
pub(crate) fn build_diff_layers(
    root: &Path,
    registry: &Registry,
    patch_text: &str,
    files: &mut [ReviewFile],
    head_rev: Option<&str>,
    base_rev: Option<&str>,
    preloaded_base: Option<&BTreeMap<String, String>>,
    preloaded_head: Option<&BTreeMap<String, String>>,
) -> io::Result<DiffLayersOutput> {
    let (changed_paths, deleted_paths, old_paths, base_touched_paths) =
        collect_changed_path_sets(files);

    let mut opts = DagOptions::new(true);
    opts.layer = DagLayer::Both;
    opts.boundaries = BoundaryMode::All;
    opts.diff = None;
    opts.bridges = false;

    let request = DualDagRequest::new(
        base_rev,
        head_rev,
        &changed_paths,
        &old_paths,
        &deleted_paths,
        preloaded_base,
        preloaded_head,
    );
    let mut dual = pipeline::build_base_and_head_dags(root, registry, &request, &opts)?;

    // Load head and base source lines for touched files before graph classification so
    // function-ref / vtable linking and move verification see actual Base vs Head source.
    populate_changed_file_lines(root, head_rev, preloaded_head, files);
    let base_lines_by_path =
        load_touched_base_lines(root, base_rev, preloaded_base, files, &base_touched_paths);
    let head_lines_by_path: HashMap<&str, &[String]> = files
        .iter()
        .filter_map(|file| {
            file.new_lines
                .as_deref()
                .map(|lines| (file.path.as_str(), lines))
        })
        .collect();

    // Link indirect function-value references (callbacks, HOF args, route/handler registrations,
    // and intermediate vtable/dispatch-table nodes) across all languages BEFORE `apply_diff_to_dag`
    // so new/modified table bindings (e.g. `WAKER_VTABLE`) are diff-marked too.
    super::fn_refs::augment_dag_with_function_ref_edges(&mut dual.head, &dual.head_files, |path| {
        head_lines_by_path.get(path).copied()
    });
    if let Some(base_dag) = dual.base.as_mut() {
        super::fn_refs::augment_dag_with_function_ref_edges(base_dag, &dual.base_files, |path| {
            base_lines_by_path.get(path).map(Vec::as_slice)
        });
    }

    // Mark hunk-touched nodes on head_dag and its companion types_dag, as `uh graph --diff`
    // does: a comment or blank line between two functions is no change to the file's
    // initializer, and the comment directly above a declaration is part of it.
    let head_changed_lines = core_diff::parse_unified_patch(patch_text);
    let head_touched: Vec<&ExtractedFile> = dual.head_files.values().collect();
    let head_detail = core_diff::SourceDetail::from_files(&head_touched, |path| {
        head_lines_by_path.get(path).map(|lines| lines.join("\n"))
    });
    let every_bridge = core_diff::BridgeFilter::default();
    core_diff::apply_diff_to_dag_with_code(
        &mut dual.head,
        &head_changed_lines,
        false,
        None,
        &every_bridge,
        Some(&head_detail),
    );
    if let Some(head_types) = dual.head.companion_types_dag.as_deref_mut() {
        core_diff::apply_diff_to_dag_with_code(
            head_types,
            &head_changed_lines,
            false,
            None,
            &every_bridge,
            Some(&head_detail),
        );
    }
    let base_touched: Vec<&ExtractedFile> = dual.base_files.values().collect();
    let base_detail = core_diff::SourceDetail::from_files(&base_touched, |path| {
        base_lines_by_path.get(path).map(|lines| lines.join("\n"))
    });

    let del_lines_by_base = collect_deleted_lines(files);
    let head_hir = HirLookupIndex::build(&dual.head_files);
    let base_hir = HirLookupIndex::build(&dual.base_files);

    let inlay_index = ChangedTypeInlayIndex::build(&base_hir, &head_hir, &old_paths);
    let touched_ids = |dag: Option<&Dag>| -> HashSet<String> {
        dag.map_or_else(HashSet::new, |base_dag| {
            base_dag
                .nodes
                .iter()
                .zip(core_diff::changed_node_flags_with_code(
                    base_dag,
                    &del_lines_by_base,
                    Some(&base_detail),
                ))
                .filter(|&(_, touched)| touched)
                .map(|(node, _)| node.id.clone())
                .collect()
        })
    };
    let base_fn_touched = touched_ids(dual.base.as_ref());
    let base_ty_touched = touched_ids(
        dual.base
            .as_ref()
            .and_then(|base_dag| base_dag.companion_types_dag.as_deref()),
    );
    let fn_ctx = DiffContext {
        is_types: false,
        registry,
        changed_paths: &changed_paths,
        base_touched_paths: &base_touched_paths,
        old_paths: &old_paths,
        base_touched_ids: &base_fn_touched,
        head_hir: &head_hir,
        base_hir: &base_hir,
        head_lines_by_path: &head_lines_by_path,
        base_lines_by_path: &base_lines_by_path,
        inlay_index: &inlay_index,
    };
    let ty_ctx = DiffContext {
        is_types: true,
        base_touched_ids: &base_ty_touched,
        ..fn_ctx
    };
    let base_types = dual
        .base
        .as_ref()
        .and_then(|base_dag| base_dag.companion_types_dag.as_deref());
    let head_types = dual.head.companion_types_dag.as_deref();

    let (functions_dag, types_dag, symbol_index) = thread::scope(|scope| {
        let ty_handle = scope.spawn(|| {
            head_types.map_or_else(LayerDag::default, |head_ty| {
                diff_dags(base_types, head_ty, &ty_ctx)
            })
        });
        let sym_handle = scope.spawn(|| {
            build_repo_symbol_index(
                &dual.head,
                head_types,
                Some(&head_hir),
                None,
                preloaded_head.is_none().then(|| root.to_path_buf()),
                head_rev.map(str::to_owned),
                preloaded_head,
            )
        });

        let fn_dag = diff_dags(dual.base.as_ref(), &dual.head, &fn_ctx);
        let ty_dag = ty_handle.join().unwrap_or_default();
        let sym_idx = sym_handle.join().unwrap_or_default();
        (fn_dag, ty_dag, sym_idx)
    });

    let (source_cache, base_source_cache) = thread::scope(|scope| {
        let base_handle = scope.spawn(|| {
            populate_base_source_cache(
                root,
                base_rev,
                preloaded_base,
                &base_lines_by_path,
                files,
                &functions_dag,
                &types_dag,
            )
        });
        let head_cache = populate_head_source_cache(
            root,
            head_rev,
            preloaded_head,
            &changed_paths,
            &functions_dag,
            &types_dag,
        );
        let base_cache = base_handle.join().unwrap_or_default();
        (head_cache, base_cache)
    });

    Ok(DiffLayersOutput {
        functions_dag,
        types_dag,
        source_cache,
        base_source_cache,
        symbol_index,
    })
}

/// Partition changed, deleted, renamed, and base-touched path sets from parsed review files.
fn collect_changed_path_sets(
    files: &[ReviewFile],
) -> (
    BTreeSet<String>,
    BTreeSet<String>,
    BTreeMap<String, String>,
    BTreeSet<String>,
) {
    let mut changed_paths = BTreeSet::new();
    let mut deleted_paths = BTreeSet::new();
    let mut old_paths = BTreeMap::new();
    let mut base_touched_paths = BTreeSet::new();

    for file in files {
        if file.change == "removed" {
            let base_path = file.old_path.as_deref().unwrap_or(&file.path);
            let _: bool = deleted_paths.insert(base_path.to_owned());
            let _: bool = base_touched_paths.insert(base_path.to_owned());
        } else {
            let _: bool = changed_paths.insert(file.path.clone());
            if let Some(old_path) = &file.old_path {
                drop(old_paths.insert(file.path.clone(), old_path.clone()));
                let _: bool = base_touched_paths.insert(old_path.clone());
            } else if file.change != "added" {
                let _: bool = base_touched_paths.insert(file.path.clone());
            } else {
                // Added file has no base-side counterpart.
            }
        }
    }

    (changed_paths, deleted_paths, old_paths, base_touched_paths)
}

/// Loads `new_lines` for non-removed, non-binary changed files using batched git reads.
fn populate_changed_file_lines(
    root: &Path,
    head_rev: Option<&str>,
    preloaded_head: Option<&BTreeMap<String, String>>,
    files: &mut [ReviewFile],
) {
    let mut missing_paths: Vec<String> = Vec::new();
    let mut seen_missing: HashSet<&str> = HashSet::new();

    for file in files.iter_mut() {
        if file.change == "removed" || file.binary || file.new_lines.is_some() {
            continue;
        }
        if let Some(source) = preloaded_head.and_then(|map| map.get(&file.path)) {
            file.new_lines = Some(split_lines(source));
        } else if seen_missing.insert(file.path.as_str()) {
            missing_paths.push(file.path.clone());
        } else {
            // Duplicate path already queued for batch loading.
        }
    }

    if missing_paths.is_empty() {
        return;
    }

    let loaded_vec = load_sources_batch(root, head_rev, &missing_paths);
    let loaded: HashMap<&str, &str> = loaded_vec
        .iter()
        .map(|(path, src)| (path.as_str(), src.as_str()))
        .collect();
    for file in files.iter_mut() {
        if file.change == "removed" || file.binary || file.new_lines.is_some() {
            continue;
        }
        if let Some(&source) = loaded.get(file.path.as_str()) {
            file.new_lines = Some(split_lines(source));
        }
    }
}

/// Populates `source_cache` for unchanged bridge/neighbor files not already in `files`.
fn populate_head_source_cache(
    root: &Path,
    head_rev: Option<&str>,
    preloaded_head: Option<&BTreeMap<String, String>>,
    changed_paths: &BTreeSet<String>,
    functions_dag: &LayerDag,
    types_dag: &LayerDag,
) -> BTreeMap<String, Vec<String>> {
    let mut source_cache = BTreeMap::new();
    let mut needed_paths: Vec<String> = Vec::new();
    let mut seen_needed: HashSet<&str> = HashSet::new();

    for node in functions_dag.nodes.iter().chain(&types_dag.nodes) {
        if node.status != "removed"
            && !node.changed
            && !node.file.is_empty()
            && !changed_paths.contains(&node.file)
            && !source_cache.contains_key(&node.file)
            && seen_needed.insert(node.file.as_str())
        {
            if let Some(source) = preloaded_head.and_then(|map| map.get(&node.file)) {
                drop(source_cache.insert(node.file.clone(), split_lines(source)));
            } else {
                needed_paths.push(node.file.clone());
            }
        }
    }

    if !needed_paths.is_empty() {
        let loaded = load_sources_batch(root, head_rev, &needed_paths);
        for (path, source) in loaded {
            drop(source_cache.insert(path, split_lines(&source)));
        }
    }
    source_cache
}

/// Loads base-side source lines for touched files from preloaded maps, `base_rev`, or hunk
/// reconstruction so moved-symbol classification can compare exact Base vs Head spans.
fn load_touched_base_lines(
    root: &Path,
    base_rev: Option<&str>,
    preloaded_base: Option<&BTreeMap<String, String>>,
    files: &[ReviewFile],
    base_touched_paths: &BTreeSet<String>,
) -> HashMap<String, Vec<String>> {
    let mut out: HashMap<String, Vec<String>> = HashMap::with_capacity(base_touched_paths.len());
    let mut batch_paths: Vec<String> = Vec::new();

    for base_path in base_touched_paths {
        if let Some(source) = preloaded_base.and_then(|map| map.get(base_path)) {
            drop(out.insert(base_path.clone(), split_lines(source)));
        } else if base_rev.is_some() {
            batch_paths.push(base_path.clone());
        } else {
            // Will reconstruct from head lines + hunks below when available.
        }
    }

    if !batch_paths.is_empty()
        && let Some(rev) = base_rev
    {
        let loaded = load_sources_batch(root, Some(rev), &batch_paths);
        for (base_path, source) in loaded {
            drop(out.insert(base_path, split_lines(&source)));
        }
    }

    for file in files {
        if file.binary || file.change == "added" || file.change == "removed" {
            continue;
        }
        let base_path = file.old_path.as_deref().unwrap_or(&file.path);
        if out.contains_key(base_path) {
            continue;
        }
        if let Some(head_lines) = file.new_lines.as_deref()
            && !file.hunks.is_empty()
        {
            drop(out.insert(
                base_path.to_owned(),
                reconstruct_base_lines_from_hunks(head_lines, &file.hunks),
            ));
        }
    }

    out
}

/// Reconstructs Base-side file lines from Head-side lines and unified diff hunks.
fn reconstruct_base_lines_from_hunks(head_lines: &[String], hunks: &[DiffHunk]) -> Vec<String> {
    let mut base = Vec::with_capacity(head_lines.len());
    let mut head_cursor: usize = 0;

    for hunk in hunks {
        let target_head_idx = if hunk.new_count == 0 {
            usize::try_from(hunk.new_start).unwrap_or(0)
        } else {
            usize::try_from(hunk.new_start.saturating_sub(1)).unwrap_or(0)
        };
        if target_head_idx > head_cursor {
            let copy_end = target_head_idx.min(head_lines.len());
            if let Some(unchanged) = head_lines.get(head_cursor..copy_end) {
                base.extend(unchanged.iter().cloned());
            }
            head_cursor = copy_end;
        }
        for line in &hunk.lines {
            match line.kind.as_str() {
                "context" => {
                    base.push(line.text.clone());
                    head_cursor = head_cursor.saturating_add(1);
                }
                "del" => {
                    base.push(line.text.clone());
                }
                "add" => {
                    head_cursor = head_cursor.saturating_add(1);
                }
                _ => {}
            }
        }
    }

    if let Some(tail) = head_lines.get(head_cursor..) {
        base.extend(tail.iter().cloned());
    }
    base
}

/// Populates `base_source_cache` for removed files and files containing removed nodes.
fn populate_base_source_cache(
    root: &Path,
    base_rev: Option<&str>,
    preloaded_base: Option<&BTreeMap<String, String>>,
    loaded_base_lines: &HashMap<String, Vec<String>>,
    files: &[ReviewFile],
    functions_dag: &LayerDag,
    types_dag: &LayerDag,
) -> BTreeMap<String, Vec<String>> {
    let mut base_source_cache = BTreeMap::new();
    let mut needed_paths: BTreeSet<String> = BTreeSet::new();

    for file in files {
        if file.change == "removed" && !file.binary {
            let base_path = file.old_path.as_deref().unwrap_or(&file.path);
            let _: bool = needed_paths.insert(base_path.to_owned());
        }
    }
    for node in functions_dag.nodes.iter().chain(&types_dag.nodes) {
        if node.status == "removed" && !node.file.is_empty() {
            let _: bool = needed_paths.insert(node.file.clone());
        }
        if let Some(old_file) = node.old_file.as_deref()
            && !old_file.is_empty()
        {
            let _: bool = needed_paths.insert(old_file.to_owned());
        }
    }

    let mut batch_paths: Vec<String> = Vec::new();
    for base_path in needed_paths {
        if let Some(lines) = loaded_base_lines.get(&base_path) {
            drop(base_source_cache.insert(base_path, lines.clone()));
        } else if let Some(source) = preloaded_base.and_then(|map| map.get(&base_path)) {
            drop(base_source_cache.insert(base_path, split_lines(source)));
        } else if base_rev.is_some() {
            batch_paths.push(base_path);
        } else {
            // No base revision available for on-demand git lookup.
        }
    }

    if !batch_paths.is_empty()
        && let Some(rev) = base_rev
    {
        let loaded = load_sources_batch(root, Some(rev), &batch_paths);
        for (base_path, source) in loaded {
            drop(base_source_cache.insert(base_path, split_lines(&source)));
        }
    }
    base_source_cache
}

/// Maximum source file size read into memory for Explore mode UI (512 KiB).
const MAX_EXPLORE_FILE_BYTES: u64 = 512 * 1024;

/// Map of `(rel_path, type_name) -> type_kind` used in Explore mode.
type TypeKindMap = BTreeMap<(String, String), String>;

/// Builds `functions_dag`, `types_dag`, `files`, and `symbol_index` for Codebase Explore mode.
pub(crate) fn build_explore_layers(
    root: &Path,
    registry: &Registry,
) -> io::Result<ExploreLayersOutput> {
    let discovered = discover::files(root, registry, true)?;

    let mut opts = DagOptions::new(true);
    opts.layer = DagLayer::Both;
    opts.boundaries = BoundaryMode::All;
    opts.diff = None;
    opts.bridges = false;

    let report = pipeline::build_dag(root, registry, &opts)?;
    let types_report = report.companion_types_dag.as_deref();
    let (files, head_type_kinds) = load_explore_files(&discovered.files, registry);

    let (fn_dag, ty_dag, symbol_index) = thread::scope(|scope| {
        let ty_handle = scope.spawn(|| {
            types_report.map_or_else(LayerDag::default, |td| {
                convert_explore_dag(td, true, registry, &head_type_kinds)
            })
        });
        let sym_handle = scope.spawn(|| {
            build_repo_symbol_index(
                &report,
                types_report,
                None,
                Some(&head_type_kinds),
                Some(root.to_path_buf()),
                None,
                None,
            )
        });
        let fn_out = convert_explore_dag(&report, false, registry, &head_type_kinds);
        let ty_out = ty_handle.join().unwrap_or_default();
        let sym_out = sym_handle.join().unwrap_or_else(|_| {
            build_repo_symbol_index(
                &report,
                types_report,
                None,
                Some(&head_type_kinds),
                Some(root.to_path_buf()),
                None,
                None,
            )
        });
        (fn_out, ty_out, sym_out)
    });

    Ok(ExploreLayersOutput {
        files,
        functions_dag: fn_dag,
        types_dag: ty_dag,
        symbol_index,
    })
}

/// Reads discovered Explore files and extracts type-kind labels, parallelizing across cores.
fn load_explore_files(
    discovered_files: &[discover::DiscoveredFile],
    registry: &Registry,
) -> (Vec<ReviewFile>, TypeKindMap) {
    let worker_count = thread::available_parallelism()
        .map_or(1, NonZero::get)
        .min(discovered_files.len().max(1));

    if worker_count <= 1 || discovered_files.len() < 8 {
        return load_explore_file_slice(discovered_files, registry);
    }

    let chunk_size = discovered_files.len().div_ceil(worker_count);
    let chunks: Vec<(Vec<ReviewFile>, TypeKindMap)> = thread::scope(|scope| {
        #[expect(
            clippy::needless_collect,
            reason = "must spawn all scoped worker threads before joining them"
        )]
        let handles: Vec<_> = discovered_files
            .chunks(chunk_size)
            .map(|slice| scope.spawn(move || load_explore_file_slice(slice, registry)))
            .collect();
        handles
            .into_iter()
            .filter_map(|handle| handle.join().ok())
            .collect()
    });

    let mut files = Vec::with_capacity(discovered_files.len());
    let mut head_type_kinds = TypeKindMap::new();
    for (local_files, local_kinds) in chunks {
        files.extend(local_files);
        head_type_kinds.extend(local_kinds);
    }
    (files, head_type_kinds)
}

/// Reads one slice of discovered Explore files and extracts their type-kind labels.
fn load_explore_file_slice(
    slice: &[discover::DiscoveredFile],
    registry: &Registry,
) -> (Vec<ReviewFile>, TypeKindMap) {
    let mut local_files = Vec::with_capacity(slice.len());
    let mut local_kinds = TypeKindMap::new();
    for entry in slice {
        let new_lines = match fs::metadata(&entry.abs_path) {
            Ok(meta) if meta.len() <= MAX_EXPLORE_FILE_BYTES => {
                fs::read_to_string(&entry.abs_path).ok().map(|src| {
                    record_type_kinds(&entry.rel_path, &src, registry, &mut local_kinds);
                    split_lines(&src)
                })
            }
            _ => None,
        };
        local_files.push(ReviewFile {
            path: entry.rel_path.clone(),
            old_path: None,
            change: "unchanged".to_owned(),
            language: entry.language_id.to_owned(),
            is_test: entry.is_test,
            is_generated: is_generated_path(&entry.rel_path),
            added: 0,
            removed: 0,
            binary: false,
            old_mode: None,
            new_mode: None,
            hunks: Vec::new(),
            new_lines,
        });
    }
    (local_files, local_kinds)
}

/// Computes a true graph diff (`base_dag ⊕ head_dag`) for either the call graph or type graph.
fn diff_dags(base_dag: Option<&Dag>, head_dag: &Dag, ctx: &DiffContext<'_>) -> LayerDag {
    let Some(base) = base_dag else {
        return convert_head_only_diff_dag(head_dag, ctx);
    };

    let alignment = align_nodes(base, head_dag, ctx);
    let base_node_by_id: HashMap<&str, &DagNode> = base
        .nodes
        .iter()
        .map(|node| (node.id.as_str(), node))
        .collect();
    let head_node_by_id: HashMap<&str, &DagNode> = head_dag
        .nodes
        .iter()
        .map(|node| (node.id.as_str(), node))
        .collect();
    let head_ext_map: HashMap<&str, &ExternalBoundary> = head_dag
        .external_boundaries
        .iter()
        .map(|ext| (ext.id.as_str(), ext))
        .collect();
    let base_ext_map: HashMap<&str, &ExternalBoundary> = base
        .external_boundaries
        .iter()
        .map(|ext| (ext.id.as_str(), ext))
        .collect();

    let all_diff_edges =
        diff_direct_edges(base, head_dag, &alignment, &base_ext_map, &head_ext_map);

    let reordered_head_ids =
        compute_reordered_head_ids(head_dag, &alignment, &base_node_by_id, ctx);

    // Classify every head node and removed base node.
    let (status_by_id, changed_ids, changed_order) = classify_diff_nodes(
        head_dag,
        &alignment,
        &base_node_by_id,
        &reordered_head_ids,
        ctx,
    );

    // Synthesize collapsed optional-reading bridges across 1..=4 unchanged hops in head AND base.
    let (bridge_edges, bridge_hops_set) = synthesize_dual_bridges(
        base,
        head_dag,
        &alignment,
        &changed_ids,
        &changed_order,
        &all_diff_edges,
        &base_ext_map,
        &head_ext_map,
    );

    let keep_ids = compute_dual_keep_ids(
        head_dag,
        &changed_ids,
        &bridge_hops_set,
        &all_diff_edges,
        ctx.changed_paths,
    );

    let head_indices = DagNodeIndices::build(head_dag, &head_ext_map);
    let base_indices = DagNodeIndices::build(base, &base_ext_map);
    let mut diff_edges_by_from: HashMap<&str, Vec<&ReviewDagEdge>> =
        HashMap::with_capacity(keep_ids.len());
    for edge in &all_diff_edges {
        if keep_ids.contains(&edge.from) {
            diff_edges_by_from
                .entry(edge.from.as_str())
                .or_default()
                .push(edge);
        }
    }

    let display_names = build_display_name_map(base, head_dag, &alignment);
    let nodes = build_diff_nodes(
        head_dag,
        &alignment,
        &base_node_by_id,
        &head_node_by_id,
        &head_indices,
        &base_indices,
        &status_by_id,
        &reordered_head_ids,
        &changed_ids,
        &keep_ids,
        &diff_edges_by_from,
        &display_names,
        ctx,
    );

    let mut edges: Vec<ReviewDagEdge> = all_diff_edges
        .into_iter()
        .filter(|edge| keep_ids.contains(&edge.from) && keep_ids.contains(&edge.to))
        .collect();
    edges.extend(bridge_edges);

    let intra_scc_edges = diff_intra_scc_edges(base, head_dag);
    let external_boundaries = merge_referenced_external_boundaries(base, head_dag, &nodes);

    LayerDag {
        nodes,
        edges,
        external_boundaries,
        intra_scc_edges,
    }
}

/// Computes the set of matched same-file head node IDs whose relative order within their
/// declaring file changed between Base and Head (as opposed to merely shifting line numbers due
/// to insertions or deletions earlier in the file).
fn compute_reordered_head_ids(
    head_dag: &Dag,
    alignment: &NodeAlignment,
    base_node_by_id: &HashMap<&str, &DagNode>,
    ctx: &DiffContext<'_>,
) -> HashSet<String> {
    let mut by_file: HashMap<&str, Vec<(&DagNode, &DagNode)>> = HashMap::new();
    for head_node in &head_dag.nodes {
        let Some(base_id) = alignment.head_to_base.get(&head_node.id) else {
            continue;
        };
        let Some(&base_node) = base_node_by_id.get(base_id.as_str()) else {
            continue;
        };
        if head_node.file == base_node.file {
            by_file
                .entry(head_node.file.as_str())
                .or_default()
                .push((head_node, base_node));
        }
    }

    let mut reordered = HashSet::new();
    for mut pairs in by_file.into_values() {
        if pairs.len() < 2 {
            continue;
        }
        pairs.sort_by_key(|(head, _)| (head.start_line, head.end_line));
        let in_lnds = longest_non_decreasing_indices(&pairs);
        for (idx, &(head_node, base_node)) in pairs.iter().enumerate() {
            if !in_lnds.get(idx).copied().unwrap_or(false) {
                let _: bool = reordered.insert(head_node.id.clone());
                continue;
            }
            // For mutual swaps where both siblings were hunk-touched with identical bodies,
            // mark the in-LNDS partner as reordered too.
            let hunk_touched = head_node.changed || is_base_node_hunk_touched(base_node, ctx);
            if !hunk_touched {
                continue;
            }
            let inverted =
                pairs
                    .iter()
                    .enumerate()
                    .any(|(other_idx, &(other_head, other_base))| {
                        other_idx != idx
                            && other_head.start_line != head_node.start_line
                            && ((other_idx < idx && other_base.start_line > base_node.start_line)
                                || (other_idx > idx
                                    && other_base.start_line < base_node.start_line))
                    });
            if inverted
                && ctx
                    .base_lines_by_path
                    .get(&base_node.file)
                    .zip(ctx.head_lines_by_path.get(head_node.file.as_str()))
                    .is_some_and(|(bl, hl)| {
                        slices_body_identical(
                            bl,
                            base_node.start_line,
                            base_node.end_line,
                            hl,
                            head_node.start_line,
                            head_node.end_line,
                        )
                    })
            {
                let _: bool = reordered.insert(head_node.id.clone());
            }
        }
    }
    reordered
}

/// Returns a boolean mask marking one Longest Non-Decreasing Subsequence of `base.start_line`
/// across `pairs` (already sorted by head position).
fn longest_non_decreasing_indices(pairs: &[(&DagNode, &DagNode)]) -> Vec<bool> {
    let n = pairs.len();
    let mut tails: Vec<usize> = Vec::with_capacity(n);
    let mut prev: Vec<Option<usize>> = vec![None; n];

    for (idx, &(_, base_node)) in pairs.iter().enumerate() {
        let key = base_node.start_line;
        // First position in `tails` whose base start_line is strictly greater than `key`
        // (upper_bound for non-decreasing order).
        let pos = tails.partition_point(|&tail_idx| {
            pairs
                .get(tail_idx)
                .is_some_and(|&(_, tb)| tb.start_line <= key)
        });
        if pos > 0
            && let Some(slot) = prev.get_mut(idx)
        {
            *slot = tails.get(pos.saturating_sub(1)).copied();
        }
        if let Some(tail_slot) = tails.get_mut(pos) {
            *tail_slot = idx;
        } else {
            tails.push(idx);
        }
    }

    let mut mask = vec![false; n];
    let mut cur = tails.last().copied();
    while let Some(idx) = cur {
        if let Some(slot) = mask.get_mut(idx) {
            *slot = true;
        }
        cur = prev.get(idx).copied().flatten();
    }
    mask
}

/// Classifies all head nodes and removed base nodes as `added`, `modified`, `removed`, `moved`,
/// or `unchanged`.
///
/// Purely reordered / moved symbols (body-identical between Base and Head, or order-independent
/// type member reorderings) are classified as `"moved"` and intentionally excluded from
/// `changed_ids` so they do not pollute changed counts or trigger transitive modification on
/// callers. Symbols whose source text did not change at all remain `"unchanged"` even when an
/// outgoing call/type edge rebound to a newly added or removed target.
fn classify_diff_nodes(
    head_dag: &Dag,
    alignment: &NodeAlignment,
    base_node_by_id: &HashMap<&str, &DagNode>,
    reordered_head_ids: &HashSet<String>,
    ctx: &DiffContext<'_>,
) -> (HashMap<String, String>, HashSet<String>, Vec<String>) {
    let total = head_dag
        .nodes
        .len()
        .saturating_add(alignment.removed_base_order.len());
    let mut status_by_id: HashMap<String, String> = HashMap::with_capacity(total);
    let mut changed_ids: HashSet<String> = HashSet::new();
    let mut changed_order: Vec<String> = Vec::new();
    let mut file_meta = FileMetaCache::new(ctx.registry);

    for head_node in &head_dag.nodes {
        let status = if let Some(base_id) = alignment.head_to_base.get(&head_node.id) {
            let base_node = base_node_by_id.get(base_id.as_str()).copied();
            let base_touched = base_node.is_some_and(|bn| is_base_node_hunk_touched(bn, ctx));
            if head_node.changed || base_touched {
                let classified = base_node.map_or("modified", |bn| {
                    classify_matched_hunk_touched_node(
                        head_node,
                        bn,
                        reordered_head_ids.contains(&head_node.id),
                        &mut file_meta,
                        ctx,
                    )
                });
                if classified == "modified" && changed_ids.insert(head_node.id.clone()) {
                    changed_order.push(head_node.id.clone());
                }
                classified
            } else if reordered_head_ids.contains(&head_node.id) {
                // Untouched by any hunk, but its order among its siblings changed (a sibling
                // was cut and pasted around it).
                "moved"
            } else {
                "unchanged"
            }
        } else {
            if changed_ids.insert(head_node.id.clone()) {
                changed_order.push(head_node.id.clone());
            }
            "added"
        };
        drop(status_by_id.insert(head_node.id.clone(), status.to_owned()));
    }
    for base_id in &alignment.removed_base_order {
        let out_id = removed_node_id(base_id);
        if changed_ids.insert(out_id.clone()) {
            changed_order.push(out_id.clone());
        }
        drop(status_by_id.insert(out_id, "removed".to_owned()));
    }

    (status_by_id, changed_ids, changed_order)
}

/// Refines a hunk-touched matched Base ↔ Head node to `"moved"`, `"unchanged"`, or `"modified"`.
fn classify_matched_hunk_touched_node(
    head_node: &DagNode,
    base_node: &DagNode,
    is_reordered: bool,
    file_meta: &mut FileMetaCache<'_>,
    ctx: &DiffContext<'_>,
) -> &'static str {
    if !head_node.member_spans.is_empty() || !base_node.member_spans.is_empty() {
        return classify_matched_group(head_node, base_node, is_reordered, ctx);
    }
    let cross_file = head_node.file != base_node.file;
    let Some(base_lines) = ctx.base_lines_by_path.get(&base_node.file) else {
        return "modified";
    };
    let Some(&head_lines) = ctx.head_lines_by_path.get(head_node.file.as_str()) else {
        return "modified";
    };

    if slices_body_identical(
        base_lines,
        base_node.start_line,
        base_node.end_line,
        head_lines,
        head_node.start_line,
        head_node.end_line,
    ) {
        return if cross_file || is_reordered {
            "moved"
        } else {
            "unchanged"
        };
    }

    if ctx.is_types {
        let (lang, _) = file_meta.get_or_classify(&head_node.file);
        if !is_abi_field_order_sensitive_type(&lang, base_lines, base_node, head_lines, head_node)
            && slices_line_multiset_equal(
                base_lines,
                base_node.start_line,
                base_node.end_line,
                head_lines,
                head_node.start_line,
                head_node.end_line,
            )
        {
            return "moved";
        }
    }

    "modified"
}

/// `(id, file, start_line, end_line)` of every callable a node stands for: each member of a
/// recursive group, or the node itself.
fn located_members(node: &DagNode) -> Vec<(&str, &str, u32, u32)> {
    if node.member_spans.is_empty() {
        return vec![(
            node.id.as_str(),
            node.file.as_str(),
            node.start_line,
            node.end_line,
        )];
    }
    node.member_spans
        .iter()
        .map(|member| {
            (
                member.id.as_str(),
                member.file.as_str(),
                member.start_line,
                member.end_line,
            )
        })
        .collect()
}

/// [`classify_matched_hunk_touched_node`] for a recursive group: `"modified"` unless both sides
/// have the same members and every member's body text is identical (a file not loaded on either
/// side was not touched by the diff).
fn classify_matched_group(
    head_node: &DagNode,
    base_node: &DagNode,
    is_reordered: bool,
    ctx: &DiffContext<'_>,
) -> &'static str {
    let mut head_members = located_members(head_node);
    let mut base_members = located_members(base_node);
    head_members.sort_unstable();
    base_members.sort_unstable();
    if head_members.len() != base_members.len()
        || head_members
            .iter()
            .zip(&base_members)
            .any(|(head, base)| head.0 != base.0)
    {
        return "modified";
    }
    let mut moved = is_reordered;
    for (&(_, head_file, head_start, head_end), &(_, base_file, base_start, base_end)) in
        head_members.iter().zip(&base_members)
    {
        moved |= head_file != base_file || head_start != base_start;
        let head_lines = ctx.head_lines_by_path.get(head_file).copied();
        let base_lines = ctx.base_lines_by_path.get(base_file).map(Vec::as_slice);
        let identical = match (head_lines, base_lines) {
            (None, None) => true,
            (Some(head), Some(base)) => {
                slices_body_identical(base, base_start, base_end, head, head_start, head_end)
            }
            _ => false,
        };
        if !identical {
            return "modified";
        }
    }
    if moved { "moved" } else { "unchanged" }
}

/// Returns `true` when reordering fields inside a type definition changes ABI memory layout.
fn is_abi_field_order_sensitive_type(
    lang: &str,
    base_lines: &[String],
    base_node: &DagNode,
    head_lines: &[String],
    head_node: &DagNode,
) -> bool {
    if matches!(lang, "c" | "cpp" | "c++") {
        return true;
    }
    if lang == "rust" {
        let has_layout_repr = |lines: &[String], start: u32, end: u32| {
            let check_start = start.saturating_sub(3).max(1);
            line_slice(lines, check_start, end).is_some_and(|slice| {
                slice.iter().any(|ln| {
                    ln.contains("repr(C")
                        || ln.contains("repr(packed")
                        || ln.contains("repr(transparent")
                })
            })
        };
        return has_layout_repr(base_lines, base_node.start_line, base_node.end_line)
            || has_layout_repr(head_lines, head_node.start_line, head_node.end_line);
    }
    false
}

/// Returns the 1-based inclusive line slice `[start_line..=end_line]` from `lines`, if valid.
fn line_slice(lines: &[String], start_line: u32, end_line: u32) -> Option<&[String]> {
    if lines.is_empty() || start_line == 0 || end_line < start_line {
        return None;
    }
    let start_idx = usize::try_from(start_line.saturating_sub(1)).ok()?;
    let end_idx = usize::try_from(end_line).ok()?.min(lines.len());
    if start_idx >= end_idx {
        return None;
    }
    lines.get(start_idx..end_idx)
}

/// Returns `true` if `base_lines[old_start..=old_end]` and `head_lines[new_start..=new_end]`
/// have the exact same line count and identical trimmed text on every line.
fn slices_body_identical(
    base_lines: &[String],
    old_start: u32,
    old_end: u32,
    head_lines: &[String],
    new_start: u32,
    new_end: u32,
) -> bool {
    let Some(base_slice) = line_slice(base_lines, old_start, old_end) else {
        return false;
    };
    let Some(head_slice) = line_slice(head_lines, new_start, new_end) else {
        return false;
    };
    if base_slice.is_empty() || base_slice.len() != head_slice.len() {
        return false;
    }
    base_slice
        .iter()
        .zip(head_slice.iter())
        .all(|(lhs, rhs)| lhs.trim() == rhs.trim())
}

/// Returns `true` if `base_slice` and `head_slice` contain the exact same multiset of trimmed
/// non-empty lines (detecting pure member/field reordering with zero edits).
fn slices_line_multiset_equal(
    base_lines: &[String],
    old_start: u32,
    old_end: u32,
    head_lines: &[String],
    new_start: u32,
    new_end: u32,
) -> bool {
    let Some(base_slice) = line_slice(base_lines, old_start, old_end) else {
        return false;
    };
    let Some(head_slice) = line_slice(head_lines, new_start, new_end) else {
        return false;
    };
    let mut base_sorted: Vec<&str> = base_slice
        .iter()
        .map(|ln| ln.trim())
        .filter(|ln| !ln.is_empty())
        .collect();
    let mut head_sorted: Vec<&str> = head_slice
        .iter()
        .map(|ln| ln.trim())
        .filter(|ln| !ln.is_empty())
        .collect();
    if base_sorted.is_empty() || base_sorted.len() != head_sorted.len() {
        return false;
    }
    base_sorted.sort_unstable();
    head_sorted.sort_unstable();
    base_sorted == head_sorted
}

/// Converts kept head nodes and removed base nodes into [`ReviewDagNode`]s with internal details.
#[expect(
    clippy::too_many_arguments,
    reason = "assembles kept head and removed base ReviewDagNodes from diff tables"
)]
fn build_diff_nodes(
    head_dag: &Dag,
    alignment: &NodeAlignment,
    base_node_by_id: &HashMap<&str, &DagNode>,
    head_node_by_id: &HashMap<&str, &DagNode>,
    head_indices: &DagNodeIndices<'_>,
    base_indices: &DagNodeIndices<'_>,
    status_by_id: &HashMap<String, String>,
    reordered_head_ids: &HashSet<String>,
    changed_ids: &HashSet<String>,
    keep_ids: &HashSet<String>,
    diff_edges_by_from: &HashMap<&str, Vec<&ReviewDagEdge>>,
    display_names: &HashMap<String, String>,
    ctx: &DiffContext<'_>,
) -> Vec<ReviewDagNode> {
    let mut nodes: Vec<ReviewDagNode> = Vec::with_capacity(keep_ids.len());
    let mut file_meta = FileMetaCache::new(ctx.registry);
    for head_node in &head_dag.nodes {
        if !keep_ids.contains(&head_node.id) {
            continue;
        }
        let is_changed = changed_ids.contains(&head_node.id);
        let status = status_by_id
            .get(&head_node.id)
            .cloned()
            .unwrap_or_else(|| "unchanged".to_owned());
        let base_node = alignment
            .head_to_base
            .get(&head_node.id)
            .and_then(|bid| base_node_by_id.get(bid.as_str()).copied());
        let old_file = base_node
            .filter(|bn| bn.file != head_node.file)
            .map(|bn| bn.file.clone());
        let is_moved = status == "moved"
            || (status == "modified"
                && (old_file.is_some() || reordered_head_ids.contains(&head_node.id)));
        let mut converted = build_single_diff_node(
            &head_node.id,
            head_node,
            Some(head_node),
            base_node,
            is_changed,
            status,
            old_file,
            base_node.map(|bn| (bn.start_line, bn.end_line)),
            head_indices,
            Some(base_indices),
            head_node_by_id,
            diff_edges_by_from,
            display_names,
            &mut file_meta,
            ctx,
        );
        converted.changed = is_changed;
        converted.moved = is_moved;
        nodes.push(converted);
    }

    for base_id in &alignment.removed_base_order {
        let Some(&base_node) = base_node_by_id.get(base_id.as_str()) else {
            continue;
        };
        let out_id = removed_node_id(base_id);
        if !keep_ids.contains(&out_id) {
            continue;
        }
        let mut converted = build_single_diff_node(
            &out_id,
            base_node,
            None,
            Some(base_node),
            true,
            "removed".to_owned(),
            None,
            Some((base_node.start_line, base_node.end_line)),
            head_indices,
            Some(base_indices),
            base_node_by_id,
            diff_edges_by_from,
            display_names,
            &mut file_meta,
            ctx,
        );
        converted.id = out_id;
        converted.changed = true;
        nodes.push(converted);
    }

    nodes
}

/// Builds one [`ReviewDagNode`] with signature, `internal_calls`, and `internal_fields`.
#[expect(
    clippy::too_many_arguments,
    reason = "populates one ReviewDagNode with head/base metadata, calls, and fields"
)]
fn build_single_diff_node(
    out_id: &str,
    primary_node: &DagNode,
    head_node: Option<&DagNode>,
    base_node: Option<&DagNode>,
    is_changed: bool,
    status: String,
    old_file: Option<String>,
    old_span: Option<(u32, u32)>,
    head_indices: &DagNodeIndices<'_>,
    base_indices: Option<&DagNodeIndices<'_>>,
    member_lookup: &HashMap<&str, &DagNode>,
    diff_edges_by_from: &HashMap<&str, Vec<&ReviewDagEdge>>,
    display_names: &HashMap<String, String>,
    file_meta: &mut FileMetaCache<'_>,
    ctx: &DiffContext<'_>,
) -> ReviewDagNode {
    let (primary_indices, primary_hir) = if head_node.is_some() {
        (head_indices, ctx.head_hir)
    } else {
        (base_indices.unwrap_or(head_indices), ctx.base_hir)
    };
    let externals = if is_changed || ctx.is_types {
        collect_node_externals(&primary_node.id, primary_indices)
    } else {
        Vec::new()
    };
    let unresolved_calls = if is_changed {
        collect_node_unresolved(primary_node, primary_indices)
    } else {
        Vec::new()
    };
    let signature = lookup_node_signature(primary_node, ctx.is_types, primary_hir);
    let outgoing_diff_edges = diff_edges_by_from
        .get(out_id)
        .map_or(&[][..], Vec::as_slice);
    let internal_calls = if ctx.is_types || !is_changed {
        Vec::new()
    } else {
        build_internal_calls(
            head_node,
            base_node,
            outgoing_diff_edges,
            display_names,
            head_indices,
            base_indices,
            &unresolved_calls,
        )
    };
    let internal_fields = if ctx.is_types {
        build_internal_fields(
            head_node,
            base_node,
            outgoing_diff_edges,
            display_names,
            ctx.head_hir,
            ctx.base_hir,
        )
    } else {
        Vec::new()
    };
    let inlay_diffs = if ctx.is_types {
        Vec::new()
    } else if let (Some(hn), Some(bn)) = (head_node, base_node) {
        build_node_inlay_diffs(
            hn,
            bn,
            &status,
            outgoing_diff_edges,
            display_names,
            base_indices,
            ctx,
        )
    } else {
        Vec::new()
    };
    let mut node = to_review_node(
        primary_node,
        ctx.is_types,
        Some(primary_hir),
        member_lookup,
        file_meta,
        status,
        old_file,
        old_span,
        externals,
        unresolved_calls,
        signature,
        internal_fields,
        internal_calls,
    );
    node.inlay_diffs = inlay_diffs;
    node
}

/// Builds inline LSP-style diff inlays for unedited lines inside a matched callable whose
/// resolved call target or owner type changed between Base and Head.
fn build_node_inlay_diffs(
    head_node: &DagNode,
    base_node: &DagNode,
    status: &str,
    outgoing_diff_edges: &[&ReviewDagEdge],
    display_names: &HashMap<String, String>,
    base_indices: Option<&DagNodeIndices<'_>>,
    ctx: &DiffContext<'_>,
) -> Vec<ReviewInlayDiff> {
    let head_lines = ctx.head_lines_by_path.get(head_node.file.as_str()).copied();
    let base_lines = ctx.base_lines_by_path.get(&base_node.file);
    let mut seen: HashSet<(u32, String, String)> = HashSet::new();
    let mut out = Vec::new();

    for edge in outgoing_diff_edges {
        if edge.status != "added" || edge.dispatch == "bridge" {
            continue;
        }
        let new_label = short_display_target(&edge.to, display_names);
        let token = callee_tail(&new_label).to_owned();
        if token.is_empty() {
            continue;
        }
        for &head_line in &edge.call_lines {
            if head_line < head_node.start_line || head_line > head_node.end_line {
                continue;
            }
            let Some(base_line) = map_unchanged_head_to_base_line(
                head_line, head_node, base_node, status, head_lines, base_lines,
            ) else {
                continue;
            };
            if !seen.insert((head_line, token.clone(), new_label.clone())) {
                continue;
            }
            let (kind, old_label, display_new_label) = resolve_rebind_old_label(
                base_node,
                base_line,
                &token,
                &edge.to,
                &new_label,
                outgoing_diff_edges,
                display_names,
                base_indices,
                ctx.base_hir,
            );
            out.push(ReviewInlayDiff {
                line: head_line,
                token: token.clone(),
                kind: kind.to_owned(),
                old_label,
                new_label: display_new_label,
                target_id: Some(edge.to.clone()),
                target_lens: Some("flow".to_owned()),
                anchor: (kind == "type").then(|| "before_dot".to_owned()),
            });
        }
    }

    collect_return_type_inlays(
        head_node,
        base_node,
        status,
        outgoing_diff_edges,
        head_lines,
        base_lines,
        ctx.inlay_index,
        &mut seen,
        &mut out,
    );
    collect_field_and_alias_inlays(
        head_node,
        base_node,
        status,
        head_lines,
        base_lines,
        ctx.inlay_index,
        &mut seen,
        &mut out,
    );

    out.sort_by(|lhs, rhs| {
        lhs.line
            .cmp(&rhs.line)
            .then_with(|| lhs.token.cmp(&rhs.token))
    });
    out
}

/// Emits `: -OldRet +NewRet` inlays beside the bound variable on unedited assignment lines
/// (`let x = foo()`, `x := foo()`, `const x = foo()`, `x = foo()`) when `foo`'s return type changed.
#[expect(
    clippy::too_many_arguments,
    reason = "matches unedited call lines against precomputed return-type diffs"
)]
fn collect_return_type_inlays(
    head_node: &DagNode,
    base_node: &DagNode,
    status: &str,
    outgoing_diff_edges: &[&ReviewDagEdge],
    head_lines: Option<&[String]>,
    base_lines: Option<&Vec<String>>,
    inlay_index: &ChangedTypeInlayIndex,
    seen: &mut HashSet<(u32, String, String)>,
    out: &mut Vec<ReviewInlayDiff>,
) {
    if inlay_index.returns.is_empty() {
        return;
    }
    let Some(h_lines) = head_lines else {
        return;
    };
    for edge in outgoing_diff_edges {
        if edge.dispatch == "bridge" || edge.status == "removed" {
            continue;
        }
        let Some((target_file, target_sym)) = edge.to.split_once("::") else {
            continue;
        };
        let target_name = target_sym.split('#').next().unwrap_or(target_sym);
        let Some((old_ret, new_ret)) = inlay_index
            .returns
            .get(&(target_file.to_owned(), target_name.to_owned()))
            .or_else(|| {
                inlay_index
                    .returns
                    .get(&(target_file.to_owned(), callee_tail(target_name).to_owned()))
            })
        else {
            continue;
        };
        for &head_line in &edge.call_lines {
            if head_line < head_node.start_line || head_line > head_node.end_line {
                continue;
            }
            if map_unchanged_head_to_base_line(
                head_line, head_node, base_node, status, head_lines, base_lines,
            )
            .is_none()
            {
                continue;
            }
            let Some(line_text) = usize::try_from(head_line.saturating_sub(1))
                .ok()
                .and_then(|idx| h_lines.get(idx))
            else {
                continue;
            };
            let Some(var_name) = extract_lhs_binding_var(line_text) else {
                continue;
            };
            if !seen.insert((head_line, var_name.clone(), new_ret.clone())) {
                continue;
            }
            out.push(ReviewInlayDiff {
                line: head_line,
                token: var_name,
                kind: "type".to_owned(),
                old_label: old_ret.clone(),
                new_label: new_ret.clone(),
                target_id: Some(edge.to.clone()),
                target_lens: Some("flow".to_owned()),
                anchor: Some("after_binding".to_owned()),
            });
        }
    }
}

/// Emits `: -OldField +NewField` inlays after `.field` / `->field` accesses and `: -OldAlias +NewAlias`
/// inlays after type-alias uses on unedited lines inside `head_node`.
#[expect(
    clippy::too_many_arguments,
    reason = "scans unedited lines of one node for changed field accesses and type-alias uses"
)]
fn collect_field_and_alias_inlays(
    head_node: &DagNode,
    base_node: &DagNode,
    status: &str,
    head_lines: Option<&[String]>,
    base_lines: Option<&Vec<String>>,
    inlay_index: &ChangedTypeInlayIndex,
    seen: &mut HashSet<(u32, String, String)>,
    out: &mut Vec<ReviewInlayDiff>,
) {
    if inlay_index.fields.is_empty() && inlay_index.aliases.is_empty() {
        return;
    }
    let Some(h_lines) = head_lines else {
        return;
    };
    for head_line in head_node.start_line..=head_node.end_line {
        if map_unchanged_head_to_base_line(
            head_line, head_node, base_node, status, head_lines, base_lines,
        )
        .is_none()
        {
            continue;
        }
        let Some(line_text) = usize::try_from(head_line.saturating_sub(1))
            .ok()
            .and_then(|idx| h_lines.get(idx))
        else {
            continue;
        };
        let trimmed = line_text.trim();
        if trimmed.is_empty() || trimmed.starts_with("//") || trimmed.starts_with('#') {
            continue;
        }

        // Field-type changes: `.field` or `->field` not followed by `(`.
        for (fname, (old_ty, new_ty)) in &inlay_index.fields {
            if has_field_access(line_text, fname)
                && seen.insert((head_line, fname.clone(), new_ty.clone()))
            {
                out.push(ReviewInlayDiff {
                    line: head_line,
                    token: fname.clone(),
                    kind: "type".to_owned(),
                    old_label: old_ty.clone(),
                    new_label: new_ty.clone(),
                    target_id: None,
                    target_lens: None,
                    anchor: Some("after_field".to_owned()),
                });
            }
        }

        // Type-alias target changes: standalone identifier `alias_name` (skipping `type X = ...`).
        for (alias_name, (old_t, new_t)) in &inlay_index.aliases {
            if !trimmed.starts_with("type ")
                && !trimmed.starts_with("pub type ")
                && !trimmed.starts_with("typealias ")
                && !trimmed.starts_with("using ")
                && has_standalone_ident(line_text, alias_name)
                && seen.insert((head_line, alias_name.clone(), new_t.clone()))
            {
                out.push(ReviewInlayDiff {
                    line: head_line,
                    token: alias_name.clone(),
                    kind: "type".to_owned(),
                    old_label: old_t.clone(),
                    new_label: new_t.clone(),
                    target_id: None,
                    target_lens: None,
                    anchor: None,
                });
            }
        }
    }
}

/// Extracts the bound variable identifier from an unannotated assignment line across languages
/// (`let [mut] x = ...`, `const x = ...`, `var x = ...`, `auto x = ...`, `x := ...`, `x = ...`).
fn extract_lhs_binding_var(line: &str) -> Option<String> {
    let trimmed = line.trim();
    // Split on `:=` first (Go), else single `=` (excluding `==`, `!=`, `<=`, `>=`, `=>`).
    let lhs = if let Some((left, _)) = trimmed.split_once(":=") {
        left.trim()
    } else {
        let eq_pos = find_single_equals(trimmed)?;
        trimmed.get(..eq_pos)?.trim()
    };
    // Skip lines that already have an explicit type annotation (`let x: Foo = ...`).
    if lhs.contains(':') {
        return None;
    }
    let rest = lhs
        .strip_prefix("let mut ")
        .or_else(|| lhs.strip_prefix("let "))
        .or_else(|| lhs.strip_prefix("const "))
        .or_else(|| lhs.strip_prefix("var "))
        .or_else(|| lhs.strip_prefix("val "))
        .or_else(|| lhs.strip_prefix("auto "))
        .or_else(|| lhs.strip_prefix("final var "))
        .unwrap_or(lhs)
        .trim();
    if rest.is_empty()
        || !rest
            .chars()
            .all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
        || rest.chars().next().is_some_and(|ch| ch.is_ascii_digit())
    {
        return None;
    }
    Some(rest.to_owned())
}

/// Finds the byte offset of the first standalone `=` assignment operator in `text`.
fn find_single_equals(text: &str) -> Option<usize> {
    let bytes = text.as_bytes();
    for (idx, &byte) in bytes.iter().enumerate() {
        if byte != b'=' {
            continue;
        }
        let prev = idx
            .checked_sub(1)
            .and_then(|prev_idx| bytes.get(prev_idx))
            .copied();
        let next = bytes.get(idx.saturating_add(1)).copied();
        if matches!(prev, Some(b'=' | b'!' | b'<' | b'>' | b':'))
            || matches!(next, Some(b'=' | b'>'))
        {
            continue;
        }
        return Some(idx);
    }
    None
}

/// Returns `true` if `line` contains `.field` or `->field` (with identifier boundary and not a call).
fn has_field_access(line: &str, field: &str) -> bool {
    let bytes = line.as_bytes();
    let flen = field.len();
    let mut start = 0;
    while let Some(rel) = line.get(start..).and_then(|sub| sub.find(field)) {
        let idx = start.saturating_add(rel);
        let preceded_by_dot = idx >= 1 && bytes.get(idx.saturating_sub(1)) == Some(&b'.');
        let preceded_by_arrow = idx >= 2
            && bytes.get(idx.saturating_sub(2)) == Some(&b'-')
            && bytes.get(idx.saturating_sub(1)) == Some(&b'>');
        let after_idx = idx.saturating_add(flen);
        let after_byte = bytes.get(after_idx).copied();
        let ident_end = !after_byte.is_some_and(|ch| ch.is_ascii_alphanumeric() || ch == b'_');
        let not_call = line
            .get(after_idx..)
            .is_none_or(|rest| !rest.trim_start().starts_with('('));
        if (preceded_by_dot || preceded_by_arrow) && ident_end && not_call {
            return true;
        }
        start = idx.saturating_add(1);
    }
    false
}

/// Returns `true` if `line` contains `ident` at word boundaries.
fn has_standalone_ident(line: &str, ident: &str) -> bool {
    let bytes = line.as_bytes();
    let ilen = ident.len();
    let mut start = 0;
    while let Some(rel) = line.get(start..).and_then(|sub| sub.find(ident)) {
        let idx = start.saturating_add(rel);
        let prev_ok = idx == 0
            || !bytes
                .get(idx.saturating_sub(1))
                .is_some_and(|ch| ch.is_ascii_alphanumeric() || *ch == b'_');
        let next_ok = !bytes
            .get(idx.saturating_add(ilen))
            .is_some_and(|ch| ch.is_ascii_alphanumeric() || *ch == b'_');
        if prev_ok && next_ok {
            return true;
        }
        start = idx.saturating_add(1);
    }
    false
}

/// Maps `head_line` to its matching `base_line` only when the line's source text is identical
/// between Base and Head (so inlays only appear on unedited lines).
fn map_unchanged_head_to_base_line(
    head_line: u32,
    head_node: &DagNode,
    base_node: &DagNode,
    status: &str,
    head_lines: Option<&[String]>,
    base_lines: Option<&Vec<String>>,
) -> Option<u32> {
    let head_text = head_lines
        .and_then(|lines| lines.get(usize::try_from(head_line.checked_sub(1)?).ok()?))
        .map(|ln| ln.trim());

    if status == "unchanged" || status == "moved" {
        let offset = head_line.checked_sub(head_node.start_line)?;
        let base_line = base_node.start_line.checked_add(offset)?;
        if base_line > base_node.end_line {
            return None;
        }
        if let (Some(ht), Some(bl)) = (head_text, base_lines) {
            let bt = bl
                .get(usize::try_from(base_line.checked_sub(1)?).ok()?)
                .map(|ln| ln.trim())?;
            if ht != bt {
                return None;
            }
        }
        return Some(base_line);
    }

    // For modified nodes, only map if the exact trimmed line text exists in the base node span.
    let (ht, bl) = (head_text?, base_lines?);
    if ht.is_empty() {
        return None;
    }
    let slice = line_slice(bl, base_node.start_line, base_node.end_line)?;
    let (idx, _) = slice.iter().enumerate().find(|(_, ln)| ln.trim() == ht)?;
    let off = u32::try_from(idx).ok()?;
    base_node.start_line.checked_add(off)
}

/// Resolves the Base-side `(kind, old_label)` for a rebound call on `base_line`.
#[expect(
    clippy::too_many_arguments,
    reason = "checks removed internal edges, base type aliases, and external boundaries"
)]
fn resolve_rebind_old_label(
    base_node: &DagNode,
    base_line: u32,
    token: &str,
    new_target_id: &str,
    new_label: &str,
    outgoing_diff_edges: &[&ReviewDagEdge],
    display_names: &HashMap<String, String>,
    base_indices: Option<&DagNodeIndices<'_>>,
    base_hir: &HirLookupIndex<'_>,
) -> (&'static str, String, String) {
    // 1. Rebound from a removed internal edge on the same aligned line.
    for rem in outgoing_diff_edges {
        if rem.status == "removed"
            && rem.dispatch != "bridge"
            && rem.old_call_lines.contains(&base_line)
        {
            let rem_label = short_display_target(&rem.to, display_names);
            if callee_tail(&rem_label) == token {
                return ("call", rem_label, new_label.to_owned());
            }
        }
    }

    // 2. Owner type changed from a type alias (e.g. `type Lists<T> = Mutex<ListsInner<T>>` -> `struct Lists<T>`).
    if let Some((owner, _)) = new_label.rsplit_once('.') {
        let target_file = new_target_id.split("::").next().unwrap_or("");
        if let Some(alias_target) = find_base_type_alias_target(base_hir, target_file, owner) {
            return ("type", alias_target, owner.to_owned());
        }
    }

    // 3. Rebound from a Base external boundary on the same aligned line.
    if let Some(b_idx) = base_indices
        && let Some(ext_edges) = b_idx.ext_edges_by_from.get(base_node.id.as_str())
    {
        for &(ext, edge) in ext_edges {
            if edge.call_lines.contains(&base_line)
                && (ext.target == token
                    || ext.target.ends_with(&format!(".{token}"))
                    || ext.target.ends_with(&format!("::{token}")))
            {
                let label = if ext.origin.is_empty() {
                    ext.target.clone()
                } else {
                    format!("{}::{}", ext.origin, ext.target)
                };
                return ("call", label, new_label.to_owned());
            }
        }
    }

    ("call", "external".to_owned(), new_label.to_owned())
}

/// Finds a Base-side `TypeKind::Alias` declaration for `owner` and returns its underlying target text.
fn find_base_type_alias_target(
    base_hir: &HirLookupIndex<'_>,
    preferred_file: &str,
    owner: &str,
) -> Option<String> {
    if let Some(file_idx) = base_hir.by_file.get(preferred_file)
        && let Some(decls) = file_idx.types_by_name.get(owner)
        && let Some(target) = decls.iter().find_map(|ty| {
            (ty.kind == TypeKind::Alias)
                .then(|| ty.alias_target.clone())
                .flatten()
        })
    {
        return Some(target);
    }
    base_hir.by_file.values().find_map(|file_idx| {
        let decls = file_idx.types_by_name.get(owner)?;
        decls.iter().find_map(|ty| {
            (ty.kind == TypeKind::Alias)
                .then(|| ty.alias_target.clone())
                .flatten()
        })
    })
}

/// Returns a concise human-readable symbol name for a target node ID (e.g. `Lists.lock`).
fn short_display_target(id: &str, display_names: &HashMap<String, String>) -> String {
    let raw = display_names.get(id).map_or(id, String::as_str);
    raw.rsplit("::")
        .next()
        .unwrap_or(raw)
        .split('#')
        .next()
        .unwrap_or(raw)
        .to_owned()
}

/// Extracts the trailing method/function identifier from a short display name (`Lists.lock` -> `lock`).
fn callee_tail(short_name: &str) -> &str {
    short_name.rsplit('.').next().unwrap_or(short_name)
}

/// Collects changed node IDs and synthesizes bridge edges for the head-only diff fallback.
fn synthesize_head_only_bridges(
    head_dag: &Dag,
    ext_map: &HashMap<&str, &ExternalBoundary>,
) -> (HashSet<String>, Vec<ReviewDagEdge>, HashSet<String>) {
    let mut changed_ids: HashSet<String> = HashSet::new();
    let mut changed_order: Vec<String> = Vec::new();
    for node in &head_dag.nodes {
        if node.changed && changed_ids.insert(node.id.clone()) {
            changed_order.push(node.id.clone());
        }
    }

    let head_simple = dag_to_simple_edges(head_dag, ext_map);
    let direct_pairs: HashSet<(&str, &str)> = head_simple
        .iter()
        .filter(|edge| {
            changed_ids.contains(edge.from.as_ref()) && changed_ids.contains(edge.to.as_ref())
        })
        .map(|edge| (edge.from.as_ref(), edge.to.as_ref()))
        .collect();
    let (bridge_edges, bridge_hops_set) = synthesize_bridges_on_graph(
        &head_simple,
        &changed_ids,
        &changed_order,
        &direct_pairs,
        "preserved",
    );
    (changed_ids, bridge_edges, bridge_hops_set)
}

/// Fallback single-graph diff conversion when no base revision or preloaded base is available
/// (e.g. raw `--diff patch` outside a git repository).
fn convert_head_only_diff_dag(head_dag: &Dag, ctx: &DiffContext<'_>) -> LayerDag {
    let ext_map: HashMap<&str, &ExternalBoundary> = head_dag
        .external_boundaries
        .iter()
        .map(|ext| (ext.id.as_str(), ext))
        .collect();
    let (changed_ids, bridge_edges, bridge_hops_set) =
        synthesize_head_only_bridges(head_dag, &ext_map);

    let all_edges: Vec<ReviewDagEdge> = head_dag
        .edges
        .iter()
        .filter(|edge| !ext_map.contains_key(edge.to.as_str()))
        .map(|edge| to_review_edge(edge, "preserved", Vec::new(), Vec::new()))
        .collect();

    let keep_ids = compute_dual_keep_ids(
        head_dag,
        &changed_ids,
        &bridge_hops_set,
        &all_edges,
        ctx.changed_paths,
    );
    let head_indices = DagNodeIndices::build(head_dag, &ext_map);
    let mut diff_edges_by_from: HashMap<&str, Vec<&ReviewDagEdge>> =
        HashMap::with_capacity(keep_ids.len());
    for edge in &all_edges {
        if keep_ids.contains(&edge.from) {
            diff_edges_by_from
                .entry(edge.from.as_str())
                .or_default()
                .push(edge);
        }
    }
    let node_by_id: HashMap<&str, &DagNode> = head_dag
        .nodes
        .iter()
        .map(|node| (node.id.as_str(), node))
        .collect();
    let display_names: HashMap<String, String> = head_dag
        .nodes
        .iter()
        .map(|node| (node.id.clone(), node.qualified_name.clone()))
        .collect();

    let mut file_meta = FileMetaCache::new(ctx.registry);
    let nodes: Vec<ReviewDagNode> = head_dag
        .nodes
        .iter()
        .filter(|node| keep_ids.contains(&node.id))
        .map(|node| {
            let status = if node.changed {
                "modified".to_owned()
            } else {
                "unchanged".to_owned()
            };
            build_single_diff_node(
                &node.id,
                node,
                Some(node),
                None,
                node.changed,
                status,
                None,
                None,
                &head_indices,
                None,
                &node_by_id,
                &diff_edges_by_from,
                &display_names,
                &mut file_meta,
                ctx,
            )
        })
        .collect();

    let mut edges: Vec<ReviewDagEdge> = all_edges
        .into_iter()
        .filter(|edge| keep_ids.contains(&edge.from) && keep_ids.contains(&edge.to))
        .collect();
    edges.extend(bridge_edges);

    let intra_scc_edges = head_dag
        .intra_scc_edges
        .iter()
        .map(|edge| to_review_edge(edge, "preserved", Vec::new(), Vec::new()))
        .collect();
    let referenced_exts: HashSet<&str> = nodes
        .iter()
        .flat_map(|node| node.externals.iter().map(|ext| ext.id.as_str()))
        .collect();
    let external_boundaries = head_dag
        .external_boundaries
        .iter()
        .filter(|ext| referenced_exts.contains(ext.id.as_str()))
        .map(to_review_external)
        .collect();

    LayerDag {
        nodes,
        edges,
        external_boundaries,
        intra_scc_edges,
    }
}

/// Indexed base DAG nodes used while aligning base and head nodes.
struct BaseAlignmentIndex<'dag> {
    /// Base nodes grouped by `(file, qualified_name)` and sorted by start line.
    by_key: HashMap<(&'dag str, &'dag str), Vec<&'dag DagNode>>,
    /// Base recursive-group SCC nodes grouped by file.
    sccs_by_file: HashMap<&'dag str, Vec<&'dag DagNode>>,
}

/// Strips an optional leading `<file>::` prefix from `qualified_name` so symbols in a renamed
/// file (`old_path -> new_path`) align on `(base_file, symbol_qualified_name)`.
fn file_relative_qualified_name(node: &DagNode) -> &str {
    node.qualified_name
        .strip_prefix(node.file.as_str())
        .and_then(|rest| rest.strip_prefix("::"))
        .unwrap_or(node.qualified_name.as_str())
}

/// Indexes base DAG nodes by `(file, file_relative_qualified_name)` (sorted by start line) and
/// SCCs by file.
fn index_base_nodes_for_alignment(base: &Dag) -> BaseAlignmentIndex<'_> {
    let mut by_key: HashMap<(&str, &str), Vec<&DagNode>> = HashMap::with_capacity(base.nodes.len());
    let mut sccs_by_file: HashMap<&str, Vec<&DagNode>> = HashMap::new();
    for bnode in &base.nodes {
        by_key
            .entry((bnode.file.as_str(), file_relative_qualified_name(bnode)))
            .or_default()
            .push(bnode);
        if bnode.kind == DagNodeKind::RecursiveGroup {
            sccs_by_file
                .entry(bnode.file.as_str())
                .or_default()
                .push(bnode);
        }
    }
    #[expect(
        clippy::iter_over_hash_type,
        reason = "sorts each overload bucket independently in place"
    )]
    for group in by_key.values_mut() {
        if group.len() > 1 {
            group.sort_unstable_by_key(|node| node.start_line);
        }
    }
    BaseAlignmentIndex {
        by_key,
        sccs_by_file,
    }
}

/// Aligns nodes between `base` and `head` on canonical `(base_file, qualified_name)`, handling
/// renames and disambiguating overloaded signatures cleanly.
fn align_nodes(base: &Dag, head: &Dag, ctx: &DiffContext<'_>) -> NodeAlignment {
    let BaseAlignmentIndex {
        by_key: base_by_key,
        sccs_by_file: base_sccs_by_file,
    } = index_base_nodes_for_alignment(base);

    let mut head_by_key: HashMap<(&str, &str), Vec<&DagNode>> =
        HashMap::with_capacity(head.nodes.len());
    let mut head_key_order: Vec<(&str, &str)> = Vec::with_capacity(head.nodes.len());
    let mut head_sccs: Vec<(&str, &DagNode)> = Vec::new();
    for hnode in &head.nodes {
        let base_file = ctx
            .old_paths
            .get(&hnode.file)
            .map_or(hnode.file.as_str(), String::as_str);
        if hnode.kind == DagNodeKind::RecursiveGroup {
            head_sccs.push((base_file, hnode));
        } else {
            let key = (base_file, file_relative_qualified_name(hnode));
            if let Some(group) = head_by_key.get_mut(&key) {
                group.push(hnode);
            } else {
                head_key_order.push(key);
                drop(head_by_key.insert(key, vec![hnode]));
            }
        }
    }
    #[expect(
        clippy::iter_over_hash_type,
        reason = "sorts each overload bucket independently in place"
    )]
    for group in head_by_key.values_mut() {
        if group.len() > 1 {
            group.sort_unstable_by_key(|node| node.start_line);
        }
    }

    let cap = head.nodes.len().min(base.nodes.len());
    let mut head_to_base = HashMap::with_capacity(cap);
    let mut base_to_head = HashMap::with_capacity(cap);
    let mut matched_base: HashSet<&str> = HashSet::with_capacity(base.nodes.len());

    for key in head_key_order {
        let (Some(hgroup), Some(bgroup)) = (head_by_key.get(&key), base_by_key.get(&key)) else {
            continue;
        };
        if hgroup.len() == bgroup.len() {
            // Same overload count in declaration order: pair monotonically so line shifts
            // above the group never swap adjacent overloads.
            for (hnode, bnode) in hgroup.iter().zip(bgroup.iter()) {
                let _: bool = matched_base.insert(bnode.id.as_str());
                drop(head_to_base.insert(hnode.id.clone(), bnode.id.clone()));
                drop(base_to_head.insert(bnode.id.clone(), hnode.id.clone()));
            }
        } else {
            for hnode in hgroup {
                if let Some(bnode) = pick_best_base_candidate(bgroup, hnode, &matched_base) {
                    let _: bool = matched_base.insert(bnode.id.as_str());
                    drop(head_to_base.insert(hnode.id.clone(), bnode.id.clone()));
                    drop(base_to_head.insert(bnode.id.clone(), hnode.id.clone()));
                }
            }
        }
    }

    for (base_file, hnode) in head_sccs {
        let best = base_by_key
            .get(&(base_file, file_relative_qualified_name(hnode)))
            .and_then(|candidates| pick_best_base_candidate(candidates, hnode, &matched_base))
            .or_else(|| {
                find_matching_scc_base(&base_sccs_by_file, hnode, base_file, &matched_base)
            });
        if let Some(bnode) = best {
            let _: bool = matched_base.insert(bnode.id.as_str());
            drop(head_to_base.insert(hnode.id.clone(), bnode.id.clone()));
            drop(base_to_head.insert(bnode.id.clone(), hnode.id.clone()));
        }
    }

    // Pass 2: Cross-file moves that preserve the exact semantic FQN (`qualified_name`).
    // Never collapses symbols whose FQN changed (different package/module/class).
    align_cross_file_same_fqn(
        base,
        head,
        ctx,
        &mut matched_base,
        &mut head_to_base,
        &mut base_to_head,
    );

    let mut removed_base_order = Vec::new();
    let mut removed_base_ids = HashSet::new();
    for bnode in &base.nodes {
        if matched_base.contains(bnode.id.as_str()) {
            continue;
        }
        let in_touched_file =
            ctx.base_touched_paths.contains(&bnode.file) || is_base_node_hunk_touched(bnode, ctx);
        if in_touched_file && removed_base_ids.insert(bnode.id.clone()) {
            removed_base_order.push(bnode.id.clone());
        }
    }

    NodeAlignment {
        head_to_base,
        base_to_head,
        removed_base_order,
        removed_base_ids,
    }
}

/// Maps [`DagNodeKind`] to a compact hashable discriminant for cross-file FQN alignment.
const fn node_kind_tag(kind: DagNodeKind) -> u8 {
    match kind {
        DagNodeKind::Callable => 0,
        DagNodeKind::Declaration => 1,
        DagNodeKind::RecursiveGroup => 2,
    }
}

/// Extracts a cross-file-stable semantic FQN key `(scope_dir, symbol_fqn)` for `node` when
/// moving the symbol to another file preserves its semantic FQN (e.g. Go package file split in
/// the same directory, C++ namespace/class-qualified member, Java package+class FQN, or Rust
/// `impl Type` method in the same directory).
///
/// Returns `None` for file-as-module languages (Python, JS/TS) or unqualified file-scoped symbols
/// whose semantic FQN changes when moved to a different file.
fn canonical_cross_file_fqn<'node>(
    node: &'node DagNode,
    lang: &str,
) -> Option<(&'node str, &'node str)> {
    let raw = node
        .qualified_name
        .strip_prefix(node.file.as_str())
        .and_then(|rest| rest.strip_prefix("::"))
        .unwrap_or(node.qualified_name.as_str());
    let symbol_fqn = raw.split('#').next().unwrap_or(raw);
    if symbol_fqn.is_empty() {
        return None;
    }
    let dir = node.file.rsplit_once('/').map_or("", |(parent, _)| parent);

    match lang {
        "go" => symbol_fqn.contains('.').then_some((dir, symbol_fqn)),
        "java" | "swift" | "proto" => symbol_fqn.contains('.').then_some(("", symbol_fqn)),
        "cpp" | "c" | "c++" => {
            (symbol_fqn.contains('.') || symbol_fqn.contains("::")).then_some(("", symbol_fqn))
        }
        "rust" => {
            (symbol_fqn.contains('.') || symbol_fqn.contains("::")).then_some((dir, symbol_fqn))
        }
        _ => None,
    }
}

/// Pass-2 alignment for cross-file symbol moves that preserve the exact canonical FQN
/// (`qualified_name`) and node kind (e.g. splitting a Go package across files, or moving a C++
/// out-of-line method between translation units in the same namespace/class).
fn align_cross_file_same_fqn<'dag>(
    base: &'dag Dag,
    head: &'dag Dag,
    ctx: &DiffContext<'_>,
    matched_base: &mut HashSet<&'dag str>,
    head_to_base: &mut HashMap<String, String>,
    base_to_head: &mut HashMap<String, String>,
) {
    let mut file_meta = FileMetaCache::new(ctx.registry);
    let mut unmatched_base: HashMap<(u8, &'dag str, &'dag str), Vec<&'dag DagNode>> =
        HashMap::new();
    for bnode in &base.nodes {
        if bnode.kind == DagNodeKind::RecursiveGroup
            || bnode.qualified_name.is_empty()
            || matched_base.contains(bnode.id.as_str())
        {
            continue;
        }
        let in_touched =
            ctx.base_touched_paths.contains(&bnode.file) || is_base_node_hunk_touched(bnode, ctx);
        if !in_touched {
            continue;
        }
        let (lang, _) = file_meta.get_or_classify(&bnode.file);
        if let Some((scope_dir, sym_fqn)) = canonical_cross_file_fqn(bnode, &lang) {
            unmatched_base
                .entry((node_kind_tag(bnode.kind), scope_dir, sym_fqn))
                .or_default()
                .push(bnode);
        }
    }
    if unmatched_base.is_empty() {
        return;
    }

    let mut unmatched_head: HashMap<(u8, &'dag str, &'dag str), Vec<&'dag DagNode>> =
        HashMap::new();
    let mut head_keys: Vec<(u8, &'dag str, &'dag str)> = Vec::new();
    for hnode in &head.nodes {
        if hnode.kind == DagNodeKind::RecursiveGroup
            || hnode.qualified_name.is_empty()
            || head_to_base.contains_key(&hnode.id)
            || !ctx.changed_paths.contains(&hnode.file)
        {
            continue;
        }
        let (lang, _) = file_meta.get_or_classify(&hnode.file);
        let Some((scope_dir, sym_fqn)) = canonical_cross_file_fqn(hnode, &lang) else {
            continue;
        };
        let key = (node_kind_tag(hnode.kind), scope_dir, sym_fqn);
        if !unmatched_base.contains_key(&key) {
            continue;
        }
        if let Some(group) = unmatched_head.get_mut(&key) {
            group.push(hnode);
        } else {
            head_keys.push(key);
            drop(unmatched_head.insert(key, vec![hnode]));
        }
    }

    for key in head_keys {
        let (Some(hgroup), Some(bgroup)) = (unmatched_head.get(&key), unmatched_base.get(&key))
        else {
            continue;
        };
        if hgroup.len() == 1 && bgroup.len() == 1 {
            if let (Some(&hnode), Some(&bnode)) = (hgroup.first(), bgroup.first())
                && hnode.file != bnode.file
                && !matched_base.contains(bnode.id.as_str())
            {
                let _: bool = matched_base.insert(bnode.id.as_str());
                drop(head_to_base.insert(hnode.id.clone(), bnode.id.clone()));
                drop(base_to_head.insert(bnode.id.clone(), hnode.id.clone()));
            }
            continue;
        }
        // Multiple overloads with the same FQN: only pair unambiguous body-identical matches.
        for &hnode in hgroup {
            let Some(&head_lines) = ctx.head_lines_by_path.get(hnode.file.as_str()) else {
                continue;
            };
            let found = bgroup.iter().copied().find(|bnode| {
                bnode.file != hnode.file
                    && !matched_base.contains(bnode.id.as_str())
                    && ctx.base_lines_by_path.get(&bnode.file).is_some_and(|bl| {
                        slices_body_identical(
                            bl,
                            bnode.start_line,
                            bnode.end_line,
                            head_lines,
                            hnode.start_line,
                            hnode.end_line,
                        )
                    })
            });
            if let Some(bnode) = found {
                let _: bool = matched_base.insert(bnode.id.as_str());
                drop(head_to_base.insert(hnode.id.clone(), bnode.id.clone()));
                drop(base_to_head.insert(bnode.id.clone(), hnode.id.clone()));
            }
        }
    }
}

/// Picks the best unmatched base candidate for `hnode`, preferring exact ID match then closest line.
fn pick_best_base_candidate<'dag>(
    candidates: &[&'dag DagNode],
    hnode: &DagNode,
    matched_base: &HashSet<&str>,
) -> Option<&'dag DagNode> {
    let mut best: Option<(&'dag DagNode, u32)> = None;
    for &cand in candidates {
        if matched_base.contains(cand.id.as_str()) {
            continue;
        }
        if cand.id == hnode.id {
            return Some(cand);
        }
        let dist = cand.start_line.abs_diff(hnode.start_line);
        if best.is_none_or(|(_, best_dist)| dist < best_dist) {
            best = Some((cand, dist));
        }
    }
    best.map(|(node, _)| node)
}

/// Fallback matcher for `RecursiveGroup` nodes whose member sets overlap in the same file.
fn find_matching_scc_base<'dag>(
    base_sccs_by_file: &HashMap<&str, Vec<&'dag DagNode>>,
    hnode: &DagNode,
    base_file: &str,
    matched_base: &HashSet<&str>,
) -> Option<&'dag DagNode> {
    let candidates = base_sccs_by_file.get(base_file)?;
    let head_members: HashSet<&str> = hnode.members.iter().map(String::as_str).collect();
    candidates.iter().copied().find(|bnode| {
        !matched_base.contains(bnode.id.as_str())
            && bnode
                .members
                .iter()
                .any(|member| head_members.contains(member.as_str()))
    })
}

/// Returns the canonical output node ID for a removed base-only node.
fn removed_node_id(base_id: &str) -> String {
    format!("removed::{base_id}")
}

/// Maps a base node ID to its canonical output ID (head ID if matched, else `removed::<id>`).
fn canonical_base_id<'aln>(
    base_id: &str,
    alignment: &'aln NodeAlignment,
) -> Option<Cow<'aln, str>> {
    if let Some(head_id) = alignment.base_to_head.get(base_id) {
        return Some(Cow::Borrowed(head_id.as_str()));
    }
    if alignment.removed_base_ids.contains(base_id) {
        return Some(Cow::Owned(removed_node_id(base_id)));
    }
    None
}

/// Diffs all non-external edges between `base` and `head`, returning the combined edge list.
fn diff_direct_edges(
    base: &Dag,
    head: &Dag,
    alignment: &NodeAlignment,
    base_ext_map: &HashMap<&str, &ExternalBoundary>,
    head_ext_map: &HashMap<&str, &ExternalBoundary>,
) -> Vec<ReviewDagEdge> {
    let mut head_edges: HashMap<(&str, &str, &'static str), &DagEdge> =
        HashMap::with_capacity(head.edges.len());
    let mut head_order: Vec<(&str, &str, &'static str)> = Vec::with_capacity(head.edges.len());
    for edge in &head.edges {
        if head_ext_map.contains_key(edge.to.as_str()) {
            continue;
        }
        let key = (
            edge.from.as_str(),
            edge.to.as_str(),
            dispatch_str(edge.dispatch),
        );
        if head_edges.insert(key, edge).is_none() {
            head_order.push(key);
        }
    }

    let mut base_edges: HashMap<(Cow<'_, str>, Cow<'_, str>, &'static str), &DagEdge> =
        HashMap::with_capacity(base.edges.len());
    let mut base_order: Vec<(Cow<'_, str>, Cow<'_, str>, &'static str)> =
        Vec::with_capacity(base.edges.len());
    for edge in &base.edges {
        if base_ext_map.contains_key(edge.to.as_str()) {
            continue;
        }
        let (Some(from_id), Some(to_id)) = (
            canonical_base_id(&edge.from, alignment),
            canonical_base_id(&edge.to, alignment),
        ) else {
            continue;
        };
        let key = (from_id.clone(), to_id.clone(), dispatch_str(edge.dispatch));
        if base_edges.insert(key, edge).is_none() {
            base_order.push((from_id, to_id, dispatch_str(edge.dispatch)));
        }
    }

    let mut diff_edges = Vec::with_capacity(head_order.len());

    for key @ (from_str, to_str, disp) in head_order {
        let Some(&head_edge) = head_edges.get(&key) else {
            continue;
        };
        let lookup_key = (Cow::Borrowed(from_str), Cow::Borrowed(to_str), disp);
        if let Some(base_edge) = base_edges.get(&lookup_key) {
            diff_edges.push(to_review_edge(
                head_edge,
                "preserved",
                base_edge.call_lines.clone(),
                Vec::new(),
            ));
        } else {
            diff_edges.push(to_review_edge(head_edge, "added", Vec::new(), Vec::new()));
        }
    }

    for key in base_order {
        if head_edges.contains_key(&(key.0.as_ref(), key.1.as_ref(), key.2)) {
            continue;
        }
        let Some(&base_edge) = base_edges.get(&key) else {
            continue;
        };
        let (from_id, to_id, disp) = key;
        diff_edges.push(ReviewDagEdge {
            from: from_id.into_owned(),
            to: to_id.into_owned(),
            dispatch: disp.to_owned(),
            status: "removed".to_owned(),
            call_lines: Vec::new(),
            old_call_lines: base_edge.call_lines.clone(),
            confidence: if base_edge.confidence.is_certain() {
                "certain".to_owned()
            } else {
                "possible".to_owned()
            },
            reason: base_edge.reason.map(|why| reason_str(why).to_owned()),
            from_member: base_edge.from_member.clone(),
            to_member: base_edge.to_member.clone(),
            bridge_hops: Vec::new(),
        });
    }

    diff_edges
}

/// Synthesizes collapsed optional-reading bridges across 1..=4 unchanged intermediates in both
/// `head` and `base`, reconciling their statuses (`"added"`, `"removed"`, `"preserved"`).
#[expect(
    clippy::too_many_arguments,
    reason = "reconciles head and base bridge synthesis across dual DAGs"
)]
fn synthesize_dual_bridges(
    base: &Dag,
    head: &Dag,
    alignment: &NodeAlignment,
    changed_ids: &HashSet<String>,
    changed_order: &[String],
    all_diff_edges: &[ReviewDagEdge],
    base_ext_map: &HashMap<&str, &ExternalBoundary>,
    head_ext_map: &HashMap<&str, &ExternalBoundary>,
) -> (Vec<ReviewDagEdge>, HashSet<String>) {
    let direct_pairs: HashSet<(&str, &str)> = all_diff_edges
        .iter()
        .filter(|edge| changed_ids.contains(&edge.from) && changed_ids.contains(&edge.to))
        .map(|edge| (edge.from.as_str(), edge.to.as_str()))
        .collect();

    let head_simple = dag_to_simple_edges(head, head_ext_map);
    let (mut head_bridges, mut hop_ids) = synthesize_bridges_on_graph(
        &head_simple,
        changed_ids,
        changed_order,
        &direct_pairs,
        "added",
    );

    let mut base_simple = Vec::with_capacity(base.edges.len());
    for edge in &base.edges {
        if base_ext_map.contains_key(edge.to.as_str()) {
            continue;
        }
        let (Some(from_id), Some(to_id)) = (
            canonical_base_id(&edge.from, alignment),
            canonical_base_id(&edge.to, alignment),
        ) else {
            continue;
        };
        base_simple.push(SimpleEdge {
            from: from_id,
            to: to_id,
            call_lines: edge.call_lines.as_slice(),
            possible: !edge.confidence.is_certain(),
            reason: edge.reason,
        });
    }
    let (base_bridges, base_hop_ids) = synthesize_bridges_on_graph(
        &base_simple,
        changed_ids,
        changed_order,
        &direct_pairs,
        "removed",
    );
    hop_ids.extend(base_hop_ids);

    let mut base_bridge_map: HashMap<(String, String), usize> =
        HashMap::with_capacity(base_bridges.len());
    for (idx, bridge) in base_bridges.iter().enumerate() {
        let _: Option<usize> =
            base_bridge_map.insert((bridge.from.clone(), bridge.to.clone()), idx);
    }

    let mut matched_base_bridge = vec![false; base_bridges.len()];
    for bridge in &mut head_bridges {
        let pair = (bridge.from.clone(), bridge.to.clone());
        if let Some(&b_idx) = base_bridge_map.get(&pair)
            && let Some(base_bridge) = base_bridges.get(b_idx)
        {
            "preserved".clone_into(&mut bridge.status);
            bridge
                .old_call_lines
                .clone_from(&base_bridge.old_call_lines);
            if let Some(slot) = matched_base_bridge.get_mut(b_idx) {
                *slot = true;
            }
        }
    }

    for (idx, base_bridge) in base_bridges.into_iter().enumerate() {
        if !matched_base_bridge.get(idx).copied().unwrap_or(false) {
            head_bridges.push(base_bridge);
        }
    }

    (head_bridges, hop_ids)
}

/// Converts a [`Dag`]'s non-external edges into [`SimpleEdge`]s without allocating new strings.
fn dag_to_simple_edges<'dag>(
    dag: &'dag Dag,
    ext_map: &HashMap<&str, &ExternalBoundary>,
) -> Vec<SimpleEdge<'dag>> {
    dag.edges
        .iter()
        .filter(|edge| !ext_map.contains_key(edge.to.as_str()))
        .map(|edge| SimpleEdge {
            from: Cow::Borrowed(edge.from.as_str()),
            to: Cow::Borrowed(edge.to.as_str()),
            call_lines: edge.call_lines.as_slice(),
            possible: !edge.confidence.is_certain(),
            reason: edge.reason,
        })
        .collect()
}

/// Synthesizes `bridge` edges across 1..=4 unchanged intermediates between changed nodes.
fn synthesize_bridges_on_graph(
    edges: &[SimpleEdge<'_>],
    changed_ids: &HashSet<String>,
    changed_order: &[String],
    direct_pairs: &HashSet<(&str, &str)>,
    default_status: &str,
) -> (Vec<ReviewDagEdge>, HashSet<String>) {
    let mut adj: HashMap<&str, Vec<&SimpleEdge<'_>>> =
        HashMap::with_capacity((edges.len() >> 1).saturating_add(1));
    for edge in edges {
        adj.entry(edge.from.as_ref()).or_default().push(edge);
    }

    let mut bridges = Vec::new();
    let mut seen_bridge_pairs: HashSet<(&str, &str)> = HashSet::new();
    let mut hop_ids: HashSet<String> = HashSet::new();
    let mut visited: HashSet<&str> = HashSet::new();
    let mut queue: VecDeque<BridgeStep<'_>> = VecDeque::new();

    for start in changed_order {
        let Some(first_edges) = adj.get(start.as_str()) else {
            continue;
        };
        visited.clear();
        queue.clear();

        for edge in first_edges {
            let to_str = edge.to.as_ref();
            if !changed_ids.contains(to_str) && visited.insert(to_str) {
                queue.push_back((
                    to_str,
                    SmallPath::single(to_str),
                    edge.call_lines,
                    edge.possible,
                    edge.reason,
                ));
            }
        }

        while let Some((curr, path, first_lines, possible, reason)) = queue.pop_front() {
            let Some(neighbors) = adj.get(curr) else {
                continue;
            };
            for edge in neighbors {
                let to_str = edge.to.as_ref();
                if to_str == start.as_str() {
                    continue;
                }
                let next_possible = possible || edge.possible;
                let next_reason = reason.or(edge.reason);
                if changed_ids.contains(to_str) {
                    let pair = (start.as_str(), to_str);
                    if !direct_pairs.contains(&pair) && seen_bridge_pairs.insert(pair) {
                        for &hop in path.as_slice() {
                            if !hop_ids.contains(hop) {
                                let _: bool = hop_ids.insert(hop.to_owned());
                            }
                        }
                        let (call_lines, old_call_lines) = if default_status == "removed" {
                            (Vec::new(), first_lines.to_vec())
                        } else {
                            (first_lines.to_vec(), Vec::new())
                        };
                        bridges.push(ReviewDagEdge {
                            from: start.clone(),
                            to: to_str.to_owned(),
                            dispatch: "bridge".to_owned(),
                            status: default_status.to_owned(),
                            call_lines,
                            old_call_lines,
                            confidence: if next_possible {
                                "possible".to_owned()
                            } else {
                                "certain".to_owned()
                            },
                            reason: next_reason.map(|why| reason_str(why).to_owned()),
                            from_member: None,
                            to_member: None,
                            bridge_hops: path
                                .as_slice()
                                .iter()
                                .map(|hop| (*hop).to_owned())
                                .collect(),
                        });
                    }
                    continue;
                }
                if path.len < 4 && visited.insert(to_str) {
                    queue.push_back((
                        to_str,
                        path.pushed(to_str),
                        first_lines,
                        next_possible,
                        next_reason,
                    ));
                }
            }
        }
    }

    (bridges, hop_ids)
}

/// Computes the set of canonical node IDs to keep in the diff `LayerDag`.
fn compute_dual_keep_ids(
    head_dag: &Dag,
    changed_ids: &HashSet<String>,
    bridge_hops: &HashSet<String>,
    all_diff_edges: &[ReviewDagEdge],
    changed_paths: &BTreeSet<String>,
) -> HashSet<String> {
    let mut keep_ids: HashSet<String> =
        HashSet::with_capacity(changed_ids.len().saturating_add(bridge_hops.len()));
    keep_ids.extend(changed_ids.iter().cloned());
    keep_ids.extend(bridge_hops.iter().cloned());
    for node in &head_dag.nodes {
        if changed_paths.contains(&node.file) {
            let _: bool = keep_ids.insert(node.id.clone());
        }
    }
    for edge in all_diff_edges {
        if changed_ids.contains(&edge.from) || changed_ids.contains(&edge.to) {
            let _: bool = keep_ids.insert(edge.from.clone());
            let _: bool = keep_ids.insert(edge.to.clone());
        }
    }
    keep_ids
}

/// Builds a map from canonical node ID to qualified display name across head and removed nodes.
fn build_display_name_map(
    base: &Dag,
    head: &Dag,
    alignment: &NodeAlignment,
) -> HashMap<String, String> {
    let mut out = HashMap::with_capacity(
        head.nodes
            .len()
            .saturating_add(alignment.removed_base_ids.len()),
    );
    for node in &head.nodes {
        drop(out.insert(node.id.clone(), node.qualified_name.clone()));
    }
    for node in &base.nodes {
        if alignment.removed_base_ids.contains(&node.id) {
            drop(out.insert(removed_node_id(&node.id), node.qualified_name.clone()));
        }
    }
    out
}

/// Populates `node.internal_calls` ordered by line from internal edges, externals, and unresolved.
fn build_internal_calls(
    head_node: Option<&DagNode>,
    base_node: Option<&DagNode>,
    outgoing_diff_edges: &[&ReviewDagEdge],
    display_names: &HashMap<String, String>,
    head_indices: &DagNodeIndices<'_>,
    base_indices: Option<&DagNodeIndices<'_>>,
    primary_unresolved: &[ReviewUnresolved],
) -> Vec<ReviewInternalCall> {
    let mut calls = Vec::new();

    // 1. Internal outgoing edges (added / removed / preserved).
    for &edge in outgoing_diff_edges {
        if edge.dispatch == "bridge" {
            continue;
        }
        let target_name = display_names.get(&edge.to).map_or_else(
            || Cow::Owned(short_symbol(&edge.to)),
            |name| Cow::Borrowed(name.as_str()),
        );
        push_edge_internal_calls(edge, target_name.as_ref(), &mut calls);
    }

    // 2. External boundary outgoing edges (diffed between head and base).
    let head_ext_edges = collect_node_ext_lines(head_node, head_indices);
    let base_ext_edges = base_indices.map_or_default(|bi| collect_node_ext_lines(base_node, bi));
    push_diffed_external_calls(&head_ext_edges, &base_ext_edges, &mut calls);

    // 3. Unresolved internal calls inside this node's span.
    if head_node.is_some() {
        let base_unres = base_indices
            .and_then(|bi| base_node.map(|bn| collect_node_unresolved(bn, bi)))
            .unwrap_or_default();
        push_diffed_unresolved_calls(primary_unresolved, &base_unres, &mut calls);
    } else {
        push_diffed_unresolved_calls(&[], primary_unresolved, &mut calls);
    }

    calls.sort_by(|left, right| {
        let l_line = left.line.or(left.old_line).unwrap_or(u32::MAX);
        let r_line = right.line.or(right.old_line).unwrap_or(u32::MAX);
        l_line
            .cmp(&r_line)
            .then_with(|| left.target_name.cmp(&right.target_name))
            .then_with(|| left.status.cmp(&right.status))
    });
    calls
}

/// Appends [`ReviewInternalCall`] entries for one diffed internal edge.
fn push_edge_internal_calls(
    edge: &ReviewDagEdge,
    target_name: &str,
    out: &mut Vec<ReviewInternalCall>,
) {
    if edge.status == "removed" {
        if edge.old_call_lines.is_empty() {
            out.push(ReviewInternalCall {
                line: None,
                old_line: None,
                target_id: Some(edge.to.clone()),
                target_name: target_name.to_owned(),
                dispatch: edge.dispatch.clone(),
                status: "removed".to_owned(),
                confidence: edge.confidence.clone(),
                reason: edge.reason.clone(),
            });
        } else {
            for &old_ln in &edge.old_call_lines {
                out.push(ReviewInternalCall {
                    line: None,
                    old_line: Some(old_ln),
                    target_id: Some(edge.to.clone()),
                    target_name: target_name.to_owned(),
                    dispatch: edge.dispatch.clone(),
                    status: "removed".to_owned(),
                    confidence: edge.confidence.clone(),
                    reason: edge.reason.clone(),
                });
            }
        }
        return;
    }

    let count = edge.call_lines.len().max(1);
    for idx in 0..count {
        out.push(ReviewInternalCall {
            line: edge.call_lines.get(idx).copied(),
            old_line: edge.old_call_lines.get(idx).copied(),
            target_id: Some(edge.to.clone()),
            target_name: target_name.to_owned(),
            dispatch: edge.dispatch.clone(),
            status: edge.status.clone(),
            confidence: edge.confidence.clone(),
            reason: edge.reason.clone(),
        });
    }
}

/// Collects `ext_id -> (target_name, call_lines)` for a single node's outgoing external edges.
fn collect_node_ext_lines<'dag>(
    node: Option<&DagNode>,
    indices: &'dag DagNodeIndices<'dag>,
) -> BTreeMap<&'dag str, (&'dag str, &'dag [u32])> {
    let mut out = BTreeMap::new();
    let Some(dag_node) = node else {
        return out;
    };
    let Some(ext_edges) = indices.ext_edges_by_from.get(dag_node.id.as_str()) else {
        return out;
    };
    for &(ext, edge) in ext_edges {
        let _: Option<(&str, &[u32])> = out.insert(
            ext.id.as_str(),
            (ext.target.as_str(), edge.call_lines.as_slice()),
        );
    }
    out
}

/// Diffs external calls between head and base and appends them to `out`.
fn push_diffed_external_calls(
    head_exts: &BTreeMap<&str, (&str, &[u32])>,
    base_exts: &BTreeMap<&str, (&str, &[u32])>,
    out: &mut Vec<ReviewInternalCall>,
) {
    for (&ext_id, &(target_name, h_lines)) in head_exts {
        let (status, b_lines) = base_exts
            .get(ext_id)
            .map_or(("added", &[][..]), |&(_, lines)| ("preserved", lines));
        let count = h_lines.len().max(1);
        for idx in 0..count {
            out.push(ReviewInternalCall {
                line: h_lines.get(idx).copied(),
                old_line: b_lines.get(idx).copied(),
                target_id: Some(ext_id.to_owned()),
                target_name: target_name.to_owned(),
                dispatch: "external".to_owned(),
                status: status.to_owned(),
                confidence: "certain".to_owned(),
                reason: None,
            });
        }
    }
    for (&ext_id, &(target_name, b_lines)) in base_exts {
        if head_exts.contains_key(ext_id) {
            continue;
        }
        let count = b_lines.len().max(1);
        for idx in 0..count {
            out.push(ReviewInternalCall {
                line: None,
                old_line: b_lines.get(idx).copied(),
                target_id: Some(ext_id.to_owned()),
                target_name: target_name.to_owned(),
                dispatch: "external".to_owned(),
                status: "removed".to_owned(),
                confidence: "certain".to_owned(),
                reason: None,
            });
        }
    }
}

/// Diffs unresolved internal calls between head and base and appends them to `out`.
fn push_diffed_unresolved_calls(
    head_unres: &[ReviewUnresolved],
    base_unres: &[ReviewUnresolved],
    out: &mut Vec<ReviewInternalCall>,
) {
    let mut base_by_expr: HashMap<&str, &ReviewUnresolved> =
        HashMap::with_capacity(base_unres.len());
    for item in base_unres {
        let _: Option<&ReviewUnresolved> = base_by_expr.insert(item.expression.as_str(), item);
    }
    let mut seen_head: HashSet<&str> = HashSet::with_capacity(head_unres.len());
    for item in head_unres {
        let _: bool = seen_head.insert(item.expression.as_str());
        let (status, old_line) = base_by_expr
            .get(item.expression.as_str())
            .map_or(("added", None), |b_item| ("preserved", Some(b_item.line)));
        out.push(ReviewInternalCall {
            line: Some(item.line),
            old_line,
            target_id: None,
            target_name: item.expression.clone(),
            dispatch: "unresolved".to_owned(),
            status: status.to_owned(),
            confidence: "possible".to_owned(),
            reason: Some(item.reason.clone()),
        });
    }
    for item in base_unres {
        if seen_head.contains(item.expression.as_str()) {
            continue;
        }
        out.push(ReviewInternalCall {
            line: None,
            old_line: Some(item.line),
            target_id: None,
            target_name: item.expression.clone(),
            dispatch: "unresolved".to_owned(),
            status: "removed".to_owned(),
            confidence: "possible".to_owned(),
            reason: Some(item.reason.clone()),
        });
    }
}

/// Builds `node.internal_fields` for a type node by diffing `hir::TypeDecl` fields/embeds/aliases
/// and `types_dag` `implements`/`embeds` edges.
fn build_internal_fields(
    head_node: Option<&DagNode>,
    base_node: Option<&DagNode>,
    outgoing_diff_edges: &[&ReviewDagEdge],
    display_names: &HashMap<String, String>,
    head_hir: &HirLookupIndex<'_>,
    base_hir: &HirLookupIndex<'_>,
) -> Vec<ReviewMemberDiff> {
    let head_decl = head_node.and_then(|hn| head_hir.find_type_decl(hn));
    let base_decl = base_node.and_then(|bn| base_hir.find_type_decl(bn));

    let head_members = head_decl.map_or_default(extract_decl_members);
    let base_members = base_decl.map_or_default(extract_decl_members);

    let mut out = Vec::new();
    let mut seen_keys: HashSet<(String, String)> = HashSet::new();

    for ((kind, name), (type_name, h_line)) in &head_members {
        let key = (kind.clone(), name.clone());
        let (status, old_line) = if let Some((b_type, b_line)) = base_members.get(&key) {
            if b_type == type_name {
                ("preserved", Some(*b_line))
            } else {
                ("modified", Some(*b_line))
            }
        } else {
            ("added", None)
        };
        let _: bool = seen_keys.insert(key);
        out.push(ReviewMemberDiff {
            name: name.clone(),
            type_name: type_name.clone(),
            kind: kind.clone(),
            line: Some(*h_line),
            old_line,
            status: status.to_owned(),
        });
    }

    for ((kind, name), (type_name, b_line)) in &base_members {
        let key = (kind.clone(), name.clone());
        if !seen_keys.insert(key) {
            continue;
        }
        out.push(ReviewMemberDiff {
            name: name.clone(),
            type_name: type_name.clone(),
            kind: kind.clone(),
            line: None,
            old_line: Some(*b_line),
            status: "removed".to_owned(),
        });
    }

    // Add `implements` (and any edge-only `embeds`/`type_alias`) relationships from types_dag.
    for &edge in outgoing_diff_edges {
        let kind = match edge.dispatch.as_str() {
            "implements" => "implements",
            "embeds" => "embeds",
            "type_alias" => "type_alias",
            _ => continue,
        };
        let target_qname = display_names
            .get(&edge.to)
            .cloned()
            .unwrap_or_else(|| short_symbol(&edge.to));
        let target_short = target_qname
            .rsplit([':', '.'])
            .next()
            .unwrap_or(&target_qname)
            .to_owned();
        if !seen_keys.insert((kind.to_owned(), target_short.clone())) {
            continue;
        }
        out.push(ReviewMemberDiff {
            name: target_short,
            type_name: target_qname,
            kind: kind.to_owned(),
            line: edge.call_lines.first().copied(),
            old_line: edge.old_call_lines.first().copied(),
            status: edge.status.clone(),
        });
    }

    out.sort_by(|left, right| {
        let l_line = left.line.or(left.old_line).unwrap_or(u32::MAX);
        let r_line = right.line.or(right.old_line).unwrap_or(u32::MAX);
        l_line
            .cmp(&r_line)
            .then_with(|| left.name.cmp(&right.name))
            .then_with(|| left.kind.cmp(&right.kind))
    });
    out
}

/// Extracts `(kind, name) -> (type_name, line)` from a [`TypeDecl`].
fn extract_decl_members(decl: &TypeDecl) -> BTreeMap<(String, String), (String, u32)> {
    let mut map = BTreeMap::new();
    for field in &decl.fields {
        let (kind, name) = field.name.as_ref().map_or_else(
            || ("embeds".to_owned(), field.type_name.clone()),
            |fname| ("field".to_owned(), fname.clone()),
        );
        drop(map.insert(
            (kind, name),
            (field.type_name.clone(), field.span.start_line),
        ));
    }
    if let Some(alias_target) = &decl.alias_target {
        drop(map.insert(
            ("type_alias".to_owned(), decl.name.clone()),
            (alias_target.clone(), decl.span.start_line),
        ));
    }
    map
}

/// Formats a concise display signature for a callable or type node from pre-indexed HIR.
fn lookup_node_signature(
    node: &DagNode,
    is_types: bool,
    hir: &HirLookupIndex<'_>,
) -> Option<String> {
    if is_types {
        let decl = hir.find_type_decl(node)?;
        let generics = if decl.type_params.is_empty() {
            String::new()
        } else {
            format!("<{}>", decl.type_params.join(", "))
        };
        let alias_suffix = decl
            .alias_target
            .as_deref()
            .map_or_else(String::new, |target| format!(" = {target}"));
        return Some(format!(
            "{} {}{}{}",
            decl.kind.as_str(),
            decl.name,
            generics,
            alias_suffix
        ));
    }
    let cb = hir.find_callable(node)?;
    let params: Vec<String> = cb
        .params
        .iter()
        .map(|param| match (&param.name, param.type_name.is_empty()) {
            (Some(name), false) => format!("{name}: {}", param.type_name),
            (Some(name), true) => name.clone(),
            (None, false) => param.type_name.clone(),
            (None, true) => "_".to_owned(),
        })
        .collect();
    let ret = match cb.return_types.as_slice() {
        [] => String::new(),
        [single] => format!(" -> {single}"),
        many => format!(" -> ({})", many.join(", ")),
    };
    Some(format!("({}){ret}", params.join(", ")))
}

/// Diffs intra-SCC edges between base and head.
fn diff_intra_scc_edges(base: &Dag, head: &Dag) -> Vec<ReviewDagEdge> {
    let base_map: HashMap<(&str, &str, &'static str), &DagEdge> = base
        .intra_scc_edges
        .iter()
        .map(|edge| {
            (
                (
                    edge.from.as_str(),
                    edge.to.as_str(),
                    dispatch_str(edge.dispatch),
                ),
                edge,
            )
        })
        .collect();
    head.intra_scc_edges
        .iter()
        .map(|edge| {
            let key = (
                edge.from.as_str(),
                edge.to.as_str(),
                dispatch_str(edge.dispatch),
            );
            base_map.get(&key).map_or_else(
                || to_review_edge(edge, "added", Vec::new(), Vec::new()),
                |base_edge| {
                    to_review_edge(edge, "preserved", base_edge.call_lines.clone(), Vec::new())
                },
            )
        })
        .collect()
}

/// Merges deduplicated external boundaries referenced by kept `nodes` from head and base DAGs.
fn merge_referenced_external_boundaries(
    base: &Dag,
    head: &Dag,
    nodes: &[ReviewDagNode],
) -> Vec<ReviewExternal> {
    let mut referenced: HashSet<&str> = HashSet::new();
    for node in nodes {
        for ext in &node.externals {
            let _: bool = referenced.insert(ext.id.as_str());
        }
        for call in &node.internal_calls {
            if call.dispatch == "external"
                && let Some(target_id) = call.target_id.as_deref()
            {
                let _: bool = referenced.insert(target_id);
            }
        }
    }
    if referenced.is_empty() {
        return Vec::new();
    }
    let mut seen: HashSet<&str> = HashSet::with_capacity(referenced.len());
    let mut out = Vec::with_capacity(referenced.len());
    for ext in head
        .external_boundaries
        .iter()
        .chain(&base.external_boundaries)
    {
        if referenced.contains(ext.id.as_str()) && seen.insert(ext.id.as_str()) {
            out.push(to_review_external(ext));
        }
    }
    out
}

/// Returns `true` if any deleted old-side line falls within `bnode`'s span (any member's span
/// for a recursive group), per [`DiffContext::base_touched_ids`].
fn is_base_node_hunk_touched(bnode: &DagNode, ctx: &DiffContext<'_>) -> bool {
    ctx.base_touched_ids.contains(&bnode.id)
}

/// Collects sorted, deduplicated 1-based old-side line numbers of deleted lines keyed by base path.
fn collect_deleted_lines(files: &[ReviewFile]) -> BTreeMap<String, Vec<u32>> {
    let mut out = BTreeMap::new();
    for file in files {
        let mut lines = Vec::new();
        for hunk in &file.hunks {
            for line in &hunk.lines {
                if line.kind == "del"
                    && let Some(old_ln) = line.old_line
                {
                    lines.push(old_ln);
                }
            }
        }
        if !lines.is_empty() {
            lines.sort_unstable();
            lines.dedup();
            let base_path = file.old_path.as_deref().unwrap_or(&file.path);
            drop(out.insert(base_path.to_owned(), lines));
        }
    }
    out
}

/// Reads a single file's contents from a git revision or the working tree on disk.
fn load_source(root: &Path, rev: Option<&str>, rel_path: &str) -> Option<String> {
    if let Some(git_rev) = rev {
        let spec = format!("{git_rev}:{rel_path}");
        let out = Command::new("git")
            .arg("-C")
            .arg(root)
            .args(["show", &spec])
            .output()
            .ok()?;
        if out.status.success() {
            return Some(String::from_utf8_lossy(&out.stdout).into_owned());
        }
        return None;
    }
    fs::read_to_string(root.join(rel_path)).ok()
}

/// Batch-reads multiple file contents from a git revision (via a single `git cat-file --batch`
/// invocation) or from the working tree on disk.
fn load_sources_batch(
    root: &Path,
    rev: Option<&str>,
    rel_paths: &[String],
) -> Vec<(String, String)> {
    if rel_paths.is_empty() {
        return Vec::new();
    }
    let Some(git_rev) = rev else {
        let mut out = Vec::with_capacity(rel_paths.len());
        for rel_path in rel_paths {
            if let Ok(content) = fs::read_to_string(root.join(rel_path)) {
                out.push((rel_path.clone(), content));
            }
        }
        return out;
    };

    if rel_paths.len() == 1 {
        let mut out = Vec::with_capacity(1);
        if let Some(first) = rel_paths.first()
            && let Some(content) = load_source(root, Some(git_rev), first)
        {
            out.push((first.clone(), content));
        }
        return out;
    }

    load_git_sources_batch(root, git_rev, rel_paths)
}

/// Reads many `git_rev:<path>` blobs in a single `git cat-file --batch` subprocess.
fn load_git_sources_batch(
    root: &Path,
    git_rev: &str,
    rel_paths: &[String],
) -> Vec<(String, String)> {
    let mut out = Vec::with_capacity(rel_paths.len());
    let mut batch_paths: Vec<&str> = Vec::with_capacity(rel_paths.len());
    for rel_path in rel_paths {
        if rel_path.contains(['\n', '\r']) {
            if let Some(content) = load_source(root, Some(git_rev), rel_path) {
                out.push((rel_path.clone(), content));
            }
        } else {
            batch_paths.push(rel_path.as_str());
        }
    }
    if batch_paths.is_empty() {
        return out;
    }

    let Ok(mut child) = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["cat-file", "--batch"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
    else {
        return out;
    };

    let Some(child_stdin) = child.stdin.take() else {
        drop(child.wait());
        return out;
    };
    let Some(child_stdout) = child.stdout.take() else {
        drop(child_stdin);
        drop(child.wait());
        return out;
    };

    thread::scope(|scope| {
        let writer_paths = &batch_paths;
        let writer_handle = scope.spawn(move || {
            let mut writer = BufWriter::new(child_stdin);
            for &rel_path in writer_paths {
                if writeln!(writer, "{git_rev}:{rel_path}").is_err() {
                    break;
                }
            }
            drop(writer.flush());
        });

        let mut reader = BufReader::new(child_stdout);
        let mut header = String::new();
        for &rel_path in &batch_paths {
            header.clear();
            let bytes_read = reader.read_line(&mut header).unwrap_or(0);
            if bytes_read == 0 {
                break;
            }
            let trimmed = header.trim_end_matches(['\r', '\n']);
            if trimmed.ends_with(" missing") || trimmed.ends_with(" ambiguous") {
                continue;
            }
            let mut parts = trimmed.split_whitespace();
            let _oid = parts.next();
            let Some(obj_type) = parts.next() else {
                continue;
            };
            let Some(size_str) = parts.next() else {
                continue;
            };
            let Ok(size) = size_str.parse::<usize>() else {
                continue;
            };
            let mut body = vec![0_u8; size];
            if reader.read_exact(&mut body).is_err() {
                break;
            }
            let mut trailing_nl = [0_u8; 1];
            if reader.read_exact(&mut trailing_nl).is_err() {
                break;
            }
            if obj_type == "blob" {
                let text = String::from_utf8(body)
                    .unwrap_or_else(|err| String::from_utf8_lossy(err.as_bytes()).into_owned());
                out.push((rel_path.to_owned(), text));
            }
        }

        drop(writer_handle.join());
    });

    drop(child.wait());
    out
}

/// Splits source text into individual lines without trailing newlines.
fn split_lines(src: &str) -> Vec<String> {
    src.lines().map(str::to_owned).collect()
}

/// Extracts `TypeKind` labels from `source` so Explore mode type badges display `struct`, etc.
fn record_type_kinds(
    rel_path: &str,
    source: &str,
    registry: &Registry,
    out: &mut BTreeMap<(String, String), String>,
) {
    let Some(adapter) = registry.adapter_for(Path::new(rel_path)) else {
        return;
    };
    let Ok(extracted) = adapter.extract(source) else {
        return;
    };
    for ty in extracted.types {
        drop(out.insert((rel_path.to_owned(), ty.name), ty.kind.as_str().to_owned()));
    }
}

/// Converts a full [`Dag`] with no diff slicing for Codebase Explore mode.
fn convert_explore_dag(
    dag: &Dag,
    is_types: bool,
    registry: &Registry,
    head_type_kinds: &BTreeMap<(String, String), String>,
) -> LayerDag {
    let ext_map: HashMap<&str, &ExternalBoundary> = dag
        .external_boundaries
        .iter()
        .map(|ext| (ext.id.as_str(), ext))
        .collect();
    let node_by_id: HashMap<&str, &DagNode> = dag
        .nodes
        .iter()
        .map(|node| (node.id.as_str(), node))
        .collect();
    let indices = DagNodeIndices::build(dag, &ext_map);
    let mut file_meta = FileMetaCache::new(registry);

    let nodes = dag
        .nodes
        .iter()
        .map(|node| {
            let externals = collect_node_externals(&node.id, &indices);
            let unresolved_calls = collect_node_unresolved(node, &indices);
            let mut rnode = to_review_node(
                node,
                is_types,
                None,
                &node_by_id,
                &mut file_meta,
                "unchanged".to_owned(),
                None,
                None,
                externals,
                unresolved_calls,
                None,
                Vec::new(),
                Vec::new(),
            );
            if is_types
                && node.kind != DagNodeKind::RecursiveGroup
                && let Some(kind_label) =
                    head_type_kinds.get(&(node.file.clone(), node.name.clone()))
            {
                rnode.type_kind = Some(kind_label.clone());
            }
            rnode
        })
        .collect();

    let edges = dag
        .edges
        .iter()
        .filter(|edge| !ext_map.contains_key(edge.to.as_str()))
        .map(|edge| to_review_edge(edge, "preserved", Vec::new(), Vec::new()))
        .collect();

    let intra_scc_edges = dag
        .intra_scc_edges
        .iter()
        .map(|edge| to_review_edge(edge, "preserved", Vec::new(), Vec::new()))
        .collect();

    let external_boundaries = dag
        .external_boundaries
        .iter()
        .map(to_review_external)
        .collect();

    LayerDag {
        nodes,
        edges,
        external_boundaries,
        intra_scc_edges,
    }
}

/// Maps one core [`DagNode`] into a serialized [`ReviewDagNode`].
#[expect(
    clippy::too_many_arguments,
    reason = "maps all DagNode metadata and diff annotations into serializable ReviewDagNode"
)]
fn to_review_node(
    node: &DagNode,
    is_types: bool,
    hir: Option<&HirLookupIndex<'_>>,
    node_by_id: &HashMap<&str, &DagNode>,
    file_meta: &mut FileMetaCache<'_>,
    status: String,
    old_file: Option<String>,
    old_span: Option<(u32, u32)>,
    externals: Vec<ReviewExternal>,
    unresolved_calls: Vec<ReviewUnresolved>,
    signature: Option<String>,
    internal_fields: Vec<ReviewMemberDiff>,
    internal_calls: Vec<ReviewInternalCall>,
) -> ReviewDagNode {
    let kind = match node.kind {
        DagNodeKind::RecursiveGroup => "recursive_group",
        DagNodeKind::Declaration => "declaration",
        DagNodeKind::Callable if is_types => "type",
        DagNodeKind::Callable => "callable",
    }
    .to_owned();

    let type_kind = if is_types && node.kind != DagNodeKind::RecursiveGroup {
        hir.and_then(|idx| idx.find_type_decl(node))
            .map(|decl| decl.kind.as_str().to_owned())
            .or_else(|| Some("type".to_owned()))
    } else {
        None
    };

    let (language, is_generated) = file_meta.get_or_classify(&node.file);

    let members = if node.kind == DagNodeKind::RecursiveGroup {
        node.members
            .iter()
            .map(|member_id| {
                let member_node = node_by_id.get(member_id.as_str()).copied();
                // A member's own location comes from the group's `member_spans`.
                let own_span = node.member_spans.iter().find(|span| span.id == *member_id);
                ReviewMember {
                    id: member_id.clone(),
                    name: member_node
                        .map_or_else(|| short_symbol(member_id), |item| item.name.clone()),
                    qualified_name: member_node
                        .map_or_else(|| member_id.clone(), |item| item.qualified_name.clone()),
                    file: own_span.map_or_else(
                        || member_node.map_or_else(|| node.file.clone(), |item| item.file.clone()),
                        |span| span.file.clone(),
                    ),
                    start_line: own_span.map_or_else(
                        || member_node.map_or(node.start_line, |item| item.start_line),
                        |span| span.start_line,
                    ),
                    end_line: own_span.map_or_else(
                        || member_node.map_or(node.end_line, |item| item.end_line),
                        |span| span.end_line,
                    ),
                    changed: node.changed,
                }
            })
            .collect()
    } else {
        Vec::new()
    };

    ReviewDagNode {
        id: node.id.clone(),
        kind,
        type_kind,
        name: node.name.clone(),
        qualified_name: node.qualified_name.clone(),
        file: node.file.clone(),
        old_file,
        language,
        start_line: node.start_line,
        end_line: node.end_line,
        old_start_line: old_span.map(|(start, _)| start),
        old_end_line: old_span.map(|(_, end)| end),
        topo_layer: node.topo_layer,
        is_test: node.is_test,
        is_initializer: node.is_initializer,
        is_generated,
        changed: node.changed,
        moved: status == "moved",
        status,
        members,
        externals,
        unresolved_calls,
        signature,
        internal_fields,
        internal_calls,
        inlay_diffs: Vec::new(),
    }
}

/// Extracts a concise symbol tail from a qualified node ID.
fn short_symbol(id: &str) -> String {
    id.rsplit("::")
        .next()
        .and_then(|part| part.split('#').next())
        .unwrap_or(id)
        .to_owned()
}

/// Collects deduplicated external boundary references originating from `node_id`.
fn collect_node_externals(node_id: &str, indices: &DagNodeIndices<'_>) -> Vec<ReviewExternal> {
    let Some(ext_edges) = indices.ext_edges_by_from.get(node_id) else {
        return Vec::new();
    };
    let mut seen: HashSet<&str> = HashSet::with_capacity(ext_edges.len());
    let mut out = Vec::with_capacity(ext_edges.len());
    for &(ext, _) in ext_edges {
        if seen.insert(ext.id.as_str()) {
            out.push(to_review_external(ext));
        }
    }
    out
}

/// Collects unresolved internal calls whose file and line range fall within `node` via binary search.
fn collect_node_unresolved(node: &DagNode, indices: &DagNodeIndices<'_>) -> Vec<ReviewUnresolved> {
    let Some(file_calls) = indices.unresolved_by_file.get(node.file.as_str()) else {
        return Vec::new();
    };
    let start_idx = file_calls.partition_point(|call| call.line < node.start_line);
    let mut out = Vec::new();
    for call in file_calls.get(start_idx..).unwrap_or(&[]) {
        if call.line > node.end_line {
            break;
        }
        out.push(ReviewUnresolved {
            line: call.line,
            expression: call.expression.clone(),
            reason: call.reason.clone(),
        });
    }
    out
}

/// Converts a core [`DagEdge`] into a [`ReviewDagEdge`].
fn to_review_edge(
    edge: &DagEdge,
    status: &str,
    old_call_lines: Vec<u32>,
    bridge_hops: Vec<String>,
) -> ReviewDagEdge {
    ReviewDagEdge {
        from: edge.from.clone(),
        to: edge.to.clone(),
        dispatch: dispatch_str(edge.dispatch).to_owned(),
        status: status.to_owned(),
        call_lines: edge.call_lines.clone(),
        old_call_lines,
        confidence: if edge.confidence.is_certain() {
            "certain".to_owned()
        } else {
            "possible".to_owned()
        },
        reason: edge.reason.map(|why| reason_str(why).to_owned()),
        from_member: edge.from_member.clone(),
        to_member: edge.to_member.clone(),
        bridge_hops,
    }
}

/// Converts a core [`ExternalBoundary`] into a [`ReviewExternal`].
fn to_review_external(ext: &ExternalBoundary) -> ReviewExternal {
    let kind = match ext.kind {
        ExternalKind::Stdlib => "stdlib",
        ExternalKind::Dependency => "dependency",
        ExternalKind::Interface => "interface",
        ExternalKind::Generated => "generated",
    };
    ReviewExternal {
        id: ext.id.clone(),
        kind: kind.to_owned(),
        origin: ext.origin.clone(),
        target: ext.target.clone(),
    }
}

/// Formats [`DispatchKind`] into a snake-case wire string.
const fn dispatch_str(dispatch: DispatchKind) -> &'static str {
    match dispatch {
        DispatchKind::Direct => "direct",
        DispatchKind::DynamicDispatch => "dynamic_dispatch",
        DispatchKind::NonVirtual => "non_virtual",
        DispatchKind::Override => "override",
        DispatchKind::Bridge => "bridge",
        DispatchKind::StructField => "struct_field",
        DispatchKind::Embeds => "embeds",
        DispatchKind::Implements => "implements",
        DispatchKind::TypeAlias => "type_alias",
        DispatchKind::Generated => "generated",
        DispatchKind::FunctionRef => "function_ref",
    }
}

/// Formats [`PossibleReason`] into a kebab-case wire string.
const fn reason_str(reason: PossibleReason) -> &'static str {
    match reason {
        PossibleReason::AmbiguousOverload => "ambiguous-overload",
        PossibleReason::DispatchNoEvidence => "dispatch-no-evidence",
        PossibleReason::FallbackNameMatch => "fallback-name-match",
        PossibleReason::UnresolvedInclude => "unresolved-include",
        PossibleReason::AlternativeDefinition => "alternative-definition",
        PossibleReason::ReassignableBinding => "reassignable-binding",
        PossibleReason::DecoratorWrapped => "decorator-wrapped",
        PossibleReason::ExternalShadowing => "external-shadowing",
        PossibleReason::UnionMember => "union-member",
        PossibleReason::ExternalPassthrough => "external-passthrough",
    }
}

/// Runs `git -C <root> diff -U3 --no-color <base> <head>` for UI hunks.
pub(crate) fn git_diff_u3(root: &Path, base: &str, head: &str) -> io::Result<String> {
    let output = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["diff", "-U3", "--no-color", base, head])
        .output()?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(io::Error::other(format!("git diff failed: {stderr}")));
    }
    Ok(String::from_utf8_lossy(&output.stdout).into_owned())
}

/// Runs `git -C <root> diff -U3 --no-color HEAD` for uncommitted changes.
pub(crate) fn git_diff_worktree_u3(root: &Path) -> io::Result<String> {
    let output = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["diff", "-U3", "--no-color", "HEAD"])
        .output()?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(io::Error::other(format!("git diff HEAD failed: {stderr}")));
    }
    Ok(String::from_utf8_lossy(&output.stdout).into_owned())
}

/// Maximum file size read on demand for `/api/peek` and `/api/links` (2 MiB).
const MAX_PEEK_FILE_BYTES: u64 = 2 * 1024 * 1024;

/// Maximum ambiguous candidate count for identifier-based type matching in `/api/links`.
const MAX_TYPE_NAME_CANDIDATES: usize = 3;

/// Builds a read-only [`RepoSymbolIndex`] from the full head-revision call and type DAGs
/// without re-parsing any files.
fn build_repo_symbol_index(
    head_calls_dag: &Dag,
    head_types_dag: Option<&Dag>,
    head_hir: Option<&HirLookupIndex<'_>>,
    head_type_kinds: Option<&BTreeMap<(String, String), String>>,
    repo_root: Option<PathBuf>,
    head_ref: Option<String>,
    preloaded_head: Option<&BTreeMap<String, String>>,
) -> RepoSymbolIndex {
    let total_nodes = head_calls_dag
        .nodes
        .len()
        .saturating_add(head_types_dag.map_or(0, |td| td.nodes.len()));
    let mut index = RepoSymbolIndex {
        repo_root,
        head_ref,
        file_contents: preloaded_head.map_or_default(|map| {
            map.iter()
                .map(|(key, val)| (key.clone(), val.clone()))
                .collect()
        }),
        file_text_cache: RwLock::new(HashMap::new()),
        symbols: HashMap::with_capacity(total_nodes),
        links_by_file: HashMap::new(),
        refs_by_target: HashMap::new(),
        types_by_short_name: HashMap::new(),
    };

    index_dag_layer(head_calls_dag, false, head_hir, head_type_kinds, &mut index);
    if let Some(types_dag) = head_types_dag {
        index_dag_layer(types_dag, true, head_hir, head_type_kinds, &mut index);
    }

    #[expect(
        clippy::iter_over_hash_type,
        reason = "sorts and deduplicates each file's link list independently in place"
    )]
    for links in index.links_by_file.values_mut() {
        dedup_and_sort_links(links);
    }
    #[expect(
        clippy::iter_over_hash_type,
        reason = "sorts and deduplicates each target symbol's reference list independently in place"
    )]
    for refs in index.refs_by_target.values_mut() {
        refs.sort_by(|lhs, rhs| {
            lhs.file
                .cmp(&rhs.file)
                .then_with(|| lhs.line.cmp(&rhs.line))
                .then_with(|| lhs.from_id.cmp(&rhs.from_id))
        });
        refs.dedup_by(|lhs, rhs| {
            lhs.file == rhs.file && lhs.line == rhs.line && lhs.from_id == rhs.from_id
        });
    }
    #[expect(
        clippy::iter_over_hash_type,
        reason = "sorts and deduplicates each type name's candidate list independently in place"
    )]
    for ids in index.types_by_short_name.values_mut() {
        ids.sort_unstable();
        ids.dedup();
    }

    index
}

/// Indexes all nodes and edges of one full head-revision [`Dag`] layer into `index`.
#[expect(
    clippy::too_many_lines,
    reason = "single-pass indexing of repo symbols, outgoing file links, and incoming references"
)]
fn index_dag_layer(
    dag: &Dag,
    is_types: bool,
    head_hir: Option<&HirLookupIndex<'_>>,
    head_type_kinds: Option<&BTreeMap<(String, String), String>>,
    index: &mut RepoSymbolIndex,
) {
    let lens = if is_types { "structure" } else { "flow" };
    let ext_ids: HashSet<&str> = dag
        .external_boundaries
        .iter()
        .map(|ext| ext.id.as_str())
        .collect();
    let node_by_id: HashMap<&str, &DagNode> = dag
        .nodes
        .iter()
        .map(|node| (node.id.as_str(), node))
        .collect();
    // Every member of a recursive group, located on its own: the caller of an edge with a
    // `from_member` (and of every intra-group edge) and the target of a `to_member`.
    let member_by_id: HashMap<&str, &DagMember> = dag
        .nodes
        .iter()
        .flat_map(|node| &node.member_spans)
        .map(|member| (member.id.as_str(), member))
        .collect();

    for node in &dag.nodes {
        for member in &node.member_spans {
            if member.file.is_empty() || member.start_line == 0 {
                continue;
            }
            let kind = if is_types {
                "type"
            } else if member.kind == DagNodeKind::Declaration {
                "declaration"
            } else {
                "callable"
            };
            let sym = RepoSymbol {
                id: member.id.clone(),
                name: short_symbol(&member.id),
                qualified_name: member.id.clone(),
                kind: kind.to_owned(),
                lens: lens.to_owned(),
                file: member.file.clone(),
                start_line: member.start_line,
                end_line: member.end_line.max(member.start_line),
            };
            drop(index.symbols.insert(member.id.clone(), sym));
        }
        if node.file.is_empty() || node.start_line == 0 {
            continue;
        }
        let kind = resolve_repo_symbol_kind(node, is_types, head_hir, head_type_kinds);
        let sym = RepoSymbol {
            id: node.id.clone(),
            name: node.name.clone(),
            qualified_name: node.qualified_name.clone(),
            kind,
            lens: lens.to_owned(),
            file: node.file.clone(),
            start_line: node.start_line,
            end_line: node.end_line.max(node.start_line),
        };
        if is_types && node.kind != DagNodeKind::RecursiveGroup && !node.name.is_empty() {
            if let Some(ids) = index.types_by_short_name.get_mut(&node.name) {
                ids.push(node.id.clone());
            } else {
                drop(
                    index
                        .types_by_short_name
                        .insert(node.name.clone(), vec![node.id.clone()]),
                );
            }
        }
        drop(index.symbols.insert(node.id.clone(), sym));
    }

    for edge in dag.edges.iter().chain(&dag.intra_scc_edges) {
        if ext_ids.contains(edge.to.as_str()) {
            continue;
        }
        // The caller as located in the source: the calling member of a recursive group (named by
        // `from_member`, or by `from` itself on an intra-group edge), else the node.
        let from_loc = if let Some(member) = edge
            .from_member
            .as_deref()
            .or(Some(edge.from.as_str()))
            .and_then(|name| member_by_id.get(name))
        {
            (
                member.id.clone(),
                short_symbol(&member.id),
                member.id.clone(),
                member.file.as_str(),
                member.start_line,
            )
        } else if let Some(&from_node) = node_by_id.get(edge.from.as_str()) {
            (
                from_node.id.clone(),
                from_node.name.clone(),
                from_node.qualified_name.clone(),
                from_node.file.as_str(),
                from_node.start_line,
            )
        } else {
            continue;
        };
        let (from_id, from_name, from_qualified_name, from_file, from_start) = from_loc;
        if from_file.is_empty() {
            continue;
        }
        // The callee as located in the source: the called member when `to_member` names one.
        let target_key = edge
            .to_member
            .as_deref()
            .filter(|member| index.symbols.contains_key(*member))
            .unwrap_or(edge.to.as_str())
            .to_owned();
        let Some(target_sym) = index.symbols.get(&target_key).cloned() else {
            continue;
        };

        // Record incoming reference(s) for `GET /api/refs?id=<target_id>`, under the node id and,
        // for a group member, under the member's own id too.
        let dispatch_label = dispatch_str(edge.dispatch);
        let ref_lines: &[u32] = if edge.call_lines.is_empty() {
            slice::from_ref(&from_start)
        } else {
            edge.call_lines.as_slice()
        };
        let mut ref_keys = vec![edge.to.clone()];
        if target_key != edge.to {
            ref_keys.push(target_key);
        }
        for key in ref_keys {
            let target_refs = index.refs_by_target.entry(key).or_default();
            for &ref_line in ref_lines {
                if ref_line == 0 {
                    continue;
                }
                target_refs.push(RepoReference {
                    from_id: from_id.clone(),
                    from_name: from_name.clone(),
                    from_qualified_name: from_qualified_name.clone(),
                    lens: lens.to_owned(),
                    dispatch: dispatch_label.to_owned(),
                    file: from_file.to_owned(),
                    line: ref_line,
                    snippet: String::new(),
                });
            }
        }

        if edge.call_lines.is_empty() {
            continue;
        }
        let token = target_sym.name.as_str();
        if token.is_empty() {
            continue;
        }
        let entry = if let Some(existing) = index.links_by_file.get_mut(from_file) {
            existing
        } else {
            index.links_by_file.entry(from_file.to_owned()).or_default()
        };
        for &line in &edge.call_lines {
            if line == 0 {
                continue;
            }
            entry.push(RepoLineLink {
                line,
                token: token.to_owned(),
                target_id: target_sym.id.clone(),
                lens: target_sym.lens.clone(),
                kind: target_sym.kind.clone(),
                qualified_name: target_sym.qualified_name.clone(),
                file: target_sym.file.clone(),
                start_line: target_sym.start_line,
                end_line: target_sym.end_line,
            });
        }
    }
}

/// Determines the wire `kind` string for one [`RepoSymbol`].
fn resolve_repo_symbol_kind(
    node: &DagNode,
    is_types: bool,
    head_hir: Option<&HirLookupIndex<'_>>,
    head_type_kinds: Option<&BTreeMap<(String, String), String>>,
) -> String {
    if node.kind == DagNodeKind::RecursiveGroup {
        return "recursive_group".to_owned();
    }
    if is_types {
        if let Some(hir) = head_hir
            && let Some(decl) = hir.find_type_decl(node)
        {
            return decl.kind.as_str().to_owned();
        }
        if let Some(kinds) = head_type_kinds
            && let Some(label) = kinds.get(&(node.file.clone(), node.name.clone()))
        {
            return label.clone();
        }
        return "type".to_owned();
    }
    match node.kind {
        DagNodeKind::Declaration => "declaration",
        DagNodeKind::Callable | DagNodeKind::RecursiveGroup => "callable",
    }
    .to_owned()
}

/// Deduplicates and sorts [`RepoLineLink`] entries by `(line, token, target_id)`.
fn dedup_and_sort_links(links: &mut Vec<RepoLineLink>) {
    links.sort_unstable_by(|lhs, rhs| {
        lhs.line
            .cmp(&rhs.line)
            .then_with(|| lhs.token.cmp(&rhs.token))
            .then_with(|| lhs.target_id.cmp(&rhs.target_id))
    });
    links.dedup_by(|lhs, rhs| {
        lhs.line == rhs.line && lhs.token == rhs.token && lhs.target_id == rhs.target_id
    });
}

/// Validates that `rel_path` is a clean relative path that cannot traverse outside the repo root.
fn is_safe_rel_path(rel_path: &str) -> bool {
    if rel_path.is_empty() || rel_path.starts_with('/') || rel_path.contains('\0') {
        return false;
    }
    Path::new(rel_path)
        .components()
        .all(|comp| matches!(comp, Component::Normal(_) | Component::CurDir))
}

/// Extracts unique ASCII identifier tokens (`len >= 2`) from one source line into `out`,
/// skipping strings and comments and reusing `seen` across lines.
fn scan_line_identifiers_into<'line>(
    line: &'line str,
    seen: &mut HashSet<&'line str>,
    out: &mut Vec<&'line str>,
) {
    let bytes = line.as_bytes();
    out.clear();
    seen.clear();
    let mut quote: Option<u8> = None;
    let mut idx = 0_usize;

    while let Some(&byte) = bytes.get(idx) {
        if let Some(active_quote) = quote {
            if byte == b'\\' {
                idx = idx.saturating_add(2);
                continue;
            }
            if byte == active_quote {
                quote = None;
            }
            idx = idx.saturating_add(1);
            continue;
        }
        if byte == b'"' || byte == b'`' {
            quote = Some(byte);
            idx = idx.saturating_add(1);
            continue;
        }
        if byte == b'/' && bytes.get(idx.saturating_add(1)) == Some(&b'/') {
            break;
        }
        if byte == b'#'
            && bytes
                .get(..idx)
                .is_some_and(|prefix| prefix.iter().all(u8::is_ascii_whitespace))
        {
            break;
        }
        if byte.is_ascii_alphabetic() || byte == b'_' {
            let start = idx;
            idx = idx.saturating_add(1);
            while bytes
                .get(idx)
                .is_some_and(|ch| ch.is_ascii_alphanumeric() || *ch == b'_')
            {
                idx = idx.saturating_add(1);
            }
            if idx.saturating_sub(start) >= 2
                && let Some(ident) = line.get(start..idx)
                && seen.insert(ident)
            {
                out.push(ident);
            }
            continue;
        }
        idx = idx.saturating_add(1);
    }
}

impl RepoSymbolIndex {
    /// Reads head-revision text for `rel_path` from cache, `git show`, or safely within `repo_root`,
    /// caching on-demand reads in `file_text_cache` to avoid repeated subprocess/disk I/O.
    pub(crate) fn read_file_text_arc(&self, rel_path: &str) -> Option<Arc<str>> {
        if let Some(cached) = self.file_contents.get(rel_path) {
            return Some(Arc::from(cached.as_str()));
        }
        if !is_safe_rel_path(rel_path) {
            return None;
        }
        if let Ok(cache) = self.file_text_cache.read()
            && let Some(entry) = cache.get(rel_path)
        {
            return entry.as_ref().map(Arc::clone);
        }
        let loaded = self.load_file_text_uncached(rel_path).map(Arc::<str>::from);
        if let Ok(mut cache) = self.file_text_cache.write() {
            drop(cache.insert(rel_path.to_owned(), loaded.as_ref().map(Arc::clone)));
        }
        loaded
    }

    /// Reads head-revision text for `rel_path` from cache, `git show`, or safely within `repo_root`.
    #[cfg_attr(not(test), expect(dead_code, reason = "used by unit tests"))]
    pub(crate) fn read_file_text(&self, rel_path: &str) -> Option<String> {
        self.read_file_text_arc(rel_path)
            .map(|text| text.as_ref().to_owned())
    }

    /// Uncached loader for `rel_path` via `git show` or canonicalized local filesystem read.
    fn load_file_text_uncached(&self, rel_path: &str) -> Option<String> {
        let root = self.repo_root.as_deref()?;
        if let Some(rev) = self.head_ref.as_deref() {
            let spec = format!("{rev}:{rel_path}");
            let out = Command::new("git")
                .arg("-C")
                .arg(root)
                .args(["show", &spec])
                .output()
                .ok()?;
            if !out.status.success() {
                return None;
            }
            let max_bytes = usize::try_from(MAX_PEEK_FILE_BYTES).ok()?;
            if out.stdout.len() > max_bytes {
                return None;
            }
            return Some(String::from_utf8_lossy(&out.stdout).into_owned());
        }
        let canon_root = fs::canonicalize(root).ok()?;
        let canon_file = fs::canonicalize(root.join(rel_path)).ok()?;
        if !canon_file.starts_with(&canon_root) {
            return None;
        }
        let meta = fs::metadata(&canon_file).ok()?;
        if meta.len() > MAX_PEEK_FILE_BYTES {
            return None;
        }
        fs::read_to_string(&canon_file).ok()
    }

    /// Returns all deduplicated clickable call & type links for `rel_path`.
    pub(crate) fn links_for_file(&self, rel_path: &str) -> LinksResponse {
        let mut links = self
            .links_by_file
            .get(rel_path)
            .cloned()
            .unwrap_or_default();
        let mut seen: HashSet<(u32, String, String)> = HashSet::with_capacity(links.len());
        let mut edge_type_targets: HashSet<String> = HashSet::new();
        for link in &links {
            let _: bool = seen.insert((link.line, link.token.clone(), link.target_id.clone()));
            if link.lens == "structure" {
                let _: bool = edge_type_targets.insert(link.target_id.clone());
            }
        }

        if !self.types_by_short_name.is_empty()
            && let Some(source) = self.read_file_text_arc(rel_path)
        {
            let mut line_seen: HashSet<&str> = HashSet::new();
            let mut line_idents: Vec<&str> = Vec::new();
            for (idx, line_text) in source.lines().enumerate() {
                let Ok(line_no) = u32::try_from(idx.saturating_add(1)) else {
                    continue;
                };
                scan_line_identifiers_into(line_text, &mut line_seen, &mut line_idents);
                for &ident in &line_idents {
                    let Some(candidate_ids) = self.types_by_short_name.get(ident) else {
                        continue;
                    };
                    let chosen = self.select_type_candidates(
                        rel_path,
                        line_no,
                        candidate_ids,
                        &edge_type_targets,
                    );
                    for sym in chosen {
                        if seen.insert((line_no, ident.to_owned(), sym.id.clone())) {
                            links.push(RepoLineLink {
                                line: line_no,
                                token: ident.to_owned(),
                                target_id: sym.id.clone(),
                                lens: "structure".to_owned(),
                                kind: sym.kind.clone(),
                                qualified_name: sym.qualified_name.clone(),
                                file: sym.file.clone(),
                                start_line: sym.start_line,
                                end_line: sym.end_line,
                            });
                        }
                    }
                }
            }
        }

        dedup_and_sort_links(&mut links);
        LinksResponse {
            file: rel_path.to_owned(),
            links,
        }
    }

    /// Selects the most relevant type symbols for an identifier on `(rel_path, line_no)`.
    fn select_type_candidates<'idx>(
        &'idx self,
        rel_path: &str,
        line_no: u32,
        candidate_ids: &[String],
        edge_type_targets: &HashSet<String>,
    ) -> Vec<&'idx RepoSymbol> {
        let mut same_file = Vec::new();
        let mut edge_referenced = Vec::new();
        let mut others = Vec::new();

        for id in candidate_ids {
            let Some(sym) = self.symbols.get(id) else {
                continue;
            };
            // Avoid underlining a type name on its own declaration line.
            if sym.file == rel_path && sym.start_line == line_no {
                continue;
            }
            if sym.file == rel_path {
                same_file.push(sym);
            } else if edge_type_targets.contains(id) {
                edge_referenced.push(sym);
            } else {
                others.push(sym);
            }
        }

        if !same_file.is_empty() {
            return same_file;
        }
        if !edge_referenced.is_empty() {
            return edge_referenced;
        }
        if others.len() <= MAX_TYPE_NAME_CANDIDATES {
            return others;
        }
        Vec::new()
    }

    /// Slices the source lines `[start_line..=end_line]` for `symbol_id`.
    pub(crate) fn peek_symbol(&self, symbol_id: &str) -> Option<PeekResponse> {
        let sym = self.symbols.get(symbol_id)?;
        let source = self.read_file_text_arc(&sym.file)?;
        let start_idx = usize::try_from(sym.start_line.saturating_sub(1)).ok()?;
        let end_line = sym.end_line.max(sym.start_line);
        let count =
            usize::try_from(end_line.saturating_sub(sym.start_line).saturating_add(1)).ok()?;

        let mut lines = Vec::with_capacity(count);
        for (offset, text) in source.lines().skip(start_idx).take(count).enumerate() {
            let ln = sym
                .start_line
                .saturating_add(u32::try_from(offset).unwrap_or(0));
            lines.push(DiffLine {
                kind: "context".to_owned(),
                old_line: Some(ln),
                new_line: Some(ln),
                text: text.to_owned(),
            });
        }

        Some(PeekResponse {
            node: PeekNode {
                id: sym.id.clone(),
                name: sym.name.clone(),
                qualified_name: sym.qualified_name.clone(),
                kind: sym.kind.clone(),
                file: sym.file.clone(),
                start_line: sym.start_line,
                end_line: sym.end_line,
                status: "unchanged".to_owned(),
                changed: false,
            },
            lens: sym.lens.clone(),
            lines,
        })
    }

    /// Returns incoming references across the repository for `symbol_id`, populating a trimmed
    /// source-line snippet for each reference site on demand.
    pub(crate) fn peek_references(&self, symbol_id: &str) -> Option<RefsResponse> {
        let sym = self.symbols.get(symbol_id)?;
        let raw_refs = self
            .refs_by_target
            .get(symbol_id)
            .map_or(&[][..], Vec::as_slice);
        let total = raw_refs.len();
        let max_refs: usize = 200;
        let mut references = Vec::with_capacity(total.min(max_refs));
        let mut file_cache: HashMap<&str, Option<Arc<str>>> = HashMap::new();

        for item in raw_refs.iter().take(max_refs) {
            let source_opt = file_cache
                .entry(item.file.as_str())
                .or_insert_with(|| self.read_file_text_arc(&item.file));
            let snippet = source_opt
                .as_deref()
                .and_then(|src| {
                    let idx = usize::try_from(item.line.saturating_sub(1)).ok()?;
                    src.lines().nth(idx)
                })
                .map_or_else(String::new, |line_text| line_text.trim().to_owned());
            references.push(RepoReference {
                from_id: item.from_id.clone(),
                from_name: item.from_name.clone(),
                from_qualified_name: item.from_qualified_name.clone(),
                lens: item.lens.clone(),
                dispatch: item.dispatch.clone(),
                file: item.file.clone(),
                line: item.line,
                snippet,
            });
        }

        Some(RefsResponse {
            target_id: sym.id.clone(),
            target_name: sym.name.clone(),
            total,
            references,
        })
    }
}

/// Helper re-export to verify patch line parsing works consistently.
#[expect(dead_code, reason = "used in unit test consistency check")]
pub(crate) fn parse_patch_lines(patch: &str) -> BTreeMap<String, Vec<u32>> {
    core_diff::parse_unified_patch(patch)
}

#[cfg(test)]
mod tests {
    use alloc::collections::BTreeMap;
    use std::env;
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::process::{self, Command};

    use uhdiff_cpp::CppAdapter;
    use uhdiff_go::GoAdapter;
    use uhdiff_hir::language::Registry;
    use uhdiff_java::JavaAdapter;
    use uhdiff_python::PythonAdapter;
    use uhdiff_rust::RustAdapter;
    use uhdiff_starlark::StarlarkAdapter;
    use uhdiff_swift::SwiftAdapter;
    use uhdiff_ts::TsAdapter;
    use uhdiff_zig::ZigAdapter;

    use super::{
        BoundaryMode, DagOptions, LayerDag, build_diff_layers, build_repo_symbol_index,
        git_diff_u3, pipeline,
    };
    use crate::patch;

    fn test_registry() -> Registry {
        let mut registry = Registry::new();
        registry.register(RustAdapter::default());
        registry.register(GoAdapter::default());
        registry.register(JavaAdapter::default());
        registry.register(CppAdapter::default());
        registry.register(PythonAdapter::default());
        registry.register(StarlarkAdapter::default());
        registry.register(SwiftAdapter::default());
        registry.register(TsAdapter::default());
        registry.register(ZigAdapter::default());
        registry
    }

    fn run_git(repo: &Path, args: &[&str]) {
        let out = Command::new("git")
            .arg("-C")
            .arg(repo)
            .args(args)
            .env("GIT_AUTHOR_NAME", "Tester")
            .env("GIT_AUTHOR_EMAIL", "tester@example.com")
            .env("GIT_COMMITTER_NAME", "Tester")
            .env("GIT_COMMITTER_EMAIL", "tester@example.com")
            .output()
            .expect("spawn git");
        assert!(
            out.status.success(),
            "git {} failed: {}",
            args.join(" "),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    fn write_file(repo: &Path, rel: &str, content: &str) {
        let full = repo.join(rel);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).expect("create parent dirs");
        }
        fs::write(full, content).expect("write fixture file");
    }

    fn make_temp_repo(tag: &str) -> PathBuf {
        let repo = env::temp_dir().join(format!("uhdiff_p1_test_{tag}_{}", process::id()));
        drop(fs::remove_dir_all(&repo));
        fs::create_dir_all(&repo).expect("create repo dir");
        run_git(&repo, &["init", "-b", "main"]);
        repo
    }

    fn setup_dual_diff_repo(tag: &str) -> PathBuf {
        let repo = make_temp_repo(tag);
        write_file(
            &repo,
            "src/lib.rs",
            "\
pub struct Engine {
    pub val: i32,
    pub obsolete: String,
}

pub fn leaf_e(x: i32) -> i32 {
    x + 1
}

pub fn mid_c(x: i32) -> i32 {
    leaf_e(x)
}

pub fn mid_b(x: i32) -> i32 {
    mid_c(x)
}

pub fn keep_helper(x: i32) -> i32 {
    x * 2
}

pub fn old_helper(x: i32) -> i32 {
    x - 1
}

pub fn entry(x: i32) -> i32 {
    keep_helper(x) + old_helper(x) + mid_b(x)
}
",
        );
        run_git(&repo, &["add", "."]);
        run_git(&repo, &["commit", "-m", "base"]);

        write_file(
            &repo,
            "src/lib.rs",
            "\
pub struct Engine {
    pub val: i64,
    pub enabled: bool,
}

pub fn leaf_e(x: i32) -> i32 {
    x + 10
}

pub fn mid_c(x: i32) -> i32 {
    leaf_e(x)
}

pub fn mid_b(x: i32) -> i32 {
    mid_c(x)
}

pub fn keep_helper(x: i32) -> i32 {
    x * 2
}

pub fn new_helper(x: i32) -> i32 {
    x + 5
}

pub fn entry(x: i32) -> i32 {
    keep_helper(x) + new_helper(x) + mid_b(x)
}
",
        );
        run_git(&repo, &["add", "."]);
        run_git(&repo, &["commit", "-m", "head"]);
        repo
    }

    #[test]
    fn dual_graph_diff_edges_bridges_removed_callers_and_internals() {
        let repo = setup_dual_diff_repo("dual_full");
        let registry = test_registry();

        let patch_text = git_diff_u3(&repo, "HEAD~1", "HEAD").expect("git diff");
        let mut files = patch::parse_unified_diff(&patch_text, &registry);
        let out = build_diff_layers(
            &repo,
            &registry,
            &patch_text,
            &mut files,
            Some("HEAD"),
            Some("HEAD~1"),
            None,
            None,
        )
        .expect("build_diff_layers");

        let fn_dag = &out.functions_dag;
        let entry_node = fn_dag
            .nodes
            .iter()
            .find(|node| node.name == "entry")
            .expect("entry node");
        let keep_node = fn_dag
            .nodes
            .iter()
            .find(|node| node.name == "keep_helper")
            .expect("keep_helper node");
        let new_node = fn_dag
            .nodes
            .iter()
            .find(|node| node.name == "new_helper")
            .expect("new_helper node");
        let old_node = fn_dag
            .nodes
            .iter()
            .find(|node| node.name == "old_helper")
            .expect("old_helper removed node");
        let leaf_node = fn_dag
            .nodes
            .iter()
            .find(|node| node.name == "leaf_e")
            .expect("leaf_e node");

        assert_eq!(entry_node.status, "modified");
        assert_eq!(new_node.status, "added");
        assert_eq!(old_node.status, "removed");
        assert!(old_node.old_start_line.is_some());
        assert_eq!(leaf_node.status, "modified");
        assert!(entry_node.signature.is_some());

        let added_edge = fn_dag
            .edges
            .iter()
            .find(|edge| edge.from == entry_node.id && edge.to == new_node.id)
            .expect("entry -> new_helper edge");
        assert_eq!(added_edge.status, "added");
        assert_eq!(added_edge.dispatch, "direct");

        let preserved_edge = fn_dag
            .edges
            .iter()
            .find(|edge| edge.from == entry_node.id && edge.to == keep_node.id)
            .expect("entry -> keep_helper edge");
        assert_eq!(preserved_edge.status, "preserved");

        let removed_edge = fn_dag
            .edges
            .iter()
            .find(|edge| edge.from == entry_node.id && edge.to == old_node.id)
            .expect("entry -> old_helper removed edge");
        assert_eq!(removed_edge.status, "removed");
        assert_eq!(removed_edge.dispatch, "direct");
        assert_ne!(removed_edge.old_call_lines, Vec::<u32>::new());

        let bridge_edge = fn_dag
            .edges
            .iter()
            .find(|edge| {
                edge.from == entry_node.id && edge.to == leaf_node.id && edge.dispatch == "bridge"
            })
            .expect("collapsed bridge entry -> [mid_b, mid_c] -> leaf_e");
        assert_eq!(bridge_edge.bridge_hops.len(), 2);
        assert_eq!(bridge_edge.status, "preserved");

        assert!(
            entry_node
                .internal_calls
                .iter()
                .any(|call| call.target_name.contains("new_helper") && call.status == "added")
        );
        assert!(
            entry_node
                .internal_calls
                .iter()
                .any(|call| call.target_name.contains("old_helper") && call.status == "removed")
        );
        assert!(
            entry_node
                .internal_calls
                .iter()
                .any(|call| call.target_name.contains("keep_helper") && call.status == "preserved")
        );

        assert_engine_internal_fields(&out.types_dag);
        assert!(out.base_source_cache.contains_key("src/lib.rs"));

        drop(fs::remove_dir_all(&repo));
    }

    fn assert_engine_internal_fields(types_dag: &LayerDag) {
        let engine_node = types_dag
            .nodes
            .iter()
            .find(|node| node.name == "Engine")
            .expect("Engine type node");
        assert!(
            engine_node
                .internal_fields
                .iter()
                .any(|fld| fld.name == "val" && fld.status == "modified" && fld.type_name == "i64")
        );
        assert!(
            engine_node
                .internal_fields
                .iter()
                .any(|fld| fld.name == "enabled" && fld.status == "added")
        );
        assert!(
            engine_node
                .internal_fields
                .iter()
                .any(|fld| fld.name == "obsolete" && fld.status == "removed")
        );
    }

    #[test]
    fn preloaded_pr_bundle_and_patch_only_fallback_work() {
        let dir = env::temp_dir().join(format!("uhdiff_p1_preloaded_{}", process::id()));
        drop(fs::remove_dir_all(&dir));
        fs::create_dir_all(&dir).expect("create temp dir");
        let registry = test_registry();

        let base_src = "\
package svc

type Store interface {
    Get(id string) int
}

type OldStore struct{}

func (OldStore) Get(id string) int { return 1 }

func Run(s Store) int {
    return OldStore{}.Get(\"a\")
}
";
        let head_src = "\
package svc

type Store interface {
    Get(id string) int
}

type NewStore struct{}

func (NewStore) Get(id string) int { return 2 }

func Run(s Store) int {
    return NewStore{}.Get(\"b\")
}
";
        let patch_text = "\
--- a/svc/store.go
+++ b/svc/store.go
@@ -5,7 +5,7 @@ type Store interface {
     Get(id string) int
 }
 
-type OldStore struct{}
+type NewStore struct{}
 
-func (OldStore) Get(id string) int { return 1 }
+func (NewStore) Get(id string) int { return 2 }
 
 func Run(s Store) int {
-    return OldStore{}.Get(\"a\")
+    return NewStore{}.Get(\"b\")
 }
";
        let mut base_map = BTreeMap::new();
        drop(base_map.insert("svc/store.go".to_owned(), base_src.to_owned()));
        let mut head_map = BTreeMap::new();
        drop(head_map.insert("svc/store.go".to_owned(), head_src.to_owned()));

        let mut files = patch::parse_unified_diff(patch_text, &registry);
        let pr_out = build_diff_layers(
            &dir,
            &registry,
            patch_text,
            &mut files,
            None,
            None,
            Some(&base_map),
            Some(&head_map),
        )
        .expect("preloaded PR dual diff");

        assert!(
            pr_out
                .functions_dag
                .nodes
                .iter()
                .any(|node| node.qualified_name.contains("OldStore") && node.status == "removed")
        );
        assert!(
            pr_out
                .functions_dag
                .nodes
                .iter()
                .any(|node| node.qualified_name.contains("NewStore") && node.status == "added")
        );
        assert!(pr_out.types_dag.nodes.iter().any(|node| {
            node.name == "NewStore"
                && node
                    .internal_fields
                    .iter()
                    .any(|fld| fld.kind == "implements" && fld.name == "Store")
        }));

        // Also test raw patch-only fallback (no git repo, no base_rev, no preloaded maps).
        write_file(&dir, "svc/store.go", head_src);
        let mut fallback_files = patch::parse_unified_diff(patch_text, &registry);
        let fallback_out = build_diff_layers(
            &dir,
            &registry,
            patch_text,
            &mut fallback_files,
            None,
            None,
            None,
            None,
        )
        .expect("raw patch fallback");
        assert!(
            fallback_out
                .functions_dag
                .nodes
                .iter()
                .any(|node| node.name == "Run" && node.changed)
        );

        drop(fs::remove_dir_all(&dir));
    }

    /// Writes the PIPE-3 fixture into `repo` and indexes it: `omega` (`a_first.py` L4-7) and
    /// `zeta` (`z_second.py` L12-14) call each other, so they form one recursive group spread
    /// over two files; `zeta` calls `leaf` at `z_second.py:13` and `caller` calls `zeta` at
    /// `z_second.py:18`.
    fn index_cross_file_recursive_group(repo: &Path) -> super::RepoSymbolIndex {
        write_file(
            repo,
            "a_first.py",
            "from z_second import zeta\n\n\ndef omega(n):\n    if n:\n        return zeta(n - 1)\n    return 0\n",
        );
        write_file(
            repo,
            "z_second.py",
            "from a_first import omega\n\n\ndef pad1():\n    return 0\n\n\ndef leaf(x):\n    return x\n\n\ndef zeta(n):\n    leaf(n)\n    return omega(n)\n\n\ndef caller():\n    return zeta(3)\n",
        );
        let mut registry = Registry::new();
        registry.register(PythonAdapter::default());
        let mut opts = DagOptions::new(false);
        opts.boundaries = BoundaryMode::All;
        let dag = pipeline::build_dag(repo, &registry, &opts).expect("build dag");
        assert!(
            dag.nodes.iter().any(|node| node.member_spans.len() == 2),
            "expected omega and zeta in one recursive group: {:?}",
            dag.nodes.iter().map(|node| &node.id).collect::<Vec<_>>()
        );
        build_repo_symbol_index(&dag, None, None, None, Some(repo.to_path_buf()), None, None)
    }

    /// PIPE-3: members of a recursive group spread over two files are each indexed with their
    /// own file and lines; calls into, out of and between members link and reference the member
    /// that makes or receives the call, never the group's representative file.
    #[test]
    fn repo_symbol_index_locates_recursive_group_members_in_their_own_files() {
        let repo = env::temp_dir().join(format!("uhdiff_review_scc_members_{}", process::id()));
        drop(fs::remove_dir_all(&repo));
        let index = index_cross_file_recursive_group(&repo);

        // Each member is a symbol of its own, at its own file and lines.
        let omega = index
            .peek_symbol("a_first.py::omega")
            .expect("omega symbol");
        assert_eq!(
            (
                omega.node.file.as_str(),
                omega.node.start_line,
                omega.node.end_line
            ),
            ("a_first.py", 4, 7)
        );
        let zeta = index.peek_symbol("z_second.py::zeta").expect("zeta symbol");
        assert_eq!(
            (
                zeta.node.file.as_str(),
                zeta.node.start_line,
                zeta.node.end_line
            ),
            ("z_second.py", 12, 14)
        );
        assert!(zeta.lines.iter().any(|line| line.text.contains("leaf(n)")));

        let link_at = |file: &str, line: u32, token: &str| {
            index
                .links_for_file(file)
                .links
                .into_iter()
                .find(|link| link.line == line && link.token == token)
                .unwrap_or_else(|| panic!("no `{token}` link at {file}:{line}"))
        };
        // Into the group: `caller` -> `zeta` targets zeta itself, not the group representative.
        let into = link_at("z_second.py", 18, "zeta");
        assert_eq!(
            (into.file.as_str(), into.start_line, into.end_line),
            ("z_second.py", 12, 14)
        );
        // Out of the group, from the member in the other file: `zeta` -> `leaf`.
        let out = link_at("z_second.py", 13, "leaf");
        assert_eq!(out.file, "z_second.py");
        // Between members, in both directions, each to the right member.
        let to_omega = link_at("z_second.py", 14, "omega");
        assert_eq!(
            (
                to_omega.target_id.as_str(),
                to_omega.file.as_str(),
                to_omega.start_line
            ),
            ("a_first.py::omega", "a_first.py", 4)
        );
        let to_zeta = link_at("a_first.py", 6, "zeta");
        assert_eq!(
            (
                to_zeta.target_id.as_str(),
                to_zeta.file.as_str(),
                to_zeta.start_line
            ),
            ("z_second.py::zeta", "z_second.py", 12)
        );
        // No link of a_first.py lies past its last line (a call of z_second.py misfiled).
        let first_links = index.links_for_file("a_first.py").links;
        assert!(
            first_links.iter().all(|link| link.line <= 7),
            "{first_links:?}"
        );

        // References: each recorded in the calling member's file at the call line.
        let refs_of = |id: &str| {
            let mut sites: Vec<(String, u32)> = index
                .peek_references(id)
                .unwrap_or_else(|| panic!("no symbol `{id}`"))
                .references
                .into_iter()
                .map(|reference| (reference.file, reference.line))
                .collect();
            sites.sort();
            sites
        };
        assert_eq!(
            refs_of("z_second.py::leaf"),
            vec![("z_second.py".to_owned(), 13)]
        );
        assert_eq!(
            refs_of("z_second.py::zeta"),
            vec![("a_first.py".to_owned(), 6), ("z_second.py".to_owned(), 18)]
        );
        assert_eq!(
            refs_of("a_first.py::omega"),
            vec![("z_second.py".to_owned(), 14)]
        );

        drop(fs::remove_dir_all(&repo));
    }

    #[test]
    fn repo_symbol_index_links_unchanged_callables_and_types_and_slices_lines() {
        let repo = make_temp_repo("symbol_index");
        write_file(
            &repo,
            "src/types.rs",
            "\
pub struct Metrics {
    pub hits: u64,
}

pub fn record_hit(metrics: &Metrics) -> u64 {
    metrics.hits + 1
}
",
        );
        write_file(
            &repo,
            "src/app.rs",
            "\
use crate::types::{Metrics, record_hit};

pub fn run(metrics: &Metrics) -> u64 {
    record_hit(metrics)
}
",
        );
        run_git(&repo, &["add", "."]);
        run_git(&repo, &["commit", "-m", "base"]);

        write_file(
            &repo,
            "src/app.rs",
            "\
use crate::types::{Metrics, record_hit};

pub fn run(metrics: &Metrics) -> u64 {
    record_hit(metrics) + 1
}
",
        );
        run_git(&repo, &["add", "."]);
        run_git(&repo, &["commit", "-m", "head"]);

        let registry = test_registry();
        let patch_text = git_diff_u3(&repo, "HEAD~1", "HEAD").expect("git diff");
        let mut files = patch::parse_unified_diff(&patch_text, &registry);
        let out = build_diff_layers(
            &repo,
            &registry,
            &patch_text,
            &mut files,
            Some("HEAD"),
            Some("HEAD~1"),
            None,
            None,
        )
        .expect("build_diff_layers");

        let links_resp = out.symbol_index.links_for_file("src/app.rs");
        assert_eq!(links_resp.file, "src/app.rs");

        // Unchanged callable `record_hit` is linked on line 4 of src/app.rs.
        let call_link = links_resp
            .links
            .iter()
            .find(|link| link.token == "record_hit" && link.lens == "flow")
            .expect("expected call link for unchanged record_hit");
        assert_eq!(call_link.line, 4);
        assert_eq!(call_link.file, "src/types.rs");

        // Unchanged struct `Metrics` is linked on line 3 of src/app.rs via type identifier matching.
        let type_link = links_resp
            .links
            .iter()
            .find(|link| link.token == "Metrics" && link.lens == "structure" && link.line == 3)
            .expect("expected type link for unchanged Metrics on line 3");
        assert_eq!(type_link.file, "src/types.rs");
        assert!(matches!(type_link.kind.as_str(), "type" | "struct"));

        // On-demand peek slices the exact lines of `record_hit`.
        let peek_fn = out
            .symbol_index
            .peek_symbol(&call_link.target_id)
            .expect("peek record_hit");
        assert_eq!(peek_fn.lens, "flow");
        assert_eq!(peek_fn.node.name, "record_hit");
        assert_eq!(peek_fn.node.status, "unchanged");
        assert!(!peek_fn.node.changed);
        assert!(
            peek_fn
                .lines
                .iter()
                .any(|ln| ln.text.contains("metrics.hits + 1"))
        );

        // On-demand peek slices the exact lines of `Metrics`.
        let peek_ty = out
            .symbol_index
            .peek_symbol(&type_link.target_id)
            .expect("peek Metrics");
        assert_eq!(peek_ty.lens, "structure");
        assert_eq!(peek_ty.node.name, "Metrics");
        assert!(
            peek_ty
                .lines
                .iter()
                .any(|ln| ln.text.contains("pub hits: u64"))
        );

        // Path traversal is rejected.
        assert!(out.symbol_index.read_file_text("../Cargo.toml").is_none());

        drop(fs::remove_dir_all(&repo));
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "verifies Java and Rust reordered-symbol classification and span preservation"
    )]
    fn reordered_java_and_rust_methods_classify_as_moved_and_preserve_edited_spans() {
        let repo = make_temp_repo("reordered_methods");
        write_file(
            &repo,
            "src/Service.java",
            "\
package demo;

public class Service {
    public int runTask(int x) {
        checkInput(x);
        int base = sumItems(x);
        writeLog(base);
        return base;
    }

    private void checkInput(int x) {
        if (x < 0) {
            throw new IllegalArgumentException();
        }
    }

    private int sumItems(int x) {
        return applyCap(x * 2);
    }

    private int applyCap(int val) {
        return Math.min(val, 50);
    }

    private void writeLog(int val) {
        System.out.println(val);
    }
}
",
        );
        write_file(
            &repo,
            "src/calc.rs",
            "\
pub fn caller(x: i32) -> i32 {
    helper_a(x) + helper_b(x)
}

pub fn helper_a(x: i32) -> i32 {
    x + 1
}

pub fn helper_b(x: i32) -> i32 {
    x * 2
}
",
        );
        run_git(&repo, &["add", "."]);
        run_git(&repo, &["commit", "-m", "base"]);

        write_file(
            &repo,
            "src/Service.java",
            "\
package demo;

public class Service {
    private void writeLog(int val) {
        System.out.println(val);
    }

    private int applyCap(int val) {
        return Math.min(val, 40);
    }

    private int sumItems(int x) {
        return applyCap(x * 2);
    }

    private void checkInput(int x) {
        if (x < 0) {
            throw new IllegalArgumentException();
        }
    }

    public int runTask(int x) {
        checkInput(x);
        int base = sumItems(x);
        writeLog(base);
        return base;
    }
}
",
        );
        write_file(
            &repo,
            "src/calc.rs",
            "\
pub fn caller(x: i32) -> i32 {
    helper_a(x) + helper_b(x)
}

pub fn helper_b(x: i32) -> i32 {
    x * 2
}

pub fn helper_a(x: i32) -> i32 {
    x + 1
}
",
        );
        run_git(&repo, &["add", "."]);
        run_git(&repo, &["commit", "-m", "reorder"]);

        let registry = test_registry();
        let patch_text = git_diff_u3(&repo, "HEAD~1", "HEAD").expect("git diff");
        let mut files = patch::parse_unified_diff(&patch_text, &registry);
        let out = build_diff_layers(
            &repo,
            &registry,
            &patch_text,
            &mut files,
            Some("HEAD"),
            Some("HEAD~1"),
            None,
            None,
        )
        .expect("build_diff_layers");

        let find_fn = |name: &str| {
            out.functions_dag
                .nodes
                .iter()
                .find(|node| node.name == name)
                .unwrap_or_else(|| panic!("missing function node {name}"))
        };

        // Purely reordered Java methods become "moved" with changed == false and preserved old spans.
        for moved_name in ["runTask", "checkInput", "writeLog"] {
            let node = find_fn(moved_name);
            assert_eq!(node.status, "moved", "{moved_name} should be moved");
            assert!(!node.changed, "{moved_name} should have changed == false");
            assert!(node.old_file.is_none());
            assert!(node.old_start_line.is_some());
            assert_ne!(node.old_start_line, Some(node.start_line));
        }

        // Reordered + 1-line edited Java method stays "modified" with accurate old span.
        let apply_cap = find_fn("applyCap");
        assert_eq!(apply_cap.status, "modified");
        assert!(apply_cap.changed);
        assert_eq!(apply_cap.old_start_line, Some(21));
        assert_eq!(apply_cap.old_end_line, Some(23));
        assert_eq!(apply_cap.start_line, 8);
        assert_eq!(apply_cap.end_line, 10);

        // Purely reordered Rust helpers become "moved" and their caller remains "unchanged".
        let helper_a = find_fn("helper_a");
        let helper_b = find_fn("helper_b");
        let caller = find_fn("caller");
        assert_eq!(helper_a.status, "moved");
        assert!(!helper_a.changed);
        assert_eq!(helper_b.status, "moved");
        assert!(!helper_b.changed);
        assert_eq!(caller.status, "unchanged");
        assert!(!caller.changed);

        drop(fs::remove_dir_all(&repo));
    }

    #[test]
    fn cpp_struct_field_reordering_stays_modified_while_rust_struct_is_moved() {
        let repo = make_temp_repo("struct_field_reorder");
        write_file(
            &repo,
            "src/packet.hpp",
            "\
struct Packet {
    int kind;
    double payload;
};
",
        );
        write_file(
            &repo,
            "src/config.rs",
            "\
pub struct Settings {
    pub retries: u32,
    pub label: String,
}

#[repr(C)]
pub struct WireFrame {
    pub tag: u16,
    pub length: u32,
}
",
        );
        run_git(&repo, &["add", "."]);
        run_git(&repo, &["commit", "-m", "base"]);

        write_file(
            &repo,
            "src/packet.hpp",
            "\
struct Packet {
    double payload;
    int kind;
};
",
        );
        write_file(
            &repo,
            "src/config.rs",
            "\
pub struct Settings {
    pub label: String,
    pub retries: u32,
}

#[repr(C)]
pub struct WireFrame {
    pub length: u32,
    pub tag: u16,
}
",
        );
        run_git(&repo, &["add", "."]);
        run_git(&repo, &["commit", "-m", "reorder fields"]);

        let registry = test_registry();
        let patch_text = git_diff_u3(&repo, "HEAD~1", "HEAD").expect("git diff");
        let mut files = patch::parse_unified_diff(&patch_text, &registry);
        let out = build_diff_layers(
            &repo,
            &registry,
            &patch_text,
            &mut files,
            Some("HEAD"),
            Some("HEAD~1"),
            None,
            None,
        )
        .expect("build_diff_layers");

        let find_ty = |name: &str| {
            out.types_dag
                .nodes
                .iter()
                .find(|node| node.name == name)
                .unwrap_or_else(|| panic!("missing type node {name}"))
        };

        // C++ struct field reordering changes ABI layout and MUST stay modified.
        let packet = find_ty("Packet");
        assert_eq!(packet.status, "modified");
        assert!(packet.changed);

        // Rust #[repr(C)] struct field reordering changes ABI layout and MUST stay modified.
        let wire_frame = find_ty("WireFrame");
        assert_eq!(wire_frame.status, "modified");
        assert!(wire_frame.changed);

        // Plain Rust struct field reordering is ABI-order-independent and classifies as moved.
        let settings = find_ty("Settings");
        assert_eq!(settings.status, "moved");
        assert!(!settings.changed);

        drop(fs::remove_dir_all(&repo));
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "verifies same-FQN cross-file moves vs different-FQN non-collapse for functions and types"
    )]
    fn cross_file_same_fqn_move_collapses_while_different_fqn_stays_added_and_removed() {
        let repo = make_temp_repo("cross_file_fqn_move");
        write_file(
            &repo,
            "pkg/a.go",
            "\
package svc

type LabelSpec struct {
    Prefix string
    Width  int
}

func FormatLabel(spec LabelSpec, name string) string {
    return spec.Prefix + name
}

func ScaleValue(v int) int {
    return v * 10
}

func Entry(spec LabelSpec) string {
    return FormatLabel(spec, \"ok\")
}
",
        );
        write_file(
            &repo,
            "alpha/util.go",
            "\
package alpha

func ComputeTag(n int) int {
    return n + 7
}
",
        );
        run_git(&repo, &["add", "."]);
        run_git(&repo, &["commit", "-m", "base"]);

        write_file(
            &repo,
            "pkg/a.go",
            "\
package svc

func Entry(spec LabelSpec) string {
    return FormatLabel(spec, \"ok\")
}
",
        );
        write_file(
            &repo,
            "pkg/b.go",
            "\
package svc

type LabelSpec struct {
    Prefix string
    Width  int
}

func FormatLabel(spec LabelSpec, name string) string {
    return spec.Prefix + name
}

func ScaleValue(v int) int {
    return v * 20
}
",
        );
        write_file(
            &repo,
            "alpha/util.go",
            "\
package alpha
",
        );
        write_file(
            &repo,
            "beta/util.go",
            "\
package beta

func ComputeTag(n int) int {
    return n + 7
}
",
        );
        run_git(&repo, &["add", "."]);
        run_git(&repo, &["commit", "-m", "cross-file moves"]);

        let registry = test_registry();
        let patch_text = git_diff_u3(&repo, "HEAD~1", "HEAD").expect("git diff");
        let mut files = patch::parse_unified_diff(&patch_text, &registry);
        let out = build_diff_layers(
            &repo,
            &registry,
            &patch_text,
            &mut files,
            Some("HEAD"),
            Some("HEAD~1"),
            None,
            None,
        )
        .expect("build_diff_layers");

        // Same-FQN pure cross-file function move -> moved with old_file, no ghost removed node.
        let fmt_nodes: Vec<_> = out
            .functions_dag
            .nodes
            .iter()
            .filter(|node| node.name == "FormatLabel")
            .collect();
        assert_eq!(
            fmt_nodes.len(),
            1,
            "FormatLabel should not leave a ghost removed node"
        );
        let fmt_node = fmt_nodes.first().copied().expect("FormatLabel");
        assert_eq!(fmt_node.status, "moved");
        assert!(!fmt_node.changed);
        assert_eq!(fmt_node.file, "pkg/b.go");
        assert_eq!(fmt_node.old_file.as_deref(), Some("pkg/a.go"));
        assert!(fmt_node.old_start_line.is_some());

        // Same-FQN pure cross-file type move -> moved with old_file, no ghost removed node.
        let spec_nodes: Vec<_> = out
            .types_dag
            .nodes
            .iter()
            .filter(|node| node.name == "LabelSpec")
            .collect();
        assert_eq!(
            spec_nodes.len(),
            1,
            "LabelSpec should not leave a ghost removed node"
        );
        let spec_node = spec_nodes.first().copied().expect("LabelSpec");
        assert_eq!(spec_node.status, "moved");
        assert!(!spec_node.changed);
        assert_eq!(spec_node.file, "pkg/b.go");
        assert_eq!(spec_node.old_file.as_deref(), Some("pkg/a.go"));

        // Same-FQN cross-file move + edit -> modified with old_file, no ghost removed node.
        let scale_nodes: Vec<_> = out
            .functions_dag
            .nodes
            .iter()
            .filter(|node| node.name == "ScaleValue")
            .collect();
        assert_eq!(
            scale_nodes.len(),
            1,
            "ScaleValue should not leave a ghost removed node"
        );
        let scale_node = scale_nodes.first().copied().expect("ScaleValue");
        assert_eq!(scale_node.status, "modified");
        assert!(scale_node.changed);
        assert_eq!(scale_node.file, "pkg/b.go");
        assert_eq!(scale_node.old_file.as_deref(), Some("pkg/a.go"));
        assert!(scale_node.old_start_line.is_some());

        // Different-FQN cross-file copy/move (alpha -> beta) MUST NOT collapse: stays added + removed!
        let tag_nodes: Vec<_> = out
            .functions_dag
            .nodes
            .iter()
            .filter(|node| node.name == "ComputeTag")
            .collect();
        assert!(
            tag_nodes
                .iter()
                .any(|node| node.status == "removed" && node.file == "alpha/util.go"),
            "alpha.ComputeTag must remain removed"
        );
        assert!(
            tag_nodes
                .iter()
                .any(|node| node.status == "added" && node.file == "beta/util.go"),
            "beta.ComputeTag must remain added"
        );
        assert!(
            !tag_nodes.iter().any(|node| node.status == "moved"),
            "different-FQN ComputeTag must never be classified as moved"
        );

        // base_source_cache must include the old_file for cross-file moves.
        assert!(out.base_source_cache.contains_key("pkg/a.go"));

        drop(fs::remove_dir_all(&repo));
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "end-to-end messy diff regression test across Rust rename+bridge, C++ move, Python mixin, and Starlark"
    )]
    fn messy_diff_rename_bridge_cpp_move_python_mixin_and_starlark() {
        let repo = make_temp_repo("messy_diff_suite");

        // Base commit: Rust engine, C++ parser, Python worker, Starlark .bzl + BUILD.bazel.
        write_file(
            &repo,
            "rust/src/engine.rs",
            "\
pub struct LedgerEntry {
    pub id: u64,
    pub amount: i64,
}

pub fn run_pipeline(entry: &LedgerEntry) -> i64 {
    let fee = apply_rules(entry);
    entry.amount - fee
}

pub fn apply_rules(entry: &LedgerEntry) -> i64 {
    let base = compute_fee(entry.amount);
    if base < 0 { 0 } else { base }
}

pub fn compute_fee(amount: i64) -> i64 {
    amount / 25
}
",
        );
        write_file(
            &repo,
            "cpp/packet.hpp",
            "\
#pragma once
struct PacketHeader {
    unsigned int magic;
    unsigned short version;
    unsigned short flags;
};
class PacketParser {
public:
    int parse(const PacketHeader& hdr) const;
};
",
        );
        write_file(
            &repo,
            "cpp/parser.cpp",
            "\
#include \"packet.hpp\"
int PacketParser::parse(const PacketHeader& hdr) const {
    return static_cast<int>(hdr.magic + hdr.version);
}
",
        );
        write_file(
            &repo,
            "python/worker.py",
            "\
def timed(fn):
    return fn

class Worker:
    def run_with_retry(self, task_id):
        return self.execute_task(task_id)

    def execute_task(self, task_id):
        return task_id
",
        );
        write_file(
            &repo,
            "starlark_bzl/rules.bzl",
            "\
PackageInfo = provider(fields = [\"name\"])

def normalize_tags(tags):
    return sorted(tags)

def format_label(prefix, name):
    return prefix + \"_\" + name

def widget_package(name, tags):
    clean = normalize_tags(tags)
    native.filegroup(
        name = name,
        tags = clean,
    )
",
        );
        write_file(
            &repo,
            "starlark_build/BUILD.bazel",
            "\
load(\"//starlark_bzl:rules.bzl\", \"widget_package\")

cc_library(
    name = \"engine_lib\",
    srcs = [\"engine.cc\"],
)
",
        );
        run_git(&repo, &["add", "."]);
        run_git(&repo, &["commit", "-m", "base"]);

        // Head commit:
        // 1. Rust git mv engine.rs -> core_engine.rs + edit run_pipeline & compute_fee (apply_rules unchanged bridge).
        run_git(
            &repo,
            &["mv", "rust/src/engine.rs", "rust/src/core_engine.rs"],
        );
        write_file(
            &repo,
            "rust/src/core_engine.rs",
            "\
pub struct LedgerEntry {
    pub id: u64,
    pub amount: i64,
}

pub fn run_pipeline(entry: &LedgerEntry) -> i64 {
    let fee = apply_rules(entry);
    entry.amount - fee - 1
}

pub fn apply_rules(entry: &LedgerEntry) -> i64 {
    let base = compute_fee(entry.amount);
    if base < 0 { 0 } else { base }
}

pub fn compute_fee(amount: i64) -> i64 {
    amount / 20
}
",
        );

        // 2. C++ move PacketParser::parse out-of-line to parser_impl.cpp with identical body.
        write_file(&repo, "cpp/parser.cpp", "#include \"packet.hpp\"\n");
        write_file(
            &repo,
            "cpp/parser_impl.cpp",
            "\
#include \"packet.hpp\"
int PacketParser::parse(const PacketHeader& hdr) const {
    return static_cast<int>(hdr.magic + hdr.version);
}
",
        );

        // 3. Python extract RetryMixin (different FQN!) + @timed decorator on execute_task.
        write_file(
            &repo,
            "python/worker.py",
            "\
def timed(fn):
    return fn

class RetryMixin:
    def run_with_retry(self, task_id):
        return self.execute_task(task_id)

class Worker(RetryMixin):
    @timed
    def execute_task(self, task_id):
        return task_id
",
        );

        // 4. Starlark .bzl split helpers.bzl, reorder format_label, add BundleInfo, edit widget_package.
        write_file(
            &repo,
            "starlark_bzl/helpers.bzl",
            "\
def normalize_tags(tags):
    return sorted(tags)
",
        );
        write_file(
            &repo,
            "starlark_bzl/rules.bzl",
            "\
load(\":helpers.bzl\", \"normalize_tags\")

PackageInfo = provider(fields = [\"name\"])
BundleInfo = provider(fields = [\"bundle\"])

def widget_package(name, tags, extra = []):
    clean = normalize_tags(tags + extra)
    native.filegroup(
        name = name,
        tags = clean,
    )

def format_label(prefix, name):
    return prefix + \"_\" + name
",
        );
        write_file(
            &repo,
            "starlark_build/BUILD.bazel",
            "\
load(\"//starlark_bzl:rules.bzl\", \"widget_package\")

cc_library(
    name = \"util_lib\",
    srcs = [\"util.cc\"],
)

cc_library(
    name = \"engine_lib\",
    srcs = [\"engine.cc\"],
    deps = [\":util_lib\"],
)
",
        );
        run_git(&repo, &["add", "."]);
        run_git(&repo, &["commit", "-m", "messy diff"]);

        let registry = test_registry();
        let patch_text = git_diff_u3(&repo, "HEAD~1", "HEAD").expect("git diff");
        let mut files = patch::parse_unified_diff(&patch_text, &registry);
        let out = build_diff_layers(
            &repo,
            &registry,
            &patch_text,
            &mut files,
            Some("HEAD"),
            Some("HEAD~1"),
            None,
            None,
        )
        .expect("build_diff_layers");

        // 1. Rust renamed file aligns symbols with old_file and synthesizes bridge edge.
        let run_node = out
            .functions_dag
            .nodes
            .iter()
            .find(|n| n.name == "run_pipeline")
            .expect("run_pipeline");
        assert_eq!(run_node.status, "modified");
        assert_eq!(run_node.file, "rust/src/core_engine.rs");
        assert_eq!(run_node.old_file.as_deref(), Some("rust/src/engine.rs"));

        let fee_node = out
            .functions_dag
            .nodes
            .iter()
            .find(|n| n.name == "compute_fee")
            .expect("compute_fee");
        assert_eq!(fee_node.status, "modified");
        assert_eq!(fee_node.old_file.as_deref(), Some("rust/src/engine.rs"));

        let bridge_edge = out
            .functions_dag
            .edges
            .iter()
            .find(|edge| {
                edge.dispatch == "bridge"
                    && edge.from == "rust/src/core_engine.rs::run_pipeline"
                    && edge.to == "rust/src/core_engine.rs::compute_fee"
            })
            .expect("transitive bridge edge across renamed Rust file");
        assert_eq!(
            bridge_edge.bridge_hops,
            vec!["rust/src/core_engine.rs::apply_rules".to_owned()]
        );

        let ledger_type = out
            .types_dag
            .nodes
            .iter()
            .find(|n| n.name == "LedgerEntry")
            .expect("LedgerEntry");
        assert_eq!(ledger_type.status, "unchanged");
        assert_eq!(ledger_type.old_file.as_deref(), Some("rust/src/engine.rs"));
        assert!(out.base_source_cache.contains_key("rust/src/engine.rs"));

        // 2. C++ out-of-line cross-file method move collapses to moved with old_file.
        let parse_nodes: Vec<_> = out
            .functions_dag
            .nodes
            .iter()
            .filter(|n| n.name == "parse")
            .collect();
        assert_eq!(parse_nodes.len(), 1, "no ghost removed node for C++ move");
        let parse_node = parse_nodes.first().copied().expect("parse");
        assert_eq!(parse_node.status, "moved");
        assert!(!parse_node.changed);
        assert_eq!(parse_node.file, "cpp/parser_impl.cpp");
        assert_eq!(parse_node.old_file.as_deref(), Some("cpp/parser.cpp"));

        // 3. Python mixin extraction (different FQN) stays added + removed; @timed is modified.
        let retry_nodes: Vec<_> = out
            .functions_dag
            .nodes
            .iter()
            .filter(|n| n.name == "run_with_retry")
            .collect();
        assert!(retry_nodes.iter().any(|n| n.status == "removed"));
        assert!(retry_nodes.iter().any(|n| n.status == "added"));
        assert!(!retry_nodes.iter().any(|n| n.status == "moved"));
        let exec_node = out
            .functions_dag
            .nodes
            .iter()
            .find(|n| n.name == "execute_task")
            .expect("execute_task");
        assert_eq!(exec_node.status, "modified");

        // 4. Starlark .bzl reorder + split + provider + BUILD.bazel file tracking.
        let fmt_label = out
            .functions_dag
            .nodes
            .iter()
            .find(|n| n.name == "format_label")
            .expect("format_label");
        assert_eq!(fmt_label.status, "moved");
        let widget_pkg = out
            .functions_dag
            .nodes
            .iter()
            .find(|n| n.name == "widget_package")
            .expect("widget_package");
        assert_eq!(widget_pkg.status, "modified");
        let bundle_info = out
            .types_dag
            .nodes
            .iter()
            .find(|n| n.name == "BundleInfo")
            .expect("BundleInfo");
        assert_eq!(bundle_info.status, "added");
        let build_file = files
            .iter()
            .find(|file| file.path == "starlark_build/BUILD.bazel")
            .expect("BUILD.bazel in files");
        assert_eq!(build_file.language, "starlark");
        assert_eq!(build_file.change, "modified");

        drop(fs::remove_dir_all(&repo));
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "multi-language fixture covering Rust, Python, Go, Java, and Starlark"
    )]
    fn shifted_edge_only_and_reordered_edited_classify_accurately_across_languages() {
        let repo = make_temp_repo("move_shift_all_langs");

        // --- BASE COMMIT ---
        // 1. Rust (tokio#8819 pattern: Lists changes from alias to struct with lock(), shifting
        //    unedited drop_set and edited update_item; reorder_edit moves above alpha).
        write_file(
            &repo,
            "rust/src/lib.rs",
            "\
type Store = Vec<i32>;

pub fn alpha(v: i32) -> i32 {
    v + 1
}

pub fn drop_set(s: &mut Store) {
    let _ = s.lock();
}

pub fn update_item(x: i32) -> i32 {
    alpha(x) + 10
}

pub fn reorder_edit(x: i32) -> i32 {
    x * 2
}
",
        );

        // 2. Python
        write_file(
            &repo,
            "py/service.py",
            "\
def py_alpha(v):
    return v + 1

def py_edge_only(s):
    return py_hook(s)

def py_shifted_edit(x):
    return py_alpha(x) + 10

def py_reorder_edit(x):
    return x * 2
",
        );

        // 3. Go
        write_file(
            &repo,
            "go/service.go",
            "\
package service

func GoAlpha(v int) int {
    return v + 1
}

func GoEdgeOnly(x int) int {
    return goHook(x)
}

func GoShiftedEdit(x int) int {
    return GoAlpha(x) + 10
}

func GoReorderEdit(x int) int {
    return x * 2
}
",
        );

        // 4. Java
        write_file(
            &repo,
            "java/Service.java",
            "\
package demo;

public class Service {
    public int javaAlpha(int v) {
        return v + 1;
    }

    public int javaEdgeOnly(int x) {
        return javaHook(x);
    }

    public int javaShiftedEdit(int x) {
        return javaAlpha(x) + 10;
    }

    public int javaReorderEdit(int x) {
        return x * 2;
    }
}
",
        );

        // 5. Starlark
        write_file(
            &repo,
            "bzl/rules.bzl",
            "\
def bzl_alpha(v):
    return v + 1

def bzl_edge_only(x):
    return bzl_hook(x)

def bzl_shifted_edit(x):
    return bzl_alpha(x) + 10

def bzl_reorder_edit(x):
    return x * 2
",
        );

        run_git(&repo, &["add", "."]);
        run_git(&repo, &["commit", "-m", "base"]);

        // --- HEAD COMMIT ---
        // Each language inserts a new symbol at the top (shifting all lines below and rebinding
        // the unedited *_edge_only caller), edits *_shifted_edit in place, and moves+edits
        // *_reorder_edit above *_alpha.
        write_file(
            &repo,
            "rust/src/lib.rs",
            "\
pub struct Store {
    inner: Vec<i32>,
}

impl Store {
    pub fn lock(&mut self) -> usize {
        self.inner.len()
    }
}

pub fn reorder_edit(x: i32) -> i32 {
    x * 3
}

pub fn alpha(v: i32) -> i32 {
    v + 1
}

pub fn drop_set(s: &mut Store) {
    let _ = s.lock();
}

pub fn update_item(x: i32) -> i32 {
    alpha(x) + 20
}
",
        );

        write_file(
            &repo,
            "py/service.py",
            "\
def py_hook(s):
    return s

def py_reorder_edit(x):
    return x * 3

def py_alpha(v):
    return v + 1

def py_edge_only(s):
    return py_hook(s)

def py_shifted_edit(x):
    return py_alpha(x) + 20
",
        );

        write_file(
            &repo,
            "go/service.go",
            "\
package service

func goHook(x int) int {
    return x
}

func GoReorderEdit(x int) int {
    return x * 3
}

func GoAlpha(v int) int {
    return v + 1
}

func GoEdgeOnly(x int) int {
    return goHook(x)
}

func GoShiftedEdit(x int) int {
    return GoAlpha(x) + 20
}
",
        );

        write_file(
            &repo,
            "java/Service.java",
            "\
package demo;

public class Service {
    public int javaHook(int x) {
        return x;
    }

    public int javaReorderEdit(int x) {
        return x * 3;
    }

    public int javaAlpha(int v) {
        return v + 1;
    }

    public int javaEdgeOnly(int x) {
        return javaHook(x);
    }

    public int javaShiftedEdit(int x) {
        return javaAlpha(x) + 20;
    }
}
",
        );

        write_file(
            &repo,
            "bzl/rules.bzl",
            "\
def bzl_hook(x):
    return x

def bzl_reorder_edit(x):
    return x * 3

def bzl_alpha(v):
    return v + 1

def bzl_edge_only(x):
    return bzl_hook(x)

def bzl_shifted_edit(x):
    return bzl_alpha(x) + 20
",
        );

        run_git(&repo, &["add", "."]);
        run_git(&repo, &["commit", "-m", "head"]);

        let registry = test_registry();
        let patch_text = git_diff_u3(&repo, "HEAD~1", "HEAD").expect("git diff");
        let mut files = patch::parse_unified_diff(&patch_text, &registry);
        let out = build_diff_layers(
            &repo,
            &registry,
            &patch_text,
            &mut files,
            Some("HEAD"),
            Some("HEAD~1"),
            None,
            None,
        )
        .expect("build_diff_layers");

        let find_fn = |name: &str| {
            out.functions_dag
                .nodes
                .iter()
                .find(|node| node.name == name)
                .unwrap_or_else(|| panic!("expected function node '{name}'"))
        };

        // 1. Unedited callers whose callees rebound to newly added symbols stay "unchanged"
        //    with moved == false (never fake "modified" + "moved" with zero text edits), AND
        //    emit inline LSP diff inlays explaining the rebound call/type.
        for (edge_only, expected_token, expected_kind) in [
            ("drop_set", "lock", "type"),
            ("py_edge_only", "py_hook", "call"),
            ("GoEdgeOnly", "goHook", "call"),
            ("javaEdgeOnly", "javaHook", "call"),
            ("bzl_edge_only", "bzl_hook", "call"),
        ] {
            let node = find_fn(edge_only);
            assert_eq!(
                node.status, "unchanged",
                "{edge_only} has identical body and must be unchanged"
            );
            assert!(!node.changed, "{edge_only} must have changed == false");
            assert!(!node.moved, "{edge_only} must have moved == false");
            let inlay = node
                .inlay_diffs
                .iter()
                .find(|inlay| inlay.token == expected_token)
                .unwrap_or_else(|| {
                    panic!(
                        "{edge_only} should emit inlay diff for '{expected_token}', got: {:?}",
                        node.inlay_diffs
                    )
                });
            assert_eq!(inlay.kind, expected_kind, "{edge_only} inlay kind mismatch");
            assert!(
                !inlay.old_label.is_empty() && !inlay.new_label.is_empty(),
                "{edge_only} inlay labels must be non-empty"
            );
        }

        // 2. Edited functions merely shifted down by insertions above stay "modified" with
        //    moved == false (never falsely tagged "moved").
        for shifted_edit in [
            "update_item",
            "py_shifted_edit",
            "GoShiftedEdit",
            "javaShiftedEdit",
            "bzl_shifted_edit",
        ] {
            let node = find_fn(shifted_edit);
            assert_eq!(node.status, "modified", "{shifted_edit} must be modified");
            assert!(node.changed, "{shifted_edit} must have changed == true");
            assert!(
                !node.moved,
                "{shifted_edit} only shifted line numbers and must have moved == false"
            );
        }

        // 3. Genuinely reordered + edited functions stay "modified" with moved == true.
        for reorder_edit in [
            "reorder_edit",
            "py_reorder_edit",
            "GoReorderEdit",
            "javaReorderEdit",
            "bzl_reorder_edit",
        ] {
            let node = find_fn(reorder_edit);
            assert_eq!(node.status, "modified", "{reorder_edit} must be modified");
            assert!(node.changed, "{reorder_edit} must have changed == true");
            assert!(
                node.moved,
                "{reorder_edit} genuinely reordered past siblings and must have moved == true"
            );
        }

        drop(fs::remove_dir_all(&repo));
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "multi-language fixture testing return-type, field-type, and alias-target inlays"
    )]
    fn inline_return_field_and_alias_inlays_work_across_languages() {
        let repo = make_temp_repo("inlay_ret_field_alias");

        // --- BASE COMMIT ---
        write_file(
            &repo,
            "rust/src/lib.rs",
            "\
pub type UserId = i32;

pub struct HttpClient;
pub struct GrpcClient;

pub struct App {
    pub client: HttpClient,
}

pub fn next_id() -> i32 {
    1
}

pub fn run_app(app: &App, id: UserId) {
    let assigned = next_id();
    let _ = (&app.client, assigned, id);
}
",
        );

        write_file(
            &repo,
            "go/app.go",
            "\
package app

type OrderId = int32

type OldTransport struct{}
type NewTransport struct{}

type Worker struct {
    transport OldTransport
}

func FetchCode() int32 {
    return 1
}

func RunWorker(w *Worker, oid OrderId) {
    code := FetchCode()
    _ = w.transport
    _ = code
    _ = oid
}
",
        );

        write_file(
            &repo,
            "py/app.py",
            "\
def compute_score() -> int:
    return 1

def run_py():
    score = compute_score()
    return score
",
        );

        write_file(
            &repo,
            "cpp/app.cpp",
            "\
struct OldToken {};
struct NewToken {};

struct Holder {
    OldToken token;
};

OldToken make_token() {
    return OldToken{};
}

void cpp_runner(Holder holder) {
    auto tok = make_token();
    (void)tok;
    (void)holder.token;
}
",
        );

        run_git(&repo, &["add", "."]);
        run_git(&repo, &["commit", "-m", "base"]);

        // --- HEAD COMMIT ---
        // Change return types, field types, and type-alias targets WITHOUT editing the callers!
        write_file(
            &repo,
            "rust/src/lib.rs",
            "\
pub type UserId = u64;

pub struct HttpClient;
pub struct GrpcClient;

pub struct App {
    pub client: GrpcClient,
}

pub fn next_id() -> u64 {
    1
}

pub fn run_app(app: &App, id: UserId) {
    let assigned = next_id();
    let _ = (&app.client, assigned, id);
}
",
        );

        write_file(
            &repo,
            "go/app.go",
            "\
package app

type OrderId = int64

type OldTransport struct{}
type NewTransport struct{}

type Worker struct {
    transport NewTransport
}

func FetchCode() int64 {
    return 1
}

func RunWorker(w *Worker, oid OrderId) {
    code := FetchCode()
    _ = w.transport
    _ = code
    _ = oid
}
",
        );

        write_file(
            &repo,
            "py/app.py",
            "\
def compute_score() -> float:
    return 1.0

def run_py():
    score = compute_score()
    return score
",
        );

        write_file(
            &repo,
            "cpp/app.cpp",
            "\
struct OldToken {};
struct NewToken {};

struct Holder {
    NewToken token;
};

NewToken make_token() {
    return NewToken{};
}

void cpp_runner(Holder holder) {
    auto tok = make_token();
    (void)tok;
    (void)holder.token;
}
",
        );

        run_git(&repo, &["add", "."]);
        run_git(&repo, &["commit", "-m", "head"]);

        let registry = test_registry();
        let patch_text = git_diff_u3(&repo, "HEAD~1", "HEAD").expect("git diff");
        let mut files = patch::parse_unified_diff(&patch_text, &registry);
        let out = build_diff_layers(
            &repo,
            &registry,
            &patch_text,
            &mut files,
            Some("HEAD"),
            Some("HEAD~1"),
            None,
            None,
        )
        .expect("build_diff_layers");

        let find_fn = |name: &str| {
            out.functions_dag
                .nodes
                .iter()
                .find(|node| node.name == name)
                .unwrap_or_else(|| panic!("expected function node '{name}'"))
        };

        // 1. Rust: return type on `assigned`, field type on `client`, alias target on `UserId`.
        let run_app = find_fn("run_app");
        assert!(
            run_app.inlay_diffs.iter().any(|i| {
                i.token == "assigned"
                    && i.old_label == "i32"
                    && i.new_label == "u64"
                    && i.anchor.as_deref() == Some("after_binding")
            }),
            "Rust return-type inlay missing: {:?}",
            run_app.inlay_diffs
        );
        assert!(
            run_app.inlay_diffs.iter().any(|i| {
                i.token == "client"
                    && i.old_label == "HttpClient"
                    && i.new_label == "GrpcClient"
                    && i.anchor.as_deref() == Some("after_field")
            }),
            "Rust field-type inlay missing: {:?}",
            run_app.inlay_diffs
        );
        assert!(
            run_app
                .inlay_diffs
                .iter()
                .any(|i| i.token == "UserId" && i.old_label == "i32" && i.new_label == "u64"),
            "Rust alias-target inlay missing: {:?}",
            run_app.inlay_diffs
        );

        // 2. Go: return type on `code`, field type on `transport`, alias target on `OrderId`.
        let run_worker = find_fn("RunWorker");
        assert!(
            run_worker.inlay_diffs.iter().any(|i| {
                i.token == "code"
                    && i.old_label == "int32"
                    && i.new_label == "int64"
                    && i.anchor.as_deref() == Some("after_binding")
            }),
            "Go return-type inlay missing: {:?}",
            run_worker.inlay_diffs
        );
        assert!(
            run_worker.inlay_diffs.iter().any(|i| {
                i.token == "transport"
                    && i.old_label == "OldTransport"
                    && i.new_label == "NewTransport"
                    && i.anchor.as_deref() == Some("after_field")
            }),
            "Go field-type inlay missing: {:?}",
            run_worker.inlay_diffs
        );
        assert!(
            run_worker
                .inlay_diffs
                .iter()
                .any(|i| i.token == "OrderId" && i.old_label == "int32" && i.new_label == "int64"),
            "Go alias-target inlay missing: {:?}",
            run_worker.inlay_diffs
        );

        // 3. Python: return type on `score`.
        let run_py = find_fn("run_py");
        assert!(
            run_py.inlay_diffs.iter().any(|i| {
                i.token == "score"
                    && i.old_label == "int"
                    && i.new_label == "float"
                    && i.anchor.as_deref() == Some("after_binding")
            }),
            "Python return-type inlay missing: {:?}",
            run_py.inlay_diffs
        );

        // 4. C++: return type on `tok` and field type on `token`.
        let cpp_runner = find_fn("cpp_runner");
        assert!(
            cpp_runner.inlay_diffs.iter().any(|i| {
                i.token == "tok"
                    && i.old_label == "OldToken"
                    && i.new_label == "NewToken"
                    && i.anchor.as_deref() == Some("after_binding")
            }),
            "C++ return-type inlay missing: {:?}",
            cpp_runner.inlay_diffs
        );
        assert!(
            cpp_runner.inlay_diffs.iter().any(|i| {
                i.token == "token"
                    && i.old_label == "OldToken"
                    && i.new_label == "NewToken"
                    && i.anchor.as_deref() == Some("after_field")
            }),
            "C++ field-type inlay missing: {:?}",
            cpp_runner.inlay_diffs
        );

        drop(fs::remove_dir_all(&repo));
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "end-to-end 6-language fixture covering vtables, HOFs, routers, and method refs"
    )]
    fn function_ref_edges_link_vtables_callbacks_and_handlers_across_languages() {
        let repo = make_temp_repo("fn_refs_multilang");

        // --- BASE COMMIT (empty placeholders so HEAD adds all registrations) ---
        write_file(&repo, "rust/src/lib.rs", "pub fn placeholder() {}\n");
        write_file(&repo, "go/routes.go", "package routes\n");
        write_file(&repo, "py/routes.py", "def placeholder():\n    pass\n");
        write_file(&repo, "cpp/server.cpp", "void placeholder() {}\n");
        write_file(
            &repo,
            "java/App.java",
            "class App {\n    void placeholder() {}\n}\n",
        );
        write_file(&repo, "bzl/defs.bzl", "def placeholder():\n    pass\n");
        run_git(&repo, &["add", "."]);
        run_git(&repo, &["commit", "-m", "base"]);

        // --- HEAD COMMIT ---
        // 1. Rust: Tokio-style VTABLE 2-hop + HOF callback + local shadow guard.
        write_file(
            &repo,
            "rust/src/lib.rs",
            "\
pub struct Handle;
pub struct RawWakerVTable;
impl RawWakerVTable {
    pub const fn new(_a: fn(), _b: fn()) -> Self {
        Self
    }
}

static VTABLE: RawWakerVTable =
    RawWakerVTable::new(wake_by_val, wake_by_ref);

pub fn wake_by_val() {}
pub fn wake_by_ref() {}
pub fn parse_row(v: i32) -> i32 {
    v + 1
}
pub fn shadowed_fn() {}

impl Handle {
    pub fn waker_ref(&self) -> &'static RawWakerVTable {
        &VTABLE
    }
}

pub fn run_hof(items: &[i32]) -> Vec<i32> {
    let shadowed_fn = 42;
    let _ = shadowed_fn;
    items.iter().copied().map(parse_row).collect()
}
",
        );

        // 2. Go: HTTP route registration + package-level handler map.
        write_file(
            &repo,
            "go/routes.go",
            "\
package routes

var routeMap = map[string]func(){
    \"/health\": handleHealth,
}

func handleUsers() {}
func handleHealth() {}

func RegisterRoutes(mux interface{ HandleFunc(string, func()) }) {
    mux.HandleFunc(\"/users\", handleUsers)
    _ = routeMap
}
",
        );

        // 3. Python: Flask-style kwarg handler + module-level ROUTES list.
        write_file(
            &repo,
            "py/routes.py",
            "\
def list_users():
    return []

def ping_handler():
    return 'pong'

ROUTES = [('/ping', ping_handler)]

def setup_app(app):
    app.add_url_rule('/users', view_func=list_users)
    return ROUTES
",
        );

        // 4. C++: signal callback + static ops struct table.
        write_file(
            &repo,
            "cpp/server.cpp",
            "\
struct Ops {
    void (*wake)();
};

void on_shutdown() {}
void on_wake() {}

static const Ops my_ops = { on_wake };

void register_signal(void (*cb)());

void init_server() {
    register_signal(on_shutdown);
    (void)my_ops;
}
",
        );

        // 5. Java: method reference `Parser::parseRow` + `this::runTask`.
        write_file(
            &repo,
            "java/App.java",
            "\
class Parser {
    static int parseRow(int x) { return x + 1; }
}

class App {
    void runTask() {}
    void boot(java.util.List<Integer> items) {
        items.stream().map(Parser::parseRow).count();
        submit(this::runTask);
    }
    void submit(Runnable r) {}
}
",
        );

        // 6. Starlark: `my_rule = rule(implementation = _my_impl)` + macro calling `my_rule(...)`.
        write_file(
            &repo,
            "bzl/defs.bzl",
            "\
def _my_impl(ctx):
    return []

my_rule = rule(implementation = _my_impl)

def wrap_rule(name):
    my_rule(name = name)
",
        );

        run_git(&repo, &["add", "."]);
        run_git(&repo, &["commit", "-m", "head"]);

        let registry = test_registry();
        let patch_text = git_diff_u3(&repo, "HEAD~1", "HEAD").expect("git diff");
        let mut files = patch::parse_unified_diff(&patch_text, &registry);
        let out = build_diff_layers(
            &repo,
            &registry,
            &patch_text,
            &mut files,
            Some("HEAD"),
            Some("HEAD~1"),
            None,
            None,
        )
        .expect("build_diff_layers");

        let has_fn_ref = |from_suffix: &str, to_suffix: &str| {
            out.functions_dag.edges.iter().any(|edge| {
                edge.dispatch == "function_ref"
                    && edge.from.ends_with(from_suffix)
                    && edge.to.ends_with(to_suffix)
            })
        };

        let has_edge = |from_suffix: &str, to_suffix: &str| {
            out.functions_dag
                .edges
                .iter()
                .any(|edge| edge.from.ends_with(from_suffix) && edge.to.ends_with(to_suffix))
        };

        // 1. Rust: VTABLE intermediate node (Handle.waker_ref -> VTABLE -> wake_by_val/ref) + HOF + shadow guard.
        assert!(
            has_fn_ref("Handle.waker_ref", "::VTABLE")
                && has_fn_ref("::VTABLE", "::wake_by_val")
                && has_fn_ref("::VTABLE", "::wake_by_ref"),
            "Rust Handle.waker_ref -> VTABLE -> wake_by_val/ref missing; edges={:?}",
            out.functions_dag.edges
        );
        assert!(
            has_edge("::run_hof", "::parse_row"),
            "Rust HOF map(parse_row) missing"
        );
        assert!(
            !has_fn_ref("::run_hof", "::shadowed_fn"),
            "Shadowed local variable should not emit function_ref edge"
        );

        // 2. Go: HandleFunc + package-level routeMap intermediate node.
        assert!(
            has_edge("routes.RegisterRoutes", "routes.handleUsers"),
            "Go HandleFunc(handleUsers) missing; edges={:?}",
            out.functions_dag.edges
        );
        assert!(
            has_fn_ref("routes.RegisterRoutes", "::routeMap")
                && has_fn_ref("::routeMap", "routes.handleHealth"),
            "Go RegisterRoutes -> routeMap -> handleHealth missing; edges={:?}",
            out.functions_dag.edges
        );

        // 3. Python: kwarg view_func=list_users + ROUTES intermediate node.
        assert!(
            has_edge("::setup_app", "::list_users"),
            "Python add_url_rule(list_users) missing; edges={:?}",
            out.functions_dag.edges
        );
        assert!(
            has_fn_ref("::setup_app", "::ROUTES") && has_fn_ref("::ROUTES", "::ping_handler"),
            "Python setup_app -> ROUTES -> ping_handler missing; edges={:?}",
            out.functions_dag.edges
        );

        // 4. C++: register_signal(on_shutdown) + static ops table intermediate node.
        assert!(
            has_edge("::init_server", "::on_shutdown"),
            "C++ callback on_shutdown missing; edges={:?}",
            out.functions_dag.edges
        );
        assert!(
            has_fn_ref("::init_server", "::my_ops") && has_fn_ref("::my_ops", "::on_wake"),
            "C++ init_server -> my_ops -> on_wake missing; edges={:?}",
            out.functions_dag.edges
        );

        // 5. Java: Parser::parseRow + this::runTask.
        assert!(
            has_edge("App.boot", "Parser.parseRow"),
            "Java Parser::parseRow missing; edges={:?}",
            out.functions_dag.edges
        );
        assert!(
            has_edge("App.boot", "App.runTask"),
            "Java this::runTask missing; edges={:?}",
            out.functions_dag.edges
        );

        // 6. Starlark: my_rule = rule(implementation = _my_impl).
        assert!(
            has_edge("::my_rule", "::_my_impl") || has_fn_ref("::wrap_rule", "::_my_impl"),
            "Starlark rule(implementation = _my_impl) missing; edges={:?}",
            out.functions_dag.edges
        );

        drop(fs::remove_dir_all(&repo));
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "comprehensive 9-language edge-case regression suite for fn_refs"
    )]
    fn function_ref_edges_handle_edge_cases_across_all_languages() {
        let repo = make_temp_repo("fn_refs_edge_cases_all_langs");

        // --- BASE COMMIT ---
        write_file(&repo, "rust/src/lib.rs", "pub fn base_rs() {}\n");
        write_file(&repo, "go/app.go", "package app\nfunc baseGo() {}\n");
        write_file(&repo, "py/app.py", "def base_py():\n    pass\n");
        write_file(&repo, "ts/app.ts", "export function baseTs() {}\n");
        write_file(&repo, "cpp/app.cpp", "void base_cpp() {}\n");
        write_file(
            &repo,
            "java/JavaApp.java",
            "class JavaApp { void baseJava() {} }\n",
        );
        write_file(&repo, "swift/App.swift", "func baseSwift() {}\n");
        write_file(&repo, "zig/app.zig", "pub fn baseZig() void {}\n");
        write_file(&repo, "bzl/defs.bzl", "def base_bzl():\n    pass\n");
        run_git(&repo, &["add", "."]);
        run_git(&repo, &["commit", "-m", "base"]);

        // --- HEAD COMMIT ---
        // 1. Rust: trailing comment after `=`, raw string `r#"..."#` before callback,
        //    and `impl` associated `const TABLE` using `Self::method` + `&Self::TABLE`.
        write_file(
            &repo,
            "rust/src/lib.rs",
            r##"
pub struct VTable;
impl VTable {
    pub const fn new(_a: fn(), _b: fn()) -> Self { Self }
    pub const fn one(_a: fn()) -> Self { Self }
}

static COMMENT_VTABLE: VTable = // vtable with trailing comment
    VTable::new(wake_a, wake_b);

pub fn wake_a() {}
pub fn wake_b() {}
pub fn raw_cb() {}
pub fn register(_s: &str, _f: fn()) {}

pub struct Handle;
impl Handle {
    const OWN_VTABLE: VTable = VTable::one(Self::on_self_wake);
    pub fn on_self_wake() {}
    pub fn make_waker(&self) {
        let _ = &COMMENT_VTABLE;
        let _ = &Self::OWN_VTABLE;
        register(r#"raw string"#, raw_cb);
    }
}
"##,
        );

        // 2. Go: grouped `var (...)` block + trailing comment after `=`.
        write_file(
            &repo,
            "go/app.go",
            "\
package app

var (
    groupedRoutes = map[string]func(){
        \"/grouped\": handleGrouped,
    }
)

var trailingHandler = // comment after equals
    handleTrailing

func handleGrouped() {}
func handleTrailing() {}

func BootGo() {
    _ = groupedRoutes
    _ = trailingHandler
}
",
        );

        // 3. Python: trailing comment after `def ...:`, single-quoted string false-positive guard,
        //    local shadow without keyword, and trailing comment after `=`.
        write_file(
            &repo,
            "py/app.py",
            "\
def py_list_users():
    return []

def py_ping():
    return 'pong'

def py_secret():
    return 'nope'

def py_shadow():
    return 'shadowed'

PY_ROUTES = [  # trailing comment
    ('/ping', py_ping),
]

def setup_py(app):  # register routes
    py_shadow = 123
    msg = 'py_secret'
    app.add_url_rule('/users', view_func=py_list_users)
    return (PY_ROUTES, msg, py_shadow)
",
        );

        // 4. TypeScript: single-quoted strings, trailing comment after `=`, class static table.
        write_file(
            &repo,
            "ts/app.ts",
            "\
export function tsListUsers() { return []; }
export function tsHealth() { return 'ok'; }
export function tsSecret() { return 'secret'; }

export const TS_ROUTES = // routes table
    { '/health': tsHealth };

export class TsApp {
    static TABLE = [tsHealth];
    boot(app: any) {
        const s = 'tsSecret';
        app.get('/users', tsListUsers);
        return [TS_ROUTES, TsApp.TABLE, s];
    }
}
",
        );

        // 5. C++: qualified `ns::Ops` with `::` before `=`, plus `&on_cpp_signal`.
        write_file(
            &repo,
            "cpp/app.cpp",
            "\
namespace ns {
struct Ops {
    void (*wake)();
};
}

void on_cpp_wake() {}
void on_cpp_signal() {}
void reg_sig(void (*cb)());

static const ns::Ops my_ns_ops = { on_cpp_wake };

void boot_cpp() {
    reg_sig(&on_cpp_signal);
    (void)my_ns_ops;
}
",
        );

        // 6. Java: class `static final` table accessed via `JavaApp.TASKS`.
        write_file(
            &repo,
            "java/JavaApp.java",
            "\
class JavaApp {
    static void javaTask() {}
    static final Runnable[] TASKS = new Runnable[] { JavaApp::javaTask };
    void bootJava() {
        Object x = JavaApp.TASKS;
    }
}
",
        );

        // 7. Swift: top-level `let` table + `#selector(swiftNotify)` + `items.map(swiftParse)`.
        write_file(
            &repo,
            "swift/App.swift",
            "\
func swiftOpen() {}
func swiftNotify() {}
func swiftParse(_ x: Int) -> Int { return x }

let swiftHandlers = [swiftOpen]

func bootSwift(_ items: [Int]) {
    _ = swiftHandlers
    _ = #selector(swiftNotify)
    _ = items.map(swiftParse)
}
",
        );

        // 8. Zig: multi-line struct vtable + direct callback argument.
        write_file(
            &repo,
            "zig/app.zig",
            "\
const VTable = struct {
    wake: *const fn () void,
};

fn zigWake() void {}
fn zigLessThan() bool { return true; }
fn apply(_: *const fn () bool) void {}

const zig_vtable = VTable{
    .wake = zigWake,
};

pub fn bootZig() void {
    _ = zig_vtable;
    apply(zigLessThan);
}
",
        );

        // 9. Starlark: multi-line binding + single-quoted string false-positive guard.
        write_file(
            &repo,
            "bzl/defs.bzl",
            "\
def _star_impl(ctx):
    return []

def star_secret():
    return []

STAR_TABLE = [  # table
    _star_impl,
]

def boot_bzl():
    s = 'star_secret'
    return (STAR_TABLE, s)
",
        );

        run_git(&repo, &["add", "."]);
        run_git(&repo, &["commit", "-m", "head"]);

        let registry = test_registry();
        let patch_text = git_diff_u3(&repo, "HEAD~1", "HEAD").expect("git diff");
        let mut files = patch::parse_unified_diff(&patch_text, &registry);
        let out = build_diff_layers(
            &repo,
            &registry,
            &patch_text,
            &mut files,
            Some("HEAD"),
            Some("HEAD~1"),
            None,
            None,
        )
        .expect("build_diff_layers");

        let has_edge = |from_suffix: &str, to_suffix: &str| {
            out.functions_dag
                .edges
                .iter()
                .any(|edge| edge.from.ends_with(from_suffix) && edge.to.ends_with(to_suffix))
        };

        let has_via_table = |from_suffix: &str, table_suffix: &str, to_suffix: &str| {
            has_edge(from_suffix, table_suffix) && has_edge(table_suffix, to_suffix)
        };

        // 1. Rust
        assert!(
            has_via_table("Handle.make_waker", "::COMMENT_VTABLE", "::wake_a")
                && has_via_table("Handle.make_waker", "::COMMENT_VTABLE", "::wake_b"),
            "Rust trailing-comment COMMENT_VTABLE -> wake_a/wake_b missing; edges={:?}",
            out.functions_dag.edges
        );
        assert!(
            has_edge("Handle.make_waker", "::raw_cb"),
            "Rust callback after raw string r#\"...\"# missing"
        );
        assert!(
            has_via_table("Handle.make_waker", "::OWN_VTABLE", "Handle.on_self_wake"),
            "Rust Self::OWN_VTABLE -> Self::on_self_wake missing; edges={:?}",
            out.functions_dag.edges
        );

        // 2. Go
        assert!(
            has_via_table("app.BootGo", "::groupedRoutes", "app.handleGrouped"),
            "Go grouped var(...) route missing; edges={:?}",
            out.functions_dag.edges
        );
        assert!(
            has_via_table("app.BootGo", "::trailingHandler", "app.handleTrailing"),
            "Go trailing-comment var missing; edges={:?}",
            out.functions_dag.edges
        );

        // 3. Python
        assert!(
            has_edge("::setup_py", "::py_list_users"),
            "Python def with trailing comment missed body"
        );
        assert!(
            has_via_table("::setup_py", "::PY_ROUTES", "::py_ping"),
            "Python trailing-comment PY_ROUTES -> py_ping missing; edges={:?}",
            out.functions_dag.edges
        );
        assert!(
            !has_edge("::setup_py", "::py_secret"),
            "Python single-quoted string caused false edge"
        );
        assert!(
            !has_edge("::setup_py", "::py_shadow"),
            "Python local var shadow caused false edge"
        );

        // 4. TypeScript
        assert!(
            has_edge("TsApp.boot", "::tsListUsers"),
            "TS single-quoted route callback missing; edges={:?}",
            out.functions_dag.edges
        );
        assert!(
            has_via_table("TsApp.boot", "::TS_ROUTES", "::tsHealth")
                && has_via_table("TsApp.boot", "::TABLE", "::tsHealth"),
            "TS trailing-comment TS_ROUTES / TsApp.TABLE missing; edges={:?}",
            out.functions_dag.edges
        );
        assert!(
            !has_edge("TsApp.boot", "::tsSecret"),
            "TS single-quoted string caused false edge"
        );

        // 5. C++
        assert!(
            has_via_table("ns.boot_cpp", "::my_ns_ops", "ns.on_cpp_wake"),
            "C++ ns::Ops table with :: before = missing; edges={:?}",
            out.functions_dag.edges
        );
        assert!(
            has_edge("ns.boot_cpp", "ns.on_cpp_signal"),
            "C++ &on_cpp_signal callback missing"
        );

        // 6. Java
        assert!(
            has_via_table("JavaApp.bootJava", "::TASKS", "JavaApp.javaTask"),
            "Java JavaApp.TASKS -> JavaApp::javaTask missing; edges={:?}",
            out.functions_dag.edges
        );

        // 7. Swift
        assert!(
            has_via_table("::bootSwift", "::swiftHandlers", "::swiftOpen"),
            "Swift let table missing; edges={:?}",
            out.functions_dag.edges
        );
        assert!(
            has_edge("::bootSwift", "::swiftNotify"),
            "Swift #selector(swiftNotify) missing; edges={:?}",
            out.functions_dag.edges
        );
        assert!(
            has_edge("::bootSwift", "::swiftParse"),
            "Swift map(swiftParse) missing"
        );

        // 8. Zig
        assert!(
            has_via_table("::bootZig", "::zig_vtable", "::zigWake"),
            "Zig multi-line VTable missing; edges={:?}",
            out.functions_dag.edges
        );
        assert!(
            has_edge("::bootZig", "::zigLessThan"),
            "Zig callback missing"
        );

        // 9. Starlark
        assert!(
            has_via_table("::boot_bzl", "::STAR_TABLE", "::_star_impl"),
            "Starlark trailing-comment table missing; edges={:?}",
            out.functions_dag.edges
        );
        assert!(
            !has_edge("::boot_bzl", "::star_secret"),
            "Starlark single-quoted string caused false edge"
        );

        drop(fs::remove_dir_all(&repo));
    }
}
