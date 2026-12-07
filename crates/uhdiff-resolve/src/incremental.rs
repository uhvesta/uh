//! Push-driven incremental call/type resolution session ([`IncrementalSession`]) and stateless
//! incremental helper ([`incremental_resolve`]).

#![expect(
    clippy::exhaustive_structs,
    reason = "internal incremental resolution data types constructed across uhdiff crates"
)]

use core::iter;
use core::mem;
use core::num::NonZeroUsize;
use std::collections::hash_map::Entry;
use std::panic;
use std::sync::Mutex;
use std::thread;
use std::time::Instant;

use uhdiff_hir::edge::PossibleReason;
use uhdiff_hir::fx::{FxBuildHasher, FxHashMap, FxHashSet};
use uhdiff_hir::ids::{CallableId, FileId, TypeId};
use uhdiff_hir::language::Registry;
use uhdiff_index::dep::{
    DepIdKind, DepKey, IdRemap, TableTag, WorkspaceRemap, diff_workspace_dep_keys,
    propagate_type_hierarchy_dirty,
};
use uhdiff_index::{InPlaceSignatureDiff, IndexedCallable, Workspace, short_type_name};

use crate::calls::{self, RecordedFileResolution, ResolutionOutput, ResolvedEdge};

/// Summary of an incremental resolution pass against a previous recorded workspace.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[expect(
    clippy::module_name_repetitions,
    reason = "IncrementalStats is the canonical public type name"
)]
pub struct IncrementalStats {
    /// Total files in the new workspace.
    pub total_files: usize,
    /// Number of files re-resolved (edited + added + dependency-invalidated).
    pub dirty_files: usize,
    /// Number of files reused from the previous revision (with IDs remapped).
    pub reused_files: usize,
    /// Number of distinct [`DepKey`]s invalidated by the edit.
    pub changed_dep_keys: usize,
}

/// Phase-by-phase breakdown of an [`IncrementalSession::update`] call.
#[derive(Debug, Clone, Copy, Default)]
#[expect(
    clippy::module_name_repetitions,
    reason = "IncrementalTiming is the canonical public type name"
)]
pub struct IncrementalTiming {
    /// Time spent computing the 2-pointer delta `WorkspaceRemap` (ms).
    pub remap_ms: f64,
    /// Time spent diffing changed files + running the S3 type-hierarchy worklist (ms).
    pub diff_ms: f64,
    /// Time spent looking up dirty files in the inverted `dep_to_files` index (ms).
    pub lookup_ms: f64,
    /// Time spent re-resolving dirty files + remapping untouched files in-place (ms).
    pub resolve_ms: f64,
    /// Time spent incrementally updating override edges (ms).
    pub overrides_ms: f64,
    /// Time spent assembling the final `ResolutionOutput` (ms).
    pub assemble_ms: f64,
}

/// Runs push-driven incremental resolution from `old` to `new`.
///
/// Given `old_recorded` and `edited_paths` (files whose source bytes changed in `new`), returns
/// the finalized [`ResolutionOutput`], refreshed per-file recordings, and [`IncrementalStats`].
#[must_use]
#[expect(
    clippy::module_name_repetitions,
    clippy::implicit_hasher,
    reason = "public incremental entry point using workspace FxHashSet"
)]
pub fn incremental_resolve(
    old: &Workspace,
    old_recorded: &[RecordedFileResolution],
    new: &Workspace,
    registry: &Registry,
    edited_paths: &FxHashSet<String>,
) -> (
    ResolutionOutput,
    Vec<RecordedFileResolution>,
    IncrementalStats,
) {
    let remap = WorkspaceRemap::compute(old, new);
    let changed_deps = diff_workspace_dep_keys(old, new, &remap);

    let mut next_recorded: Vec<RecordedFileResolution> = Vec::with_capacity(new.files.len());
    let mut dirty_files: Vec<usize> = Vec::new();

    for (new_fidx, new_file) in new.files.iter().enumerate() {
        let Some(old_fid) = remap.files.map_new(new_file.id.0) else {
            dirty_files.push(new_fidx);
            next_recorded.push(RecordedFileResolution::default());
            continue;
        };
        let Ok(old_fidx) = usize::try_from(old_fid) else {
            dirty_files.push(new_fidx);
            next_recorded.push(RecordedFileResolution::default());
            continue;
        };
        let Some(prev) = old_recorded.get(old_fidx) else {
            dirty_files.push(new_fidx);
            next_recorded.push(RecordedFileResolution::default());
            continue;
        };
        let is_edited = edited_paths.contains(&new_file.rel_path);
        let is_dep_dirty = !is_edited
            && prev
                .deps
                .iter()
                .any(|dep_key| changed_deps.contains(dep_key));
        if is_edited || is_dep_dirty {
            dirty_files.push(new_fidx);
            next_recorded.push(RecordedFileResolution::default());
            continue;
        }
        let mut remapped_ok = true;
        let mut remapped_out = ResolutionOutput::default();
        remapped_out.edges.reserve(prev.output.edges.len());
        for edge in &prev.output.edges {
            if let (Some(new_from), Some(new_to)) = (
                remap.callables.map_old(edge.from.0),
                remap.callables.map_old(edge.to.0),
            ) {
                let mut next_edge = edge.clone();
                next_edge.from = CallableId(new_from);
                next_edge.to = CallableId(new_to);
                remapped_out.edges.push(next_edge);
            } else {
                remapped_ok = false;
                break;
            }
        }
        if remapped_ok {
            remapped_out.externals.reserve(prev.output.externals.len());
            for ext in &prev.output.externals {
                if let Some(new_from) = remap.callables.map_old(ext.from.0) {
                    let mut next_ext = ext.clone();
                    next_ext.from = CallableId(new_from);
                    remapped_out.externals.push(next_ext);
                } else {
                    remapped_ok = false;
                    break;
                }
            }
        }
        if remapped_ok {
            remapped_out.unresolved.clone_from(&prev.output.unresolved);
            remapped_out.opaque.clone_from(&prev.output.opaque);
        }
        if remapped_ok {
            let mut remapped_deps = Vec::with_capacity(prev.deps.len());
            for &dep_key in &prev.deps {
                if let Some(next_key) = dep_key.remap(&remap) {
                    remapped_deps.push(next_key);
                }
            }
            next_recorded.push(RecordedFileResolution {
                output: remapped_out,
                deps: remapped_deps,
            });
        } else {
            dirty_files.push(new_fidx);
            next_recorded.push(RecordedFileResolution::default());
        }
    }

    let total_files = new.files.len();
    let dirty_count = dirty_files.len();
    let out = calls::resolve_dirty_files_recording(new, registry, &dirty_files, &mut next_recorded);
    let stats = IncrementalStats {
        total_files,
        dirty_files: dirty_count,
        reused_files: total_files.saturating_sub(dirty_count),
        changed_dep_keys: changed_deps.len(),
    };
    (out, next_recorded, stats)
}

/// Number of pure-`FileId` (`hash == 0`) table tags stored in direct-indexed buckets.
const FILE_TAG_COUNT: usize = 5;

/// Number of pure-`TypeId` (`hash == 0`) table tags stored in direct-indexed buckets.
const TYPE_TAG_COUNT: usize = 7;

/// Maps a pure-`FileId` [`TableTag`] (`hash == 0`) to its direct-indexed slot.
#[inline]
#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "only pure FileId table tags use direct-indexed buckets; all other tags return None"
)]
const fn file_tag_slot(tag: TableTag) -> Option<usize> {
    match tag {
        TableTag::File => Some(0),
        TableTag::ModParents => Some(1),
        TableTag::ImportTarget => Some(2),
        TableTag::TypesByFile => Some(3),
        TableTag::CallablesByFile => Some(4),
        _ => None,
    }
}

/// Maps a pure-`TypeId` [`TableTag`] (`hash == 0`) to its direct-indexed slot.
#[inline]
#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "only pure TypeId table tags use direct-indexed buckets; all other tags return None"
)]
const fn type_tag_slot(tag: TableTag) -> Option<usize> {
    match tag {
        TableTag::Type => Some(0),
        TableTag::MethodsOfType => Some(1),
        TableTag::TypeBases => Some(2),
        TableTag::Subtypes => Some(3),
        TableTag::InterfaceImplIds => Some(4),
        TableTag::InterfaceMethodSet => Some(5),
        TableTag::ImplDefaultInterfaces => Some(6),
        _ => None,
    }
}

/// Remaps a single `Vec<FileId>` bucket in-place using `file_remap`, skipping prefix IDs.
#[inline]
fn remap_file_id_bucket(fids: &mut Vec<FileId>, file_remap: &IdRemap) {
    let first_shifted = file_remap.first_shifted();
    fids.retain_mut(|fid| {
        if fid.0 < first_shifted {
            return true;
        }
        file_remap.map_old(fid.0).is_some_and(|nf| {
            *fid = FileId(nf);
            true
        })
    });
}

/// Remaps a direct-indexed `Vec<Vec<FileId>>` table when its key ID space and/or `FileId` space
/// shifted.
fn remap_direct_dep_table(
    table: &mut Vec<Vec<FileId>>,
    key_remap: &IdRemap,
    file_remap: &IdRemap,
    new_len: usize,
) {
    if table.is_empty() {
        return;
    }
    if !key_remap.is_identity() {
        *table = key_remap.remap_vec(mem::take(table), new_len);
    }
    if !file_remap.is_identity() {
        for fids in table.iter_mut() {
            if !fids.is_empty() {
                remap_file_id_bucket(fids, file_remap);
            }
        }
    }
}

/// Remaps an ID-keyed string `FxHashMap<DepKey, Vec<FileId>>` when its key ID space and/or
/// `FileId` space shifted.
#[expect(
    clippy::iter_over_hash_type,
    reason = "rebuilding or retaining FxHashMap entries is order-independent"
)]
fn remap_dep_hash_map(
    map: &mut FxHashMap<DepKey, Vec<FileId>>,
    key_remap: &IdRemap,
    file_remap: &IdRemap,
    full_remap: &WorkspaceRemap,
) {
    if map.is_empty() {
        return;
    }
    if key_remap.is_identity() {
        if !file_remap.is_identity() {
            map.retain(|_, fids| {
                remap_file_id_bucket(fids, file_remap);
                !fids.is_empty()
            });
        }
        return;
    }
    let old_map = mem::take(map);
    let mut next_map: FxHashMap<DepKey, Vec<FileId>> =
        FxHashMap::with_capacity_and_hasher(old_map.len(), FxBuildHasher::default());
    let files_identity = file_remap.is_identity();
    for (dep_key, mut fids) in old_map {
        let Some(next_key) = dep_key.remap(full_remap) else {
            continue;
        };
        if !files_identity {
            remap_file_id_bucket(&mut fids, file_remap);
            if fids.is_empty() {
                continue;
            }
        }
        match next_map.entry(next_key) {
            Entry::Vacant(slot) => {
                let _: &mut Vec<FileId> = slot.insert(fids);
            }
            Entry::Occupied(mut slot) => {
                let dest = slot.get_mut();
                for fid in fids {
                    if !dest.contains(&fid) {
                        dest.push(fid);
                    }
                }
            }
        }
    }
    *map = next_map;
}

/// Split inverted dependency index (`DepKey -> Vec<FileId>`).
///
/// Stores entity-ID-keyed dependencies in direct-indexed `Vec<Vec<FileId>>` tables and partitions
/// string-keyed maps by embedded entity ID space so non-shifting ID spaces perform zero remap or
/// re-hashing work on incremental updates.
#[derive(Debug, Default)]
pub struct DepIndex {
    /// String-only and global `DepKey`s (`DepIdKind::None`). Keys never shift.
    strings: FxHashMap<DepKey, Vec<FileId>>,
    /// Pure `FileId`-keyed tables (`File`, `ModParents`, `ImportTarget`, `TypesByFile`,
    /// `CallablesByFile`), lazily sized per tag.
    files: [Vec<Vec<FileId>>; FILE_TAG_COUNT],
    /// `(FileId, str)`-keyed tables (`TypesByFileShort`, `BindingsByFileName`).
    file_strings: FxHashMap<DepKey, Vec<FileId>>,
    /// Pure `TypeId`-keyed tables (`Type`, `MethodsOfType`, `TypeBases`, `Subtypes`,
    /// `InterfaceImplIds`, `InterfaceMethodSet`, `ImplDefaultInterfaces`), lazily sized per tag.
    types: [Vec<Vec<FileId>>; TYPE_TAG_COUNT],
    /// `(TypeId, str)`-keyed tables (`TypeMethods`, `ForeignImpls`).
    type_strings: FxHashMap<DepKey, Vec<FileId>>,
    /// Pure `CallableId`-keyed table (`TableTag::Callable`).
    callables: Vec<Vec<FileId>>,
}

impl DepIndex {
    /// Returns a mutable reference to the `Vec<FileId>` bucket for `key`, growing direct-indexed
    /// tables on demand.
    #[inline]
    fn bucket_mut(&mut self, key: DepKey) -> &mut Vec<FileId> {
        if key.hash == 0 {
            if key.tag == TableTag::Callable
                && let Ok(idx) = usize::try_from(key.id)
            {
                if idx >= self.callables.len() {
                    self.callables.resize_with(idx.saturating_add(1), Vec::new);
                }
                if let Some(bucket) = self.callables.get_mut(idx) {
                    return bucket;
                }
            }
            if let Some(slot) = file_tag_slot(key.tag)
                && let Ok(idx) = usize::try_from(key.id)
                && let Some(table) = self.files.get_mut(slot)
            {
                if idx >= table.len() {
                    table.resize_with(idx.saturating_add(1), Vec::new);
                }
                if let Some(bucket) = table.get_mut(idx) {
                    return bucket;
                }
            }
            if let Some(slot) = type_tag_slot(key.tag)
                && let Ok(idx) = usize::try_from(key.id)
                && let Some(table) = self.types.get_mut(slot)
            {
                if idx >= table.len() {
                    table.resize_with(idx.saturating_add(1), Vec::new);
                }
                if let Some(bucket) = table.get_mut(idx) {
                    return bucket;
                }
            }
        }
        match key.tag.id_kind() {
            DepIdKind::None | DepIdKind::Callable => self.strings.entry(key).or_default(),
            DepIdKind::File => self.file_strings.entry(key).or_default(),
            DepIdKind::Type => self.type_strings.entry(key).or_default(),
        }
    }

    /// Inserts `(key, fid)` during initial monotonic build (no duplicate check needed because
    /// files are visited in ascending `FileId` order and each file's `deps` is deduplicated).
    #[inline]
    fn insert_build(&mut self, key: DepKey, fid: FileId) {
        self.bucket_mut(key).push(fid);
    }

    /// Inserts `(key, fid)` deduplicating against existing entries in the bucket.
    #[inline]
    fn insert_unique(&mut self, key: DepKey, fid: FileId) {
        let bucket = self.bucket_mut(key);
        if !bucket.contains(&fid) {
            bucket.push(fid);
        }
    }

    /// Looks up all `FileId`s that recorded a dependency on `key`.
    #[must_use]
    #[inline]
    pub fn get(&self, key: &DepKey) -> &[FileId] {
        if key.hash == 0 {
            if key.tag == TableTag::Callable {
                return usize::try_from(key.id)
                    .ok()
                    .and_then(|idx| self.callables.get(idx))
                    .map_or(&[], Vec::as_slice);
            }
            if let Some(slot) = file_tag_slot(key.tag) {
                return usize::try_from(key.id)
                    .ok()
                    .and_then(|idx| self.files.get(slot)?.get(idx))
                    .map_or(&[], Vec::as_slice);
            }
            if let Some(slot) = type_tag_slot(key.tag) {
                return usize::try_from(key.id)
                    .ok()
                    .and_then(|idx| self.types.get(slot)?.get(idx))
                    .map_or(&[], Vec::as_slice);
            }
        }
        let map = match key.tag.id_kind() {
            DepIdKind::None | DepIdKind::Callable => &self.strings,
            DepIdKind::File => &self.file_strings,
            DepIdKind::Type => &self.type_strings,
        };
        map.get(key).map_or(&[], Vec::as_slice)
    }

    /// Remaps only the partitions whose key or value ID space actually shifted.
    fn remap(
        &mut self,
        remap: &WorkspaceRemap,
        new_files: usize,
        new_types: usize,
        new_callables: usize,
    ) {
        let files_shifted = !remap.files.is_identity();
        let types_shifted = !remap.types.is_identity();
        let callables_shifted = !remap.callables.is_identity();

        if files_shifted {
            self.strings.retain(|_, fids| {
                remap_file_id_bucket(fids, &remap.files);
                !fids.is_empty()
            });
            for table in &mut self.files {
                remap_direct_dep_table(table, &remap.files, &remap.files, new_files);
            }
            remap_dep_hash_map(&mut self.file_strings, &remap.files, &remap.files, remap);
        }
        if types_shifted || files_shifted {
            for table in &mut self.types {
                remap_direct_dep_table(table, &remap.types, &remap.files, new_types);
            }
            remap_dep_hash_map(&mut self.type_strings, &remap.types, &remap.files, remap);
        }
        if callables_shifted || files_shifted {
            remap_direct_dep_table(
                &mut self.callables,
                &remap.callables,
                &remap.files,
                new_callables,
            );
        }
    }
}

/// Remaps cached `CallableId`s in untouched `per_file` edges and externals in-place (in parallel
/// for large workspaces), returning any file indices whose edges referenced a deleted callable.
fn remap_per_file_callables(
    per_file: &mut [RecordedFileResolution],
    dirty_mask: &[bool],
    callables: &IdRemap,
) -> Vec<usize> {
    let first_shifted = callables.first_shifted();
    let remap_slice = |base_fidx: usize, slice: &mut [RecordedFileResolution]| -> Vec<usize> {
        let mut extra_dirty = Vec::new();
        for (offset, rec) in slice.iter_mut().enumerate() {
            let fidx = base_fidx.saturating_add(offset);
            if dirty_mask.get(fidx).copied().unwrap_or(false) {
                continue;
            }
            if rec.output.edges.is_empty() && rec.output.externals.is_empty() {
                continue;
            }
            let mut ok = true;
            let mut last_from_old = u32::MAX;
            let mut last_from_new = u32::MAX;
            for edge in &mut rec.output.edges {
                if edge.from.0 >= first_shifted {
                    if edge.from.0 == last_from_old {
                        edge.from = CallableId(last_from_new);
                    } else if let Some(nf) = callables.map_old(edge.from.0) {
                        last_from_old = edge.from.0;
                        last_from_new = nf;
                        edge.from = CallableId(nf);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if edge.to.0 >= first_shifted {
                    if let Some(nt) = callables.map_old(edge.to.0) {
                        edge.to = CallableId(nt);
                    } else {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                for ext in &mut rec.output.externals {
                    if ext.from.0 >= first_shifted {
                        if ext.from.0 == last_from_old {
                            ext.from = CallableId(last_from_new);
                        } else if let Some(nf) = callables.map_old(ext.from.0) {
                            last_from_old = ext.from.0;
                            last_from_new = nf;
                            ext.from = CallableId(nf);
                        } else {
                            ok = false;
                            break;
                        }
                    }
                }
            }
            if !ok {
                extra_dirty.push(fidx);
            }
        }
        extra_dirty
    };

    let workers = thread::available_parallelism().map_or(1, NonZeroUsize::get);
    if workers <= 1 || per_file.len() < 256 {
        return remap_slice(0, per_file);
    }

    let chunk_size = per_file
        .len()
        .div_ceil(workers.saturating_mul(8))
        .clamp(64, 512);
    let work = Mutex::new(per_file.chunks_mut(chunk_size).enumerate());
    thread::scope(|scope| {
        let work_ref = &work;
        let handles: Vec<_> = iter::repeat_with(|| {
            scope.spawn(move || {
                let mut local_dirty = Vec::new();
                loop {
                    let next_item = work_ref.lock().ok().and_then(|mut guard| guard.next());
                    let Some((chunk_idx, chunk)) = next_item else {
                        break;
                    };
                    let base_fidx = chunk_idx.saturating_mul(chunk_size);
                    local_dirty.extend(remap_slice(base_fidx, chunk));
                }
                local_dirty
            })
        })
        .take(workers)
        .collect();
        let mut extra_dirty = Vec::new();
        for handle in handles {
            extra_dirty.extend(
                handle
                    .join()
                    .unwrap_or_else(|payload| panic::resume_unwind(payload)),
            );
        }
        extra_dirty
    })
}

/// Push-driven incremental resolution session.
///
/// Maintains the split inverted dependency index ([`DepIndex`]), in-place per-file
/// resolution outputs, and per-callable cached override lists across edits, file
/// additions/deletions, and Base/Head PR forks.
#[derive(Debug)]
#[expect(
    clippy::module_name_repetitions,
    reason = "IncrementalSession is the canonical public session type name"
)]
pub struct IncrementalSession {
    /// Per-file call-site resolution outputs (indexed by `FileId::idx`; `deps` is drained into
    /// `dep_to_files` after indexing so untouched files never retain or remap redundant `DepKey`s).
    pub per_file: Vec<RecordedFileResolution>,
    /// Split inverted dependency index (`DepKey -> Vec<FileId>`) for O(`changed_deps`) invalidation.
    pub dep_to_files: DepIndex,
    /// Per-callable cached `overrides_of` results (indexed by `CallableId::idx`).
    pub cached_overrides: Vec<Vec<(CallableId, Option<PossibleReason>)>>,
    /// Materialized chained `DispatchKind::Override` edges.
    pub override_edges: Vec<ResolvedEdge>,
    /// Materialized generated-service edges.
    pub generated_edges: Vec<ResolvedEdge>,
}

/// Intermediate plan returned by [`IncrementalSession::prepare_demand_driven_update`].
///
/// Names the exact minimal set of dirty files whose call bodies must be hydrated before calling
/// [`IncrementalSession::finish_demand_driven_update`].
#[derive(Debug)]
#[expect(
    clippy::partial_pub_fields,
    reason = "exposes dirty_files and changed_dep_keys while keeping internal plan state private"
)]
pub struct DemandDrivenPlan {
    /// Sorted, deduplicated indices into `new.files` that must be re-resolved (edited + added +
    /// invalidated `DepKey` dependents + any files whose remapped edges pointed to deleted items).
    pub dirty_files: Vec<usize>,
    /// Number of distinct [`DepKey`]s invalidated by this revision.
    pub changed_dep_keys: usize,
    /// Computed 2-pointer delta remap from `old` to `new`.
    remap: WorkspaceRemap,
    /// Callables whose override sets must be recomputed.
    override_dirty_callables: FxHashSet<CallableId>,
    /// Whether any type hierarchy or override-affecting signature changed.
    hierarchy_changed: bool,
    /// Whether any of `files`, `types`, or `callables` ID spaces shifted.
    any_id_shifted: bool,
    /// Timing accumulated during the planning phase (`remap_ms`, `diff_ms`, `lookup_ms`, plus
    /// per-file remap portion of `resolve_ms`).
    timing: IncrementalTiming,
}

impl IncrementalSession {
    /// Builds an initial [`IncrementalSession`] from `ws` by running recorded resolution,
    /// building the inverted `DepKey -> Vec<FileId>` index, and caching per-callable overrides.
    #[must_use]
    pub fn build(ws: &Workspace, registry: &Registry) -> (Self, ResolutionOutput) {
        let (_, mut per_file) = calls::resolve_all_recording(ws, registry);
        let cached_overrides = calls::compute_all_overrides(ws, registry);
        let override_edges = calls::chain_override_edges(ws, &cached_overrides);
        let generated_edges = calls::compute_generated_service_edges(ws, registry);
        let out =
            calls::assemble_resolution_output(ws, &per_file, &generated_edges, &override_edges);

        let mut dep_to_files = DepIndex {
            callables: vec![Vec::new(); ws.callables.len()],
            ..DepIndex::default()
        };
        if let Some(file_slot) = dep_to_files.files.get_mut(0) {
            *file_slot = vec![Vec::new(); ws.files.len()];
        }
        for (fidx, rec) in per_file.iter_mut().enumerate() {
            let fid = FileId(u32::try_from(fidx).unwrap_or(u32::MAX));
            for dep_key in mem::take(&mut rec.deps) {
                dep_to_files.insert_build(dep_key, fid);
            }
        }

        (
            Self {
                per_file,
                dep_to_files,
                cached_overrides,
                override_edges,
                generated_edges,
            },
            out,
        )
    }

    /// Applies an incremental revision from `old` to `new` given `edited_paths`, mutating this
    /// session in-place with O(`changed_files`) diffing, O(`changed_deps`) inverted invalidation,
    /// zero-clone untouched file reuse, and incremental override recomputation.
    #[must_use]
    pub fn update(
        &mut self,
        old: &Workspace,
        new: &Workspace,
        registry: &Registry,
        edited_paths: &FxHashSet<String>,
    ) -> (ResolutionOutput, IncrementalStats, IncrementalTiming) {
        let plan = self.prepare_demand_driven_update(old, new, edited_paths);
        self.finish_demand_driven_update(new, registry, plan)
    }

    /// Phase 1 of demand-driven incremental resolution (Declaration-Skeleton safe):
    ///
    /// Computes the 2-pointer delta remap, diffs only edited/added/deleted declarations, runs the
    /// S3 type-hierarchy worklist, queries the inverted `DepKey -> Vec<FileId>` index, and remaps
    /// untouched files' cached outputs in-place. Never reads `old.calls` or `new.calls`, so `old`
    /// and `new` may be compact declaration-skeleton workspaces.
    ///
    /// Callers may lazily hydrate call bodies into `new` ONLY for `plan.dirty_files` before
    /// invoking [`Self::finish_demand_driven_update`].
    #[must_use]
    #[expect(
        clippy::cognitive_complexity,
        clippy::too_many_lines,
        clippy::float_arithmetic,
        clippy::iter_over_hash_type,
        reason = "orchestrates delta remap, S3 hierarchy worklist, inverted lookup, and untouched per-file remap"
    )]
    pub fn prepare_demand_driven_update(
        &mut self,
        old: &Workspace,
        new: &Workspace,
        edited_paths: &FxHashSet<String>,
    ) -> DemandDrivenPlan {
        let mut timing = IncrementalTiming::default();

        // 1. 2-pointer delta remap (zero hashing for untouched files).
        let t_remap = Instant::now();
        let (remap, deleted_files, added_files, edited_pairs) =
            WorkspaceRemap::compute_delta(old, new, edited_paths);
        timing.remap_ms = t_remap.elapsed().as_secs_f64() * 1e3_f64;

        // 2. Delta diff ONLY over deleted, added, and edited files + S3 type-hierarchy worklist.
        let t_diff = Instant::now();
        let mut changed_deps: FxHashSet<DepKey> = FxHashSet::default();
        let mut old_seed_types: Vec<TypeId> = Vec::new();
        let mut new_seed_types: Vec<TypeId> = Vec::new();
        let mut override_dirty_callables: FxHashSet<CallableId> = FxHashSet::default();
        let mut hierarchy_changed = false;

        let mark_callable_dep = |ws: &Workspace,
                                 callable: &IndexedCallable,
                                 old_cid_opt: Option<u32>,
                                 remap_opt: Option<&IdRemap>,
                                 out_deps: &mut FxHashSet<DepKey>| {
            if let Some(old_cid) = old_cid_opt {
                let _: bool = out_deps.insert(DepKey::from_u32(TableTag::Callable, old_cid));
            }
            let _: bool =
                out_deps.insert(DepKey::from_str(TableTag::CallablesByName, &callable.name));
            let _: bool = out_deps.insert(DepKey::from_str(
                TableTag::DefaultMethodNames,
                &callable.name,
            ));
            let _: bool = out_deps.insert(DepKey::from_str(
                TableTag::WorkspaceTraitMethods,
                &callable.name,
            ));
            let _: bool = out_deps.insert(DepKey::from_str(
                TableTag::ExternalExtensionMethods,
                &callable.name,
            ));
            if let Some(owner) = callable.owner_type.as_deref() {
                let _: bool = out_deps.insert(DepKey::from_str_pair(
                    TableTag::CallablesByOwnerMethod,
                    owner,
                    &callable.name,
                ));
                for &tid in ws.types_named(owner).unwrap_or(&[]) {
                    let key_tid = remap_opt.map_or(Some(tid.0), |rm| rm.map_new(tid.0));
                    if let Some(raw) = key_tid {
                        let _: bool = out_deps.insert(DepKey::from_u32_str(
                            TableTag::TypeMethods,
                            raw,
                            &callable.name,
                        ));
                        let _: bool =
                            out_deps.insert(DepKey::from_u32(TableTag::MethodsOfType, raw));
                    }
                }
            }
        };

        // 2a. Deleted files.
        for &old_fidx in &deleted_files {
            let Some(of) = old.files.get(old_fidx) else {
                continue;
            };
            hierarchy_changed = true;
            let old_fid = of.id.0;
            let _: bool = changed_deps.insert(DepKey::from_u32(TableTag::File, old_fid));
            let _: bool = changed_deps.insert(DepKey::from_u32(TableTag::ImportTarget, old_fid));
            let _: bool = changed_deps.insert(DepKey::from_u32(TableTag::TypesByFile, old_fid));
            let _: bool = changed_deps.insert(DepKey::from_u32(TableTag::CallablesByFile, old_fid));
            let _: bool = changed_deps.insert(DepKey::from_u32(TableTag::ModParents, old_fid));
            let _: bool =
                changed_deps.insert(DepKey::from_str(TableTag::FilesByPath, &of.rel_path));
            let _: bool = changed_deps.insert(DepKey::from_str(TableTag::FilesByDir, &of.dir_path));
            let _: bool = changed_deps.insert(DepKey::from_str(TableTag::TypesByDir, &of.dir_path));
            let _: bool =
                changed_deps.insert(DepKey::from_str(TableTag::CallablesByDir, &of.dir_path));
            if of.language_id == "swift" {
                for imp in &of.imports {
                    let _: bool = changed_deps
                        .insert(DepKey::from_str(TableTag::SwiftModuleImporters, &imp.path));
                }
            }
            for &tid in old
                .types_by_file
                .get(old_fidx)
                .map_or(&[][..], Vec::as_slice)
            {
                old_seed_types.push(tid);
                if let Some(ty) = old.types.get(tid.idx()) {
                    let _: bool = changed_deps.insert(DepKey::from_u32(TableTag::Type, tid.0));
                    let _: bool =
                        changed_deps.insert(DepKey::from_str(TableTag::TypesByName, &ty.name));
                    let _: bool = changed_deps.insert(DepKey::from_str(
                        TableTag::TypesByShortName,
                        short_type_name(&ty.name),
                    ));
                }
            }
            for &cid in old
                .callables_by_file
                .get(old_fidx)
                .map_or(&[][..], Vec::as_slice)
            {
                if let Some(callable) = old.callables.get(cid.idx()) {
                    mark_callable_dep(old, callable, Some(cid.0), None, &mut changed_deps);
                }
            }
            if let Some(map) = old.bindings_by_file_name.get(old_fidx) {
                for name in map.keys() {
                    let _: bool =
                        changed_deps.insert(DepKey::from_str(TableTag::GlobalsByName, name));
                }
            }
        }

        // 2b. Added files.
        for &new_fidx in &added_files {
            let Some(nf) = new.files.get(new_fidx) else {
                continue;
            };
            let _: bool =
                changed_deps.insert(DepKey::from_str(TableTag::FilesByPath, &nf.rel_path));
            let _: bool = changed_deps.insert(DepKey::from_str(TableTag::FilesByDir, &nf.dir_path));
            let _: bool = changed_deps.insert(DepKey::from_str(TableTag::TypesByDir, &nf.dir_path));
            let _: bool =
                changed_deps.insert(DepKey::from_str(TableTag::CallablesByDir, &nf.dir_path));
            if nf.language_id == "swift" {
                for imp in &nf.imports {
                    let _: bool = changed_deps
                        .insert(DepKey::from_str(TableTag::SwiftModuleImporters, &imp.path));
                }
            }
            let added_types = new
                .types_by_file
                .get(new_fidx)
                .map_or(&[][..], Vec::as_slice);
            let added_callables = new
                .callables_by_file
                .get(new_fidx)
                .map_or(&[][..], Vec::as_slice);
            if !added_types.is_empty() || !added_callables.is_empty() {
                hierarchy_changed = true;
            }
            for &tid in added_types {
                new_seed_types.push(tid);
                if let Some(ty) = new.types.get(tid.idx()) {
                    let _: bool =
                        changed_deps.insert(DepKey::from_str(TableTag::TypesByName, &ty.name));
                    let _: bool = changed_deps.insert(DepKey::from_str(
                        TableTag::TypesByShortName,
                        short_type_name(&ty.name),
                    ));
                }
            }
            for &cid in added_callables {
                let _: bool = override_dirty_callables.insert(cid);
                if let Some(callable) = new.callables.get(cid.idx()) {
                    mark_callable_dep(new, callable, None, Some(&remap.types), &mut changed_deps);
                }
            }
            if let Some(map) = new.bindings_by_file_name.get(new_fidx) {
                for name in map.keys() {
                    let _: bool =
                        changed_deps.insert(DepKey::from_str(TableTag::GlobalsByName, name));
                }
            }
        }

        // 2c. Edited files.
        for &(old_fidx, new_fidx) in &edited_pairs {
            let (Some(of), Some(nf)) = (old.files.get(old_fidx), new.files.get(new_fidx)) else {
                continue;
            };
            let imports_changed = of.imports.len() != nf.imports.len()
                || of.imports.iter().zip(&nf.imports).any(|(left, right)| {
                    left.path != right.path
                        || left.symbol != right.symbol
                        || left.alias != right.alias
                        || left.is_glob != right.is_glob
                });
            if imports_changed
                || of.os_tags != nf.os_tags
                || of.package != nf.package
                || of.module != nf.module
                || of.is_test != nf.is_test
                || of.mod_decls.len() != nf.mod_decls.len()
            {
                let _: bool = changed_deps.insert(DepKey::from_u32(TableTag::File, of.id.0));
                let _: bool =
                    changed_deps.insert(DepKey::from_u32(TableTag::ImportTarget, of.id.0));
                let _: bool = changed_deps.insert(DepKey::from_u32(TableTag::ModParents, of.id.0));
                if of.language_id == "swift" {
                    for imp in of.imports.iter().chain(&nf.imports) {
                        let _: bool = changed_deps
                            .insert(DepKey::from_str(TableTag::SwiftModuleImporters, &imp.path));
                    }
                }
            }

            // Diff types in this edited file.
            for &ot in old
                .types_by_file
                .get(old_fidx)
                .map_or(&[][..], Vec::as_slice)
            {
                let Some(old_ty) = old.types.get(ot.idx()) else {
                    continue;
                };
                let Some(nt_raw) = remap.types.map_old(ot.0) else {
                    hierarchy_changed = true;
                    old_seed_types.push(ot);
                    let _: bool = changed_deps.insert(DepKey::from_u32(TableTag::Type, ot.0));
                    let _: bool =
                        changed_deps.insert(DepKey::from_u32(TableTag::TypesByFile, of.id.0));
                    let _: bool =
                        changed_deps.insert(DepKey::from_str(TableTag::TypesByDir, &of.dir_path));
                    let _: bool =
                        changed_deps.insert(DepKey::from_str(TableTag::TypesByName, &old_ty.name));
                    let _: bool = changed_deps.insert(DepKey::from_str(
                        TableTag::TypesByShortName,
                        short_type_name(&old_ty.name),
                    ));
                    continue;
                };
                let Ok(nt_idx) = usize::try_from(nt_raw) else {
                    continue;
                };
                let Some(new_ty) = new.types.get(nt_idx) else {
                    continue;
                };
                let fields_changed = old_ty.fields.len() != new_ty.fields.len()
                    || old_ty
                        .fields
                        .iter()
                        .zip(&new_ty.fields)
                        .any(|(left, right)| {
                            left.name != right.name || left.type_name != right.type_name
                        });
                if fields_changed
                    || old_ty.kind != new_ty.kind
                    || old_ty.type_params != new_ty.type_params
                    || old_ty.methods != new_ty.methods
                    || old_ty.alias_target != new_ty.alias_target
                    || old_ty.is_test != new_ty.is_test
                    || old_ty.namespace != new_ty.namespace
                {
                    hierarchy_changed = true;
                    old_seed_types.push(ot);
                    new_seed_types.push(TypeId(nt_raw));
                    let _: bool = changed_deps.insert(DepKey::from_u32(TableTag::Type, ot.0));
                    let _: bool =
                        changed_deps.insert(DepKey::from_str(TableTag::TypesByName, &old_ty.name));
                    let _: bool = changed_deps.insert(DepKey::from_str(
                        TableTag::TypesByShortName,
                        short_type_name(&old_ty.name),
                    ));
                }
            }
            for &nt in new
                .types_by_file
                .get(new_fidx)
                .map_or(&[][..], Vec::as_slice)
            {
                if remap.types.map_new(nt.0).is_none() {
                    hierarchy_changed = true;
                    new_seed_types.push(nt);
                    let _: bool =
                        changed_deps.insert(DepKey::from_u32(TableTag::TypesByFile, of.id.0));
                    let _: bool =
                        changed_deps.insert(DepKey::from_str(TableTag::TypesByDir, &nf.dir_path));
                    if let Some(ty) = new.types.get(nt.idx()) {
                        let _: bool =
                            changed_deps.insert(DepKey::from_str(TableTag::TypesByName, &ty.name));
                        let _: bool = changed_deps.insert(DepKey::from_str(
                            TableTag::TypesByShortName,
                            short_type_name(&ty.name),
                        ));
                    }
                }
            }

            // Diff callables in this edited file.
            for &oc in old
                .callables_by_file
                .get(old_fidx)
                .map_or(&[][..], Vec::as_slice)
            {
                let Some(old_c) = old.callables.get(oc.idx()) else {
                    continue;
                };
                let Some(nc_raw) = remap.callables.map_old(oc.0) else {
                    hierarchy_changed = true;
                    let _: bool =
                        changed_deps.insert(DepKey::from_u32(TableTag::CallablesByFile, of.id.0));
                    mark_callable_dep(old, old_c, Some(oc.0), None, &mut changed_deps);
                    if let Some(owner) = old_c.owner_type.as_deref() {
                        old_seed_types.extend(old.types_named(owner).unwrap_or(&[]));
                    }
                    continue;
                };
                let Ok(nc_idx) = usize::try_from(nc_raw) else {
                    continue;
                };
                let Some(new_c) = new.callables.get(nc_idx) else {
                    continue;
                };
                let override_sig_changed = old_c.kind != new_c.kind
                    || old_c.owner_type != new_c.owner_type
                    || old_c.type_params != new_c.type_params
                    || old_c.param_types != new_c.param_types
                    || old_c.is_static != new_c.is_static
                    || old_c.visibility != new_c.visibility
                    || old_c.is_final != new_c.is_final
                    || old_c.is_virtual != new_c.is_virtual
                    || old_c.has_body != new_c.has_body
                    || old_c.is_declaration != new_c.is_declaration
                    || old_c.implements != new_c.implements;
                let any_sig_changed = override_sig_changed
                    || old_c.return_types != new_c.return_types
                    || old_c.is_test != new_c.is_test
                    || old_c.is_property != new_c.is_property
                    || old_c.consumes_self != new_c.consumes_self
                    || old_c.is_variadic != new_c.is_variadic
                    || old_c.optional_params != new_c.optional_params
                    || old_c.param_labels != new_c.param_labels;
                if any_sig_changed {
                    mark_callable_dep(old, old_c, Some(oc.0), None, &mut changed_deps);
                }
                if override_sig_changed {
                    hierarchy_changed = true;
                    let _: bool = override_dirty_callables.insert(CallableId(nc_raw));
                    if let Some(owner) = old_c.owner_type.as_deref() {
                        old_seed_types.extend(old.types_named(owner).unwrap_or(&[]));
                    }
                    if let Some(owner) = new_c.owner_type.as_deref() {
                        new_seed_types.extend(new.types_named(owner).unwrap_or(&[]));
                    }
                }
            }
            for &nc in new
                .callables_by_file
                .get(new_fidx)
                .map_or(&[][..], Vec::as_slice)
            {
                if remap.callables.map_new(nc.0).is_none() {
                    hierarchy_changed = true;
                    let _: bool = override_dirty_callables.insert(nc);
                    let _: bool =
                        changed_deps.insert(DepKey::from_u32(TableTag::CallablesByFile, of.id.0));
                    if let Some(new_c) = new.callables.get(nc.idx()) {
                        mark_callable_dep(new, new_c, None, Some(&remap.types), &mut changed_deps);
                        if let Some(owner) = new_c.owner_type.as_deref() {
                            new_seed_types.extend(new.types_named(owner).unwrap_or(&[]));
                        }
                    }
                }
            }

            // Diff global bindings declared in this edited file.
            let old_file_globals = old.bindings_by_file_name.get(old_fidx);
            let new_file_globals = new.bindings_by_file_name.get(new_fidx);
            if let Some(omap) = old_file_globals {
                for (name, idxs) in omap {
                    let old_g: Vec<_> = idxs
                        .iter()
                        .filter_map(|&idx| old.bindings.get(idx))
                        .filter(|binding| binding.enclosing_callable.is_none())
                        .map(|binding| &binding.source)
                        .collect();
                    let new_g: Vec<_> = new_file_globals
                        .and_then(|nmap| nmap.get(name))
                        .into_iter()
                        .flatten()
                        .filter_map(|&idx| new.bindings.get(idx))
                        .filter(|binding| binding.enclosing_callable.is_none())
                        .map(|binding| &binding.source)
                        .collect();
                    if old_g != new_g {
                        let _: bool =
                            changed_deps.insert(DepKey::from_str(TableTag::GlobalsByName, name));
                    }
                }
            }
            if let Some(nmap) = new_file_globals {
                for (name, idxs) in nmap {
                    if old_file_globals.is_none_or(|omap| !omap.contains_key(name))
                        && idxs.iter().any(|&idx| {
                            new.bindings
                                .get(idx)
                                .is_some_and(|binding| binding.enclosing_callable.is_none())
                        })
                    {
                        let _: bool =
                            changed_deps.insert(DepKey::from_str(TableTag::GlobalsByName, name));
                    }
                }
            }
        }

        // 2d. Cycle-safe S3 worklist over affected type hierarchies.
        if !old_seed_types.is_empty() {
            let affected_old = propagate_type_hierarchy_dirty(old, &old_seed_types);
            for tid in affected_old {
                let _: bool = changed_deps.insert(DepKey::from_u32(TableTag::TypeBases, tid.0));
                let _: bool = changed_deps.insert(DepKey::from_u32(TableTag::Subtypes, tid.0));
                let _: bool =
                    changed_deps.insert(DepKey::from_u32(TableTag::InterfaceImplIds, tid.0));
                let _: bool =
                    changed_deps.insert(DepKey::from_u32(TableTag::InterfaceMethodSet, tid.0));
                let _: bool =
                    changed_deps.insert(DepKey::from_u32(TableTag::ImplDefaultInterfaces, tid.0));
                if let Some(new_raw) = remap.types.map_old(tid.0) {
                    new_seed_types.push(TypeId(new_raw));
                }
            }
        }
        if !new_seed_types.is_empty() {
            let affected_new = propagate_type_hierarchy_dirty(new, &new_seed_types);
            for new_tid in affected_new {
                if let Some(old_raw) = remap.types.map_new(new_tid.0) {
                    let _: bool =
                        changed_deps.insert(DepKey::from_u32(TableTag::TypeBases, old_raw));
                    let _: bool =
                        changed_deps.insert(DepKey::from_u32(TableTag::Subtypes, old_raw));
                    let _: bool =
                        changed_deps.insert(DepKey::from_u32(TableTag::InterfaceImplIds, old_raw));
                    let _: bool = changed_deps
                        .insert(DepKey::from_u32(TableTag::InterfaceMethodSet, old_raw));
                    let _: bool = changed_deps
                        .insert(DepKey::from_u32(TableTag::ImplDefaultInterfaces, old_raw));
                }
                if let Some(ty) = new.types.get(new_tid.idx()) {
                    for &cid in new
                        .callables_by_file
                        .get(ty.file_id.idx())
                        .map_or(&[][..], Vec::as_slice)
                    {
                        let _: bool = override_dirty_callables.insert(cid);
                    }
                    for &sym in new
                        .methods_of_type
                        .get(new_tid.idx())
                        .map_or(&[][..], Vec::as_slice)
                    {
                        if let Some(cids) = new.type_methods.get(&(new_tid, sym)) {
                            for &cid in cids {
                                let _: bool = override_dirty_callables.insert(cid);
                            }
                        }
                    }
                }
            }
        }
        // Diff global blanket-trait tables (cheap, typically tiny).
        if old.unconstrained_blanket_traits.len() != new.unconstrained_blanket_traits.len()
            || old.unconstrained_blanket_traits.iter().any(|old_tid| {
                remap
                    .types
                    .map_old(old_tid.0)
                    .is_none_or(|nt| !new.unconstrained_blanket_traits.contains(&TypeId(nt)))
            })
        {
            let _: bool = changed_deps.insert(DepKey::global(TableTag::UnconstrainedBlanketTraits));
        }
        for (name, old_list) in &old.stdlib_blanket_traits {
            let changed = new.stdlib_blanket_traits.get(name).is_none_or(|new_list| {
                old_list.len() != new_list.len()
                    || old_list
                        .iter()
                        .zip(new_list)
                        .any(|(ot, nt)| remap.types.map_old(ot.0) != Some(nt.0))
            });
            if changed {
                let _: bool =
                    changed_deps.insert(DepKey::from_str(TableTag::StdlibBlanketTraits, name));
            }
        }
        for name in new.stdlib_blanket_traits.keys() {
            if !old.stdlib_blanket_traits.contains_key(name) {
                let _: bool =
                    changed_deps.insert(DepKey::from_str(TableTag::StdlibBlanketTraits, name));
            }
        }
        timing.diff_ms = t_diff.elapsed().as_secs_f64() * 1e3_f64;

        // 3. Inverted DepKey -> Vec<FileId> lookup (O(changed_deps)).
        let t_lookup = Instant::now();
        let mut dirty_mask = vec![false; new.files.len()];
        let mut dirty_files: Vec<usize> = Vec::new();
        let mut mark_dirty = |fidx: usize| {
            if let Some(slot) = dirty_mask.get_mut(fidx)
                && !*slot
            {
                *slot = true;
                dirty_files.push(fidx);
            }
        };
        for &new_fidx in &added_files {
            mark_dirty(new_fidx);
        }
        for &(_, new_fidx) in &edited_pairs {
            mark_dirty(new_fidx);
        }
        for dep_key in &changed_deps {
            for &old_fid in self.dep_to_files.get(dep_key) {
                if let Some(new_fid) = remap.files.map_old(old_fid.0)
                    && let Ok(new_fidx) = usize::try_from(new_fid)
                {
                    mark_dirty(new_fidx);
                }
            }
        }
        timing.lookup_ms = t_lookup.elapsed().as_secs_f64() * 1e3_f64;

        // 4. In-place per-file remap (parallelized when callables shift; zero rec.deps work
        // because `dep_to_files` is the sole authoritative dependency index).
        let t_resolve = Instant::now();
        let any_id_shifted = !remap.files.is_identity()
            || !remap.types.is_identity()
            || !remap.callables.is_identity();
        if !remap.files.is_identity() {
            self.per_file = remap
                .files
                .remap_vec(mem::take(&mut self.per_file), new.files.len());
        }
        if !remap.callables.is_identity() {
            let extra_dirty =
                remap_per_file_callables(&mut self.per_file, &dirty_mask, &remap.callables);
            dirty_files.extend(extra_dirty);
        }

        dirty_files.sort_unstable();
        timing.resolve_ms = t_resolve
            .elapsed()
            .as_secs_f64()
            .mul_add(1e3_f64, timing.resolve_ms);

        DemandDrivenPlan {
            dirty_files,
            changed_dep_keys: changed_deps.len(),
            remap,
            override_dirty_callables,
            hierarchy_changed,
            any_id_shifted,
            timing,
        }
    }

    /// Fast-path Phase 1 of demand-driven incremental resolution when `ws` was patched in-place
    /// via [`Workspace::patch_signatures_in_place`] (zero ID shifts, zero workspace rebuild).
    #[must_use]
    #[expect(
        clippy::float_arithmetic,
        clippy::iter_over_hash_type,
        clippy::too_many_lines,
        reason = "computes exact DepKey invalidation and dirty files for in-place signature edits"
    )]
    pub fn prepare_in_place_demand_driven_update(
        &self,
        ws: &Workspace,
        diff: &InPlaceSignatureDiff,
    ) -> DemandDrivenPlan {
        let mut timing = IncrementalTiming::default();
        let t_diff = Instant::now();
        let remap = WorkspaceRemap::identity(ws.files.len(), ws.types.len(), ws.callables.len());
        let mut changed_deps: FxHashSet<DepKey> = FxHashSet::default();
        let mut seed_types: Vec<TypeId> = Vec::new();
        let mut override_dirty_callables: FxHashSet<CallableId> = FxHashSet::default();
        let mut hierarchy_changed = false;

        for &tid in &diff.changed_types {
            hierarchy_changed = true;
            seed_types.push(tid);
            let _: bool = changed_deps.insert(DepKey::from_u32(TableTag::Type, tid.0));
            if let Some(ty) = ws.types.get(tid.idx()) {
                let _: bool =
                    changed_deps.insert(DepKey::from_str(TableTag::TypesByName, &ty.name));
                let _: bool = changed_deps.insert(DepKey::from_str(
                    TableTag::TypesByShortName,
                    short_type_name(&ty.name),
                ));
            }
        }

        for &cid in &diff.changed_callables {
            let _: bool = changed_deps.insert(DepKey::from_u32(TableTag::Callable, cid.0));
            if let Some(callable) = ws.callables.get(cid.idx()) {
                let _: bool = changed_deps
                    .insert(DepKey::from_str(TableTag::CallablesByName, &callable.name));
                let _: bool = changed_deps.insert(DepKey::from_str(
                    TableTag::DefaultMethodNames,
                    &callable.name,
                ));
                let _: bool = changed_deps.insert(DepKey::from_str(
                    TableTag::WorkspaceTraitMethods,
                    &callable.name,
                ));
                let _: bool = changed_deps.insert(DepKey::from_str(
                    TableTag::ExternalExtensionMethods,
                    &callable.name,
                ));
                if let Some(owner) = callable.owner_type.as_deref() {
                    let _: bool = changed_deps.insert(DepKey::from_str_pair(
                        TableTag::CallablesByOwnerMethod,
                        owner,
                        &callable.name,
                    ));
                    for &tid in ws.types_named(owner).unwrap_or(&[]) {
                        let _: bool = changed_deps.insert(DepKey::from_u32_str(
                            TableTag::TypeMethods,
                            tid.0,
                            &callable.name,
                        ));
                        let _: bool =
                            changed_deps.insert(DepKey::from_u32(TableTag::MethodsOfType, tid.0));
                    }
                }
            }
        }

        for &cid in &diff.override_changed_callables {
            hierarchy_changed = true;
            let _: bool = override_dirty_callables.insert(cid);
            if let Some(callable) = ws.callables.get(cid.idx())
                && let Some(owner) = callable.owner_type.as_deref()
            {
                seed_types.extend(ws.types_named(owner).unwrap_or(&[]));
            }
        }

        for name in &diff.changed_global_names {
            let _: bool = changed_deps.insert(DepKey::from_str(TableTag::GlobalsByName, name));
        }

        if !seed_types.is_empty() {
            let affected = propagate_type_hierarchy_dirty(ws, &seed_types);
            for tid in affected {
                let _: bool = changed_deps.insert(DepKey::from_u32(TableTag::TypeBases, tid.0));
                let _: bool = changed_deps.insert(DepKey::from_u32(TableTag::Subtypes, tid.0));
                let _: bool =
                    changed_deps.insert(DepKey::from_u32(TableTag::InterfaceImplIds, tid.0));
                let _: bool =
                    changed_deps.insert(DepKey::from_u32(TableTag::InterfaceMethodSet, tid.0));
                let _: bool =
                    changed_deps.insert(DepKey::from_u32(TableTag::ImplDefaultInterfaces, tid.0));
                if let Some(ty) = ws.types.get(tid.idx()) {
                    for &cid in ws
                        .callables_by_file
                        .get(ty.file_id.idx())
                        .map_or(&[][..], Vec::as_slice)
                    {
                        let _: bool = override_dirty_callables.insert(cid);
                    }
                    for &sym in ws
                        .methods_of_type
                        .get(tid.idx())
                        .map_or(&[][..], Vec::as_slice)
                    {
                        if let Some(cids) = ws.type_methods.get(&(tid, sym)) {
                            for &cid in cids {
                                let _: bool = override_dirty_callables.insert(cid);
                            }
                        }
                    }
                }
            }
        }
        timing.diff_ms = t_diff.elapsed().as_secs_f64() * 1e3_f64;

        let t_lookup = Instant::now();
        let mut dirty_mask = vec![false; ws.files.len()];
        let mut dirty_files: Vec<usize> = Vec::new();
        let mut mark_dirty = |fidx: usize| {
            if let Some(slot) = dirty_mask.get_mut(fidx)
                && !*slot
            {
                *slot = true;
                dirty_files.push(fidx);
            }
        };
        for &fidx in &diff.edited_file_indices {
            mark_dirty(fidx);
        }
        for dep_key in &changed_deps {
            for &fid in self.dep_to_files.get(dep_key) {
                mark_dirty(fid.idx());
            }
        }
        dirty_files.sort_unstable();
        timing.lookup_ms = t_lookup.elapsed().as_secs_f64() * 1e3_f64;

        DemandDrivenPlan {
            dirty_files,
            changed_dep_keys: changed_deps.len(),
            remap,
            override_dirty_callables,
            hierarchy_changed,
            any_id_shifted: false,
            timing,
        }
    }

    /// Phase 2 of demand-driven incremental resolution: resolves ONLY `plan.dirty_files` (which
    /// must now have hydrated call bodies in `new`), updates `dep_to_files` and overrides
    /// incrementally, and assembles the exact full [`ResolutionOutput`].
    #[must_use]
    #[expect(
        clippy::too_many_lines,
        clippy::float_arithmetic,
        clippy::iter_over_hash_type,
        reason = "orchestrates dirty-file resolution, dep-index refresh, incremental overrides, and final output assembly"
    )]
    pub fn finish_demand_driven_update(
        &mut self,
        new: &Workspace,
        registry: &Registry,
        plan: DemandDrivenPlan,
    ) -> (ResolutionOutput, IncrementalStats, IncrementalTiming) {
        let DemandDrivenPlan {
            dirty_files,
            changed_dep_keys,
            remap,
            mut override_dirty_callables,
            hierarchy_changed,
            any_id_shifted,
            mut timing,
        } = plan;
        let t_resolve = Instant::now();
        calls::resolve_dirty_files_in_place(new, registry, &dirty_files, &mut self.per_file);

        // Maintain `dep_to_files` incrementally: only partitions whose key or value ID space
        // actually shifted are touched; string-keyed maps are never re-hashed on ID shifts.
        if any_id_shifted {
            self.dep_to_files.remap(
                &remap,
                new.files.len(),
                new.types.len(),
                new.callables.len(),
            );
        }
        for &fidx in &dirty_files {
            let fid = FileId(u32::try_from(fidx).unwrap_or(u32::MAX));
            if let Some(rec) = self.per_file.get_mut(fidx) {
                for dep_key in mem::take(&mut rec.deps) {
                    self.dep_to_files.insert_unique(dep_key, fid);
                }
            }
        }
        timing.resolve_ms = t_resolve
            .elapsed()
            .as_secs_f64()
            .mul_add(1e3_f64, timing.resolve_ms);

        // 5. Incremental `link_overrides` (sub-millisecond on body/non-hierarchy edits).
        let t_overrides = Instant::now();
        let first_shifted_callable = remap.callables.first_shifted();
        if !hierarchy_changed && remap.callables.is_identity() {
            // Exact reuse of override topology; refresh the overridden declaration's start_line
            // (an override edge's line, `calls::chain_override_edges`) in case a body-only edit
            // shifted line numbers in an edited file.
            for edge in &mut self.override_edges {
                if let Some(base) = new.callables.get(edge.from.idx()) {
                    edge.line = base.span.start_line;
                }
            }
        } else if !hierarchy_changed {
            for edge in &mut self.override_edges {
                if edge.from.0 >= first_shifted_callable
                    && let Some(nf) = remap.callables.map_old(edge.from.0)
                {
                    edge.from = CallableId(nf);
                }
                if edge.to.0 >= first_shifted_callable
                    && let Some(nt) = remap.callables.map_old(edge.to.0)
                {
                    edge.to = CallableId(nt);
                }
                if let Some(base) = new.callables.get(edge.from.idx()) {
                    edge.line = base.span.start_line;
                }
            }
            let mut next_overrides = remap
                .callables
                .remap_vec(mem::take(&mut self.cached_overrides), new.callables.len());
            for ovs in &mut next_overrides {
                if ovs.is_empty() {
                    continue;
                }
                ovs.retain_mut(|(target, _)| {
                    if target.0 < first_shifted_callable {
                        return true;
                    }
                    remap.callables.map_old(target.0).is_some_and(|nt| {
                        *target = CallableId(nt);
                        true
                    })
                });
            }
            self.cached_overrides = next_overrides;
        } else {
            let mut next_overrides = if remap.callables.is_identity() {
                mem::take(&mut self.cached_overrides)
            } else {
                remap
                    .callables
                    .remap_vec(mem::take(&mut self.cached_overrides), new.callables.len())
            };
            if !remap.callables.is_identity() {
                for (new_cidx, ovs) in next_overrides.iter_mut().enumerate() {
                    if ovs.is_empty() {
                        continue;
                    }
                    let mut lost_target = false;
                    ovs.retain_mut(|(target, _)| {
                        if target.0 < first_shifted_callable {
                            return true;
                        }
                        remap.callables.map_old(target.0).map_or_else(
                            || {
                                lost_target = true;
                                false
                            },
                            |nt| {
                                *target = CallableId(nt);
                                true
                            },
                        )
                    });
                    if lost_target && let Ok(new_cid) = u32::try_from(new_cidx) {
                        let _: bool = override_dirty_callables.insert(CallableId(new_cid));
                    }
                }
            }
            for &cid in &override_dirty_callables {
                if let Some(base) = new.callables.get(cid.idx())
                    && let Some(slot) = next_overrides.get_mut(cid.idx())
                {
                    *slot = calls::compute_callable_overrides(new, registry, base);
                }
            }
            self.cached_overrides = next_overrides;
            self.override_edges = calls::chain_override_edges(new, &self.cached_overrides);
        }
        // Registration calls are evidence for these edges, so any edit can change them.
        if !new.generated_rpcs.is_empty() || !self.generated_edges.is_empty() {
            self.generated_edges = calls::compute_generated_service_edges(new, registry);
        }
        timing.overrides_ms = t_overrides.elapsed().as_secs_f64() * 1e3_f64;

        // 6. Assemble finalized ResolutionOutput.
        let t_assemble = Instant::now();
        let out = calls::assemble_resolution_output(
            new,
            &self.per_file,
            &self.generated_edges,
            &self.override_edges,
        );
        timing.assemble_ms = t_assemble.elapsed().as_secs_f64() * 1e3_f64;

        let total_files = new.files.len();
        let dirty_count = dirty_files.len();
        let stats = IncrementalStats {
            total_files,
            dirty_files: dirty_count,
            reused_files: total_files.saturating_sub(dirty_count),
            changed_dep_keys,
        };
        (out, stats, timing)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::calls::{self, ResolutionOutput};
    use uhdiff_hir::edge::DispatchKind;
    use uhdiff_hir::hir::{
        self, Binding, BindingSource, CallSite, Callable, CallableKind, Field, TypeDecl, TypeKind,
        Visibility,
    };
    use uhdiff_hir::language::Registry;
    use uhdiff_hir::parse::discover::WorkspaceMeta;
    use uhdiff_hir::parse::treesitter::Span;
    use uhdiff_index::{ExtractedFile, Workspace};

    fn span(line: u32, start: u32, end: u32) -> Span {
        Span {
            start_line: line,
            end_line: line,
            start_byte: start,
            end_byte: end,
        }
    }

    fn make_fn(name: &str, ret: &str, line: u32) -> Callable {
        let rets = if ret.is_empty() {
            Vec::new()
        } else {
            vec![ret.to_owned()]
        };
        let mut callable = Callable::new(
            name.to_owned(),
            CallableKind::Function,
            None,
            Vec::new(),
            Vec::new(),
            rets,
            span(line, 0, 50),
        );
        callable.visibility = Visibility::Public;
        callable.has_body = true;
        callable
    }

    fn make_method(owner: &str, name: &str, line: u32) -> Callable {
        let mut callable = Callable::new(
            name.to_owned(),
            CallableKind::Method,
            Some(owner.to_owned()),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            span(line, 0, 50),
        );
        callable.visibility = Visibility::Public;
        callable.has_body = true;
        callable
    }

    fn make_type(name: &str, line: u32) -> TypeDecl {
        TypeDecl::new(
            name.to_owned(),
            TypeKind::Struct,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            None,
            span(line, 0, 40),
        )
    }

    fn assert_resolution_eq(ws: &Workspace, inc: &ResolutionOutput, cold: &ResolutionOutput) {
        let edge_sig = |out: &ResolutionOutput| -> Vec<(String, String, DispatchKind, u32)> {
            let mut edges: Vec<_> = out
                .edges
                .iter()
                .map(|edge| {
                    (
                        ws.callables
                            .get(edge.from.idx())
                            .map_or_else(String::new, |callable| callable.qualified_name.clone()),
                        ws.callables
                            .get(edge.to.idx())
                            .map_or_else(String::new, |callable| callable.qualified_name.clone()),
                        edge.dispatch,
                        edge.line,
                    )
                })
                .collect();
            edges.sort();
            edges
        };
        assert_eq!(
            edge_sig(inc),
            edge_sig(cold),
            "edges diverged from cold build"
        );
        assert_eq!(
            inc.externals.len(),
            cold.externals.len(),
            "externals count diverged from cold build"
        );
        assert_eq!(
            inc.unresolved.len(),
            cold.unresolved.len(),
            "unresolved count diverged from cold build"
        );
    }

    fn build_synthetic_files(
        factory_ret: &str,
        include_extra: bool,
        drop_unrelated: bool,
    ) -> Vec<ExtractedFile> {
        let mut types_hir = hir::File {
            package: Some("pkg".to_owned()),
            ..hir::File::default()
        };
        types_hir.types.push(make_type("ServiceA", 1));
        types_hir.types.push(make_type("ServiceB", 2));
        types_hir.callables.push(make_method("ServiceA", "run", 3));
        types_hir.callables.push(make_method("ServiceB", "run", 4));

        let mut factory_hir = hir::File {
            package: Some("pkg".to_owned()),
            ..hir::File::default()
        };
        factory_hir
            .callables
            .push(make_fn("make_service", factory_ret, 1));

        let mut caller_hir = hir::File {
            package: Some("pkg".to_owned()),
            ..hir::File::default()
        };
        let mut use_fn = make_fn("use_factory", "", 1);
        use_fn.span = span(1, 0, 200);
        caller_hir.callables.push(use_fn);
        caller_hir.bindings.push(Binding::new(
            "svc".to_owned(),
            BindingSource::CallReturn {
                expr: "make_service()".to_owned(),
                return_index: 0,
            },
            Some(0),
            span(1, 0, 200),
            span(2, 10, 30),
        ));
        caller_hir.calls.push(CallSite::new(
            "make_service".to_owned(),
            None,
            Vec::new(),
            Some(0),
            span(2, 15, 25),
        ));
        caller_hir.calls.push(CallSite::new(
            "run".to_owned(),
            Some("svc".to_owned()),
            Vec::new(),
            Some(0),
            span(3, 35, 45),
        ));

        let mut files = vec![
            ExtractedFile::new("pkg/caller.go".to_owned(), "go", false, caller_hir),
            ExtractedFile::new("pkg/factory.go".to_owned(), "go", false, factory_hir),
            ExtractedFile::new("pkg/types.go".to_owned(), "go", false, types_hir),
        ];
        if !drop_unrelated {
            let mut un_hir = hir::File {
                package: Some("pkg".to_owned()),
                ..hir::File::default()
            };
            let mut alone = make_fn("alone", "", 1);
            alone.span = span(1, 0, 100);
            un_hir.callables.push(alone);
            un_hir.callables.push(make_fn("helper", "", 5));
            un_hir.calls.push(CallSite::new(
                "helper".to_owned(),
                None,
                Vec::new(),
                Some(0),
                span(2, 10, 20),
            ));
            files.push(ExtractedFile::new(
                "pkg/unrelated.go".to_owned(),
                "go",
                false,
                un_hir,
            ));
        }
        if include_extra {
            let mut extra_hir = hir::File {
                package: Some("pkg".to_owned()),
                ..hir::File::default()
            };
            extra_hir.callables.push(make_fn("aaa_first", "", 1));
            files.insert(
                0,
                ExtractedFile::new("pkg/aaa_extra.go".to_owned(), "go", false, extra_hir),
            );
        }
        files.sort_by(|left, right| left.rel_path.cmp(&right.rel_path));
        files
    }

    #[test]
    fn incremental_matches_cold_for_body_sig_add_and_delete() {
        let registry = Registry::new();

        let ws0 = Workspace::build(
            build_synthetic_files("ServiceA", false, false),
            WorkspaceMeta::default(),
            true,
        );
        let (cold0, rec0) = calls::resolve_all_recording(&ws0, &registry);
        let cold0_plain = calls::resolve_all(&ws0, &registry);
        assert_resolution_eq(&ws0, &cold0, &cold0_plain);

        // 1. Body-only edit on `pkg/unrelated.go`: only 1 of 4 files dirty.
        let ws_body = Workspace::build(
            build_synthetic_files("ServiceA", false, false),
            WorkspaceMeta::default(),
            true,
        );
        let mut edited = FxHashSet::default();
        let _: bool = edited.insert("pkg/unrelated.go".to_owned());
        let (inc_body, _, stats_body) =
            incremental_resolve(&ws0, &rec0, &ws_body, &registry, &edited);
        let cold_body = calls::resolve_all(&ws_body, &registry);
        assert_resolution_eq(&ws_body, &inc_body, &cold_body);
        assert_eq!(stats_body.dirty_files, 1);
        assert_eq!(stats_body.reused_files, 3);

        // 2. Signature edit on `pkg/factory.go`: return type changes ServiceA -> ServiceB.
        let ws_sig = Workspace::build(
            build_synthetic_files("ServiceB", false, false),
            WorkspaceMeta::default(),
            true,
        );
        let mut edited_sig = FxHashSet::default();
        let _: bool = edited_sig.insert("pkg/factory.go".to_owned());
        let (inc_sig, _, stats_sig) =
            incremental_resolve(&ws0, &rec0, &ws_sig, &registry, &edited_sig);
        let cold_sig = calls::resolve_all(&ws_sig, &registry);
        assert_resolution_eq(&ws_sig, &inc_sig, &cold_sig);
        assert_eq!(stats_sig.dirty_files, 2);
        assert_eq!(stats_sig.reused_files, 2);

        // 3. File addition at index 0 shifts all IDs.
        let ws_add = Workspace::build(
            build_synthetic_files("ServiceA", true, false),
            WorkspaceMeta::default(),
            true,
        );
        let (inc_add, _, stats_add) =
            incremental_resolve(&ws0, &rec0, &ws_add, &registry, &FxHashSet::default());
        let cold_add = calls::resolve_all(&ws_add, &registry);
        assert_resolution_eq(&ws_add, &inc_add, &cold_add);
        assert_eq!(stats_add.total_files, 5);
        assert!(stats_add.reused_files >= 2);

        // 4. File deletion shifts/removes IDs cleanly.
        let ws_del = Workspace::build(
            build_synthetic_files("ServiceA", false, true),
            WorkspaceMeta::default(),
            true,
        );
        let (inc_del, _, stats_del) =
            incremental_resolve(&ws0, &rec0, &ws_del, &registry, &FxHashSet::default());
        let cold_del = calls::resolve_all(&ws_del, &registry);
        assert_resolution_eq(&ws_del, &inc_del, &cold_del);
        assert_eq!(stats_del.total_files, 3);
        assert!(stats_del.reused_files >= 2);
    }

    #[test]
    fn incremental_session_multi_step_with_id_shifts_and_hierarchy_edit() {
        let registry = Registry::new();

        // Step 0: Interface `Runner` + concrete `EngineA` implementing `run()`.
        let make_workspace =
            |include_prefix_file: bool, add_engine_b: bool, rename_caller: bool| {
                let mut iface_hir = hir::File {
                    package: Some("pkg".to_owned()),
                    ..hir::File::default()
                };
                let iface = TypeDecl::new(
                    "Runner".to_owned(),
                    TypeKind::Interface,
                    Vec::new(),
                    Vec::new(),
                    vec!["run".to_owned()],
                    None,
                    span(1, 0, 40),
                );
                iface_hir.types.push(iface);
                let mut iface_m = make_method("Runner", "run", 2);
                iface_m.has_body = false;
                iface_hir.callables.push(iface_m);

                let mut impl_hir = hir::File {
                    package: Some("pkg".to_owned()),
                    ..hir::File::default()
                };
                impl_hir.types.push(make_type("EngineA", 1));
                impl_hir.callables.push(make_method("EngineA", "run", 2));
                if add_engine_b {
                    let mut eng_b = make_type("EngineB", 5);
                    eng_b
                        .fields
                        .push(Field::new(None, "Runner".to_owned(), span(6, 0, 20)));
                    impl_hir.types.push(eng_b);
                    impl_hir.callables.push(make_method("EngineB", "run", 7));
                }

                let mut caller_hir = hir::File {
                    package: Some("pkg".to_owned()),
                    ..hir::File::default()
                };
                let mut dispatch_fn = make_fn("dispatch", "", 1);
                dispatch_fn.span = span(1, 0, 200);
                caller_hir.callables.push(dispatch_fn);
                caller_hir.bindings.push(Binding::new(
                    "runner".to_owned(),
                    BindingSource::ExplicitType {
                        type_name: "Runner".to_owned(),
                    },
                    Some(0),
                    span(1, 0, 200),
                    span(2, 0, 20),
                ));
                caller_hir.calls.push(CallSite::new(
                    "run".to_owned(),
                    Some("runner".to_owned()),
                    Vec::new(),
                    Some(0),
                    span(3, 10, 30),
                ));

                let caller_path = if rename_caller {
                    "pkg/z_caller_renamed.go".to_owned()
                } else {
                    "pkg/caller.go".to_owned()
                };
                let mut files = vec![
                    ExtractedFile::new(caller_path, "go", false, caller_hir),
                    ExtractedFile::new("pkg/iface.go".to_owned(), "go", false, iface_hir),
                    ExtractedFile::new("pkg/impls.go".to_owned(), "go", false, impl_hir),
                ];
                if include_prefix_file {
                    let mut pre_hir = hir::File {
                        package: Some("pkg".to_owned()),
                        ..hir::File::default()
                    };
                    pre_hir.types.push(make_type("PrefixType", 1));
                    pre_hir.callables.push(make_fn("prefix_fn", "", 2));
                    files.push(ExtractedFile::new(
                        "pkg/00_prefix.go".to_owned(),
                        "go",
                        false,
                        pre_hir,
                    ));
                }
                files.sort_by(|left, right| left.rel_path.cmp(&right.rel_path));
                Workspace::build(files, WorkspaceMeta::default(), true)
            };

        let ws0 = make_workspace(false, false, false);
        let (mut session, out0) = IncrementalSession::build(&ws0, &registry);
        assert_resolution_eq(&ws0, &out0, &calls::resolve_all(&ws0, &registry));

        // Step 1: Add prefix file `pkg/00_prefix.go` (shifts every FileId/TypeId/CallableId!).
        let ws1 = make_workspace(true, false, false);
        let (out1, _, _) = session.update(&ws0, &ws1, &registry, &FxHashSet::default());
        assert_resolution_eq(&ws1, &out1, &calls::resolve_all(&ws1, &registry));

        // Step 2: Edit `pkg/impls.go` to add `EngineB` implementing `Runner` AFTER the ID shift!
        // `pkg/caller.go` MUST be invalidated via remapped `DepKey`s and now dispatch to both
        // `EngineA.run` and `EngineB.run`!
        let ws2 = make_workspace(true, true, false);
        let mut edited = FxHashSet::default();
        let _: bool = edited.insert("pkg/impls.go".to_owned());
        let (out2, _, _) = session.update(&ws1, &ws2, &registry, &edited);
        assert_resolution_eq(&ws2, &out2, &calls::resolve_all(&ws2, &registry));

        // Step 3: Rename `pkg/caller.go` -> `pkg/z_caller_renamed.go` (delete + add).
        let ws3 = make_workspace(true, true, true);
        let (out3, _, _) = session.update(&ws2, &ws3, &registry, &FxHashSet::default());
        assert_resolution_eq(&ws3, &out3, &calls::resolve_all(&ws3, &registry));
    }
}

#[cfg(test)]
mod structural_regression_tests {
    use super::*;
    use crate::calls;
    use uhdiff_hir::edge::DispatchKind;
    use uhdiff_hir::hir::{self, Callable, CallableKind, TypeDecl, TypeKind, Visibility};
    use uhdiff_hir::language::Registry;
    use uhdiff_hir::parse::discover::WorkspaceMeta;
    use uhdiff_hir::parse::treesitter::Span;
    use uhdiff_index::{ExtractedFile, Workspace};

    fn sp(line: u32) -> Span {
        Span {
            start_line: line,
            end_line: line,
            start_byte: 0,
            end_byte: 40,
        }
    }

    fn method(owner: &str, name: &str, line: u32, has_body: bool) -> Callable {
        let mut callable = Callable::new(
            name.to_owned(),
            CallableKind::Method,
            Some(owner.to_owned()),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            sp(line),
        );
        callable.visibility = Visibility::Public;
        callable.has_body = has_body;
        callable
    }

    #[test]
    fn incremental_updates_override_edges_when_struct_gains_structural_interface_methods() {
        let registry = Registry::new();

        let build_ws = |impl_complete: bool| {
            let mut iface_hir = hir::File {
                package: Some("pkg".to_owned()),
                ..hir::File::default()
            };
            iface_hir.types.push(TypeDecl::new(
                "Codec".to_owned(),
                TypeKind::Interface,
                Vec::new(),
                Vec::new(),
                vec!["encode".to_owned(), "decode".to_owned()],
                None,
                sp(1),
            ));
            iface_hir
                .callables
                .push(method("Codec", "encode", 2, false));
            iface_hir
                .callables
                .push(method("Codec", "decode", 3, false));

            let mut impl_hir = hir::File {
                package: Some("pkg".to_owned()),
                ..hir::File::default()
            };
            impl_hir.types.push(TypeDecl::new(
                "BufferCodec".to_owned(),
                TypeKind::Struct,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                None,
                sp(1),
            ));
            impl_hir
                .callables
                .push(method("BufferCodec", "encode", 2, true));
            if impl_complete {
                impl_hir
                    .callables
                    .push(method("BufferCodec", "decode", 3, true));
            }

            let files = vec![
                ExtractedFile::new("pkg/codec.go".to_owned(), "go", false, iface_hir),
                ExtractedFile::new("pkg/impl.go".to_owned(), "go", false, impl_hir),
            ];
            Workspace::build(files, WorkspaceMeta::default(), true)
        };

        let ws0 = build_ws(false);
        let (mut session, _) = IncrementalSession::build(&ws0, &registry);

        let ws1 = build_ws(true);
        let mut edited = FxHashSet::default();
        let _: bool = edited.insert("pkg/impl.go".to_owned());
        let (inc_out, _, _) = session.update(&ws0, &ws1, &registry, &edited);
        let cold_out = calls::resolve_all(&ws1, &registry);

        let override_count = |out: &ResolutionOutput| {
            out.edges
                .iter()
                .filter(|edge| edge.dispatch == DispatchKind::Override)
                .count()
        };
        assert_eq!(override_count(&inc_out), override_count(&cold_out));
        assert_eq!(override_count(&inc_out), 2);
    }

    #[test]
    fn incremental_refreshes_override_edge_line_on_body_only_shift() {
        let registry = Registry::new();

        let build_ws = |impl_line: u32| {
            let mut iface_hir = hir::File {
                package: Some("pkg".to_owned()),
                ..hir::File::default()
            };
            iface_hir.types.push(TypeDecl::new(
                "Handler".to_owned(),
                TypeKind::Interface,
                Vec::new(),
                Vec::new(),
                vec!["handle".to_owned()],
                None,
                sp(1),
            ));
            iface_hir
                .callables
                .push(method("Handler", "handle", 2, false));

            let mut impl_hir = hir::File {
                package: Some("pkg".to_owned()),
                ..hir::File::default()
            };
            impl_hir.types.push(TypeDecl::new(
                "DefaultHandler".to_owned(),
                TypeKind::Struct,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                None,
                sp(1),
            ));
            impl_hir
                .callables
                .push(method("DefaultHandler", "handle", impl_line, true));

            let files = vec![
                ExtractedFile::new("pkg/handler.go".to_owned(), "go", false, iface_hir),
                ExtractedFile::new("pkg/default.go".to_owned(), "go", false, impl_hir),
            ];
            Workspace::build(files, WorkspaceMeta::default(), true)
        };

        let ws0 = build_ws(10);
        let (mut session, _) = IncrementalSession::build(&ws0, &registry);

        let ws1 = build_ws(15);
        let mut edited = FxHashSet::default();
        let _: bool = edited.insert("pkg/default.go".to_owned());
        let (inc_out, _, _) = session.update(&ws0, &ws1, &registry, &edited);
        let cold_out = calls::resolve_all(&ws1, &registry);

        let override_lines = |out: &ResolutionOutput| -> Vec<u32> {
            out.edges
                .iter()
                .filter(|edge| edge.dispatch == DispatchKind::Override)
                .map(|edge| edge.line)
                .collect()
        };
        assert_eq!(override_lines(&inc_out), override_lines(&cold_out));
        // An override edge's line is the overridden declaration's (`Handler.handle`, line 2 of
        // the `from` file), never the implementation's line in another file.
        assert_eq!(override_lines(&inc_out), vec![2]);
    }
}
