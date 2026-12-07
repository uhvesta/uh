//! End-to-end multi-file DAG pipeline: discover -> extract -> index -> resolve -> condense,
//! with support for call/type/both layers, boundary filtering, and git diff `--bridges`.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::sync::Arc;
use core::iter;
use core::mem;
use core::num::NonZeroUsize;
use core::str;
use core::sync::atomic::{AtomicUsize, Ordering};
use std::fs;
use std::io::{self, Read as _};
use std::panic;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Condvar, Mutex, PoisonError};
use std::thread;
use std::time::Instant;

use crate::cache::{
    self, CacheStats, ChangeDetection, FileStat, ParseCacheConfig, SkipReason, StateKeys,
};
use alloc::borrow::Cow;
use uhdiff_hir::fx::FxHashSet;
use uhdiff_resolve::calls;
use uhdiff_resolve::incremental::{IncrementalSession, IncrementalStats, IncrementalTiming};
use uhdiff_resolve::type_dag;

use crate::{diff, mmap_cache, scc};
use uhdiff_hir::ids::FileId;
use uhdiff_hir::language::Registry;
use uhdiff_hir::parse::discover::{
    self, WorkspaceMeta, parse_bazel_module_name, parse_go_mod_module,
};
use uhdiff_index::{ExtractedFile, IndexedFile, PrePreparedBatch, Workspace};
use uhdiff_report::{BorrowedDag, Dag};

/// Which graph layer(s) to construct.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
#[non_exhaustive]
pub enum DagLayer {
    /// Call graph DAG only.
    #[default]
    Calls,
    /// Type/schema dependency DAG only.
    Types,
    /// Call graph DAG with `companion_types_dag` attached.
    Both,
}

/// Which external boundary leaves to include in the call DAG.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
#[non_exhaustive]
pub enum BoundaryMode {
    /// Include both stdlib and third-party dependency boundaries.
    #[default]
    All,
    /// Include third-party dependencies only (hide stdlib).
    ThirdParty,
    /// Omit all external boundary leaves and edges to them.
    None,
}

/// Optional diff input for marking changed nodes and synthesizing `--bridges`.
#[derive(Debug, Clone)]
#[non_exhaustive]
pub enum DiffInput {
    /// Compare two git revisions (`git diff <base> <head>`, reading files from `<head>`).
    GitRange {
        /// Base git revision (e.g. commit SHA or branch).
        base: String,
        /// Head git revision (e.g. commit SHA or `"HEAD"`).
        head: String,
    },
    /// Unified diff patch supplied directly (e.g. via `--diff -` stdin).
    Patch(String),
}

/// Configuration options for [`build_dag`].
#[derive(Debug, Clone)]
#[non_exhaustive]
pub struct DagOptions {
    /// Whether to include test files and inline test callables (default: `true`).
    pub include_tests: bool,
    /// Which DAG layer(s) to emit.
    pub layer: DagLayer,
    /// External boundary visibility.
    pub boundaries: BoundaryMode,
    /// Optional diff specification for change marking and bridge slicing.
    pub diff: Option<DiffInput>,
    /// Whether to slice the DAG to changed nodes and synthesize `Bridge` edges.
    pub bridges: bool,
    /// Optional selective include/exclude filter for synthesized `Bridge` edges.
    pub bridge_filter: diff::BridgeFilter,
    /// Optional binary disk cache for parsed [`ExtractedFile`]s on working-tree runs.
    pub cache: Option<ParseCacheConfig>,
}

impl Default for DagOptions {
    fn default() -> Self {
        Self {
            include_tests: true,
            layer: DagLayer::Calls,
            boundaries: BoundaryMode::All,
            diff: None,
            bridges: false,
            bridge_filter: diff::BridgeFilter::default(),
            cache: None,
        }
    }
}

impl DagOptions {
    /// Creates new [`DagOptions`] with default layer (`Calls`) and boundaries (`All`).
    #[must_use]
    pub const fn new(include_tests: bool) -> Self {
        Self {
            include_tests,
            layer: DagLayer::Calls,
            boundaries: BoundaryMode::All,
            diff: None,
            bridges: false,
            bridge_filter: diff::BridgeFilter::empty(),
            cache: None,
        }
    }

    /// Attaches an opt-in disk parse cache configuration.
    #[must_use]
    pub fn with_cache(mut self, cache: ParseCacheConfig) -> Self {
        self.cache = Some(cache);
        self
    }
}

/// Inputs for building a paired `(base_dag, head_dag)` with `ExtractedFile` HIR reuse.
#[derive(Debug, Clone, Copy)]
#[non_exhaustive]
pub struct DualDagRequest<'input> {
    /// Base git revision (e.g. `"HEAD~1"` or commit SHA), or `None` for patch-only / preloaded mode.
    pub base_rev: Option<&'input str>,
    /// Head git revision (e.g. `"HEAD"`), or `None` to read head from the working tree on disk.
    pub head_rev: Option<&'input str>,
    /// Repo-relative paths changed, added, or renamed-to in head.
    pub changed_paths: &'input BTreeSet<String>,
    /// Map of `new_path -> old_path` for renamed files.
    pub old_paths: &'input BTreeMap<String, String>,
    /// Repo-relative paths deleted between base and head (base-side paths).
    pub deleted_paths: &'input BTreeSet<String>,
    /// Preloaded base file contents (`rel_path -> source`), e.g. from a PR bundle.
    pub preloaded_base: Option<&'input BTreeMap<String, String>>,
    /// Preloaded head file contents (`rel_path -> source`), e.g. from a PR bundle.
    pub preloaded_head: Option<&'input BTreeMap<String, String>>,
}

impl<'input> DualDagRequest<'input> {
    /// Creates a new [`DualDagRequest`] from diff metadata and optional preloaded file maps.
    #[must_use]
    pub const fn new(
        base_rev: Option<&'input str>,
        head_rev: Option<&'input str>,
        changed_paths: &'input BTreeSet<String>,
        old_paths: &'input BTreeMap<String, String>,
        deleted_paths: &'input BTreeSet<String>,
        preloaded_base: Option<&'input BTreeMap<String, String>>,
        preloaded_head: Option<&'input BTreeMap<String, String>>,
    ) -> Self {
        Self {
            base_rev,
            head_rev,
            changed_paths,
            old_paths,
            deleted_paths,
            preloaded_base,
            preloaded_head,
        }
    }
}

/// Output of [`build_base_and_head_dags`]: full head DAG, optional base DAG, and extracted HIRs
/// for changed/base files (for signatures, type kinds, and field diffs without re-parsing).
#[derive(Debug, Clone)]
#[non_exhaustive]
pub struct DualDagResult {
    /// Base-revision DAG (with `companion_types_dag` when `layer == Both`), or `None` when no
    /// base revision or preloaded base files were available.
    pub base: Option<Dag>,
    /// Head-revision DAG (with `companion_types_dag` when `layer == Both`).
    pub head: Dag,
    /// Extracted HIR files from base for changed/renamed/deleted paths (keyed by base `rel_path`).
    pub base_files: BTreeMap<String, ExtractedFile>,
    /// Extracted HIR files from head for changed/added/renamed paths (keyed by head `rel_path`).
    pub head_files: BTreeMap<String, ExtractedFile>,
}

/// Builds a complete, condensed, topologically layered [`Dag`] for all supported
/// files under `root`.
///
/// # Errors
///
/// Returns [`io::Error`] if `root` cannot be read or git diff/show fails.
pub fn build_dag(root: &Path, registry: &Registry, options: &DagOptions) -> io::Result<Dag> {
    let (extracted, meta, patch_text) = match &options.diff {
        Some(DiffInput::GitRange { base, head }) => {
            let patch = diff::git_patch(root, base, head)?;
            let (files, ws_meta) =
                diff::extract_from_git_rev(root, head, registry, cache::WALK_TEST_FILES)?;
            (files, ws_meta, Some(patch))
        }
        Some(DiffInput::Patch(patch)) => {
            let (files, ws_meta, _stats) = extract_from_disk_with_cache(
                root,
                registry,
                cache::WALK_TEST_FILES,
                options.cache.as_ref(),
            )?;
            (files, ws_meta, Some(patch.clone()))
        }
        None => {
            let (files, ws_meta, _stats) = extract_from_disk_with_cache(
                root,
                registry,
                cache::WALK_TEST_FILES,
                options.cache.as_ref(),
            )?;
            (files, ws_meta, None)
        }
    };

    let changed_lines = patch_text
        .as_deref()
        .map_or_else(BTreeMap::new, diff::parse_unified_patch);
    // What marking needs to know about the touched files, read before they are handed to the
    // index: a line between two functions is not a change to an initializer, and a comment
    // directly above a declaration is a change to it.
    let initializer_code = patch_text.as_ref().map(|_| {
        let touched: Vec<&ExtractedFile> = extracted
            .iter()
            .filter(|file| changed_lines.contains_key(&file.rel_path))
            .collect();
        let mut blobs = None;
        diff::SourceDetail::from_files(&touched, |rel_path| {
            touched_source(root, options.diff.as_ref(), &mut blobs, rel_path)
        })
    });

    let mut report = build_dag_from_extracted(extracted, meta, registry, options);

    if patch_text.is_some() {
        diff::apply_diff_to_dag_with_code(
            &mut report,
            &changed_lines,
            options.bridges,
            Some(registry),
            &options.bridge_filter,
            initializer_code.as_ref(),
        );
        if let Some(types_dag) = report.companion_types_dag.as_deref_mut() {
            diff::apply_diff_to_dag_with_code(
                types_dag,
                &changed_lines,
                options.bridges,
                Some(registry),
                &options.bridge_filter,
                initializer_code.as_ref(),
            );
        }
    }

    Ok(report)
}

/// The text of a file a diff touches, as the graph of that diff saw it: the head revision's
/// blob for a revision range (through `blobs`, started on first use), the working tree
/// otherwise. `None` when it cannot be read.
fn touched_source(
    root: &Path,
    diff_input: Option<&DiffInput>,
    blobs: &mut Option<diff::GitCatFileBatch>,
    rel_path: &str,
) -> Option<String> {
    if let Some(DiffInput::GitRange { head, base: _ }) = diff_input {
        if blobs.is_none() {
            *blobs = diff::GitCatFileBatch::spawn(root).ok();
        }
        return blobs
            .as_mut()?
            .read_rev_path_lossy(head, rel_path, Some(MAX_CODE_FILE_BYTES))
            .ok()
            .flatten();
    }
    let bytes = fs::read(root.join(rel_path)).ok()?;
    Some(decode_source(&bytes).into_owned())
}

/// Builds the condensed DAG for all supported files under `root` and passes a zero-copy
/// [`BorrowedDag`] view directly to `visit`, avoiding owned-`String` allocation on the CLI
/// JSON fast path.
///
/// Only intended for non-diff runs (`options.diff.is_none()`); for diff/bridge modes use
/// [`build_dag`].
///
/// # Errors
///
/// Returns [`io::Error`] if `root` cannot be read.
pub fn build_and_visit_borrowed_dag<R, F>(
    root: &Path,
    registry: &Registry,
    options: &DagOptions,
    visit: F,
) -> io::Result<R>
where
    F: FnOnce(&BorrowedDag<'_>) -> R,
{
    let (out, _stats) = build_and_visit_borrowed_dag_with_cache(
        root,
        registry,
        options,
        options.cache.as_ref(),
        visit,
    )?;
    Ok(out)
}

/// Builds the condensed DAG for all supported files under `root` and streams it in compact
/// `.uhdm` binary format into `out`, returning the number of unresolved internal calls.
///
/// On warm 0-changed `Calls`-layer runs with a matching `.uhdm` cache on disk, streams the
/// validated memory-mapped archive bytes directly to `out` without decoding rows.
///
/// # Errors
///
/// Returns [`io::Error`] if `root` cannot be read or writing to `out` fails.
pub fn build_and_write_binary_dag<W>(
    root: &Path,
    registry: &Registry,
    options: &DagOptions,
    out: &mut W,
) -> io::Result<BinaryDagSummary>
where
    W: io::Write + ?Sized,
{
    if options.layer == DagLayer::Calls
        && let Some(config) = options.cache.as_ref()
        && let ChangeDetection::SameTopology { manifest, changed } = cache::detect_changes(
            root,
            registry,
            options.include_tests,
            MAX_CODE_FILE_BYTES,
            is_binary_or_ansi,
            config,
            cache::current_unix_secs(),
        )?
        && changed.is_empty()
    {
        let repo_dir = cache::repo_cache_dir(&config.dir, root);
        if let Some(unresolved) = mmap_cache::try_stream_zero_changed_dag_mmap(
            &repo_dir,
            options.boundaries,
            StateKeys::of(&manifest).calls_dag(options.boundaries),
            out,
        )? {
            return Ok(BinaryDagSummary {
                unresolved,
                skipped_files: manifest.skipped_sources(),
            });
        }
    }

    let ((write_res, summary), _stats) = build_and_visit_borrowed_dag_inner(
        root,
        registry,
        options,
        options.cache.as_ref(),
        false,
        |dag, cache_target| {
            let res = mmap_cache::write_and_maybe_cache_binary_dag(dag, cache_target, out);
            let summary = BinaryDagSummary {
                unresolved: dag.unresolved_internal.len(),
                skipped_files: dag.skipped_files.to_vec(),
            };
            (res, summary)
        },
    )?;
    write_res?;
    Ok(summary)
}

/// What [`build_and_write_binary_dag`] found that its output does not say: the binary form
/// carries neither, and the caller reports both (`--strict`, the skipped-file warning).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct BinaryDagSummary {
    /// Number of unresolved internal calls.
    pub unresolved: usize,
    /// Source files that are not in the graph, sorted by path.
    pub skipped_files: Vec<discover::SkippedSource>,
}

/// Builds the condensed DAG using an optional disk parse cache and passes a zero-copy
/// [`BorrowedDag`] view to `visit`.
///
/// Falls back to `options.cache` when `cache` is `None`, and returns `(visit_result, cache_stats)`.
///
/// # Errors
///
/// Returns [`io::Error`] if `root` cannot be read.
pub fn build_and_visit_borrowed_dag_with_cache<R, F>(
    root: &Path,
    registry: &Registry,
    options: &DagOptions,
    cache: Option<&ParseCacheConfig>,
    visit: F,
) -> io::Result<(R, CacheStats)>
where
    F: FnOnce(&BorrowedDag<'_>) -> R,
{
    build_and_visit_borrowed_dag_inner(root, registry, options, cache, true, |dag, _| visit(dag))
}

/// Internal driver for [`build_and_visit_borrowed_dag_with_cache`] and
/// [`build_and_write_binary_dag`]. When `save_mmap_in_driver` is `false`, the caller receives
/// `Some((repo_dir, boundaries, seal))` so it can encode `.uhdm` once and stream it to both
/// `out` and `dag_calls_{suffix}.uhdm` in parallel.
#[expect(
    clippy::too_many_lines,
    reason = "orchestrates 0-changed, incremental body-only, and full-rebuild cached DAG paths"
)]
fn build_and_visit_borrowed_dag_inner<R, F>(
    root: &Path,
    registry: &Registry,
    options: &DagOptions,
    cache: Option<&ParseCacheConfig>,
    save_mmap_in_driver: bool,
    visit: F,
) -> io::Result<(R, CacheStats)>
where
    F: FnOnce(&BorrowedDag<'_>, Option<mmap_cache::DagCacheSlot<'_>>) -> R,
{
    let effective_cache = cache.or(options.cache.as_ref());
    if let Some(config) = effective_cache {
        // The clock is read before this run looks at any file: a file written from now on has
        // a timestamp the next change detection will not trust (see `cache::FileStat`).
        let observed_secs = cache::current_unix_secs();
        match cache::detect_changes(
            root,
            registry,
            options.include_tests,
            MAX_CODE_FILE_BYTES,
            is_binary_or_ansi,
            config,
            observed_secs,
        )? {
            ChangeDetection::SameTopology { manifest, changed } if changed.is_empty() => {
                let hits = manifest.files.len();
                let repo_dir = cache::repo_cache_dir(&config.dir, root);
                let keys = StateKeys::of(&manifest);
                let manifest_gen = keys.calls_dag(options.boundaries);
                // No cached graph holds the skipped files: the manifest does, for all of them.
                let skipped = manifest.skipped_sources();
                let mut visit_opt = Some(visit);
                if options.layer == DagLayer::Calls
                    && let Ok(Some(out)) = mmap_cache::visit_zero_changed_dag_mmap(
                        &repo_dir,
                        options.boundaries,
                        manifest_gen,
                        None,
                        &skipped,
                        |dag| visit_opt.take().map(|visitor| visitor(dag, None)),
                    )
                {
                    return Ok((out, CacheStats::new(hits, 0_usize)));
                }
                let Some(remaining_visit) = visit_opt else {
                    return Err(io::Error::other("missing DAG visitor after cache miss"));
                };
                let need_calls = options.layer != DagLayer::Types;
                let need_types = options.layer != DagLayer::Calls;
                if let Some(mut loaded) =
                    cache::load_zero_changed_cache(config, root, &keys, need_calls, need_types)
                {
                    if let Some(types_dag) = loaded.types_dag.as_mut() {
                        types_dag.stats.skipped_files = skipped.len();
                        types_dag.skipped_files.clone_from(&skipped);
                    }
                    loaded.minimal_ws.meta.skipped_files = skipped;
                    loaded.minimal_ws.meta.tests_excluded = !options.include_tests;
                    // `scc_core` already saves `file.is_test` (including `cfg(test)`-only
                    // modules); combine with the manifest's path-level flag without clearing it.
                    for (file, entry) in loaded.minimal_ws.files.iter_mut().zip(&manifest.files) {
                        file.is_test |= entry.is_test;
                    }
                    let out = match options.layer {
                        DagLayer::Types => {
                            let types_dag = loaded.types_dag.unwrap_or_default();
                            let borrowed = BorrowedDag::from_owned(&types_dag);
                            let res = remaining_visit(&borrowed, None);
                            drop(borrowed);
                            drop_in_background((loaded.minimal_ws, types_dag));
                            res
                        }
                        DagLayer::Calls => {
                            filter_boundaries(&mut loaded.resolution, options.boundaries);
                            let (res, done_res) = scc::with_condensed_dag(
                                &loaded.minimal_ws,
                                loaded.resolution,
                                None,
                                |dag| {
                                    let bounds = options.boundaries;
                                    if save_mmap_in_driver {
                                        thread::scope(|scope| {
                                            let dir_ref = &repo_dir;
                                            let h_mmap = scope.spawn(move || {
                                                mmap_cache::save_borrowed_dag_mmap(
                                                    dir_ref,
                                                    bounds,
                                                    manifest_gen,
                                                    dag,
                                                );
                                            });
                                            let out = remaining_visit(dag, None);
                                            drop(h_mmap.join());
                                            out
                                        })
                                    } else {
                                        remaining_visit(
                                            dag,
                                            Some((&repo_dir, bounds, manifest_gen)),
                                        )
                                    }
                                },
                            );
                            drop_in_background((loaded.minimal_ws, done_res));
                            res
                        }
                        DagLayer::Both => {
                            filter_boundaries(&mut loaded.resolution, options.boundaries);
                            let (res, done_res) = scc::with_condensed_dag(
                                &loaded.minimal_ws,
                                loaded.resolution,
                                loaded.types_dag.as_ref(),
                                |dag| remaining_visit(dag, None),
                            );
                            drop_in_background((loaded.minimal_ws, done_res, loaded.types_dag));
                            res
                        }
                    };
                    return Ok((out, CacheStats::new(hits, 0_usize)));
                }
                // No file changed, but an artefact this run needs was not built from this
                // state (or is damaged): rebuild from the parse cache.
                return rebuild_from_parse_cache(
                    root,
                    registry,
                    options,
                    config,
                    save_mmap_in_driver,
                    observed_secs,
                    remaining_visit,
                );
            }
            ChangeDetection::SameTopology {
                mut manifest,
                changed,
            } if changed.len() <= cache::MAX_INCREMENTAL_FILES => {
                // The keys of the state on disk, before this run's edits are patched in.
                let cached_keys = StateKeys::of(&manifest);
                let mut patches: Vec<(FileId, ExtractedFile)> = Vec::with_capacity(changed.len());
                let mut dirty_files = FxHashSet::default();
                let mut all_exports_same = true;
                let mut parse_ok = true;

                // The manifests are unchanged (change detection hashed them), so these are the
                // mappings the cached files were extracted with.
                let go_mappings = if changed.iter().any(|item| {
                    manifest
                        .files
                        .get(item.file_idx)
                        .is_some_and(|entry| entry.language_id == "go")
                }) {
                    go_module_mappings_on_disk(
                        root,
                        manifest
                            .manifest_files
                            .iter()
                            .map(|(path, _)| path.as_str()),
                    )
                } else {
                    Vec::new()
                };

                for item in &changed {
                    let Some(entry) = manifest.files.get(item.file_idx) else {
                        parse_ok = false;
                        break;
                    };
                    let source = decode_source(&item.bytes);
                    let Some(adapter) = registry.by_id(&entry.language_id) else {
                        parse_ok = false;
                        break;
                    };
                    let Ok(mut extracted) = ExtractedFile::extract(
                        adapter,
                        entry.rel_path.clone(),
                        entry.is_test,
                        &source,
                        &manifest.meta,
                    ) else {
                        parse_ok = false;
                        break;
                    };
                    apply_go_module_resolutions_to_file(&mut extracted, &go_mappings);
                    if cache::compute_export_hash(&extracted) != entry.export_hash {
                        all_exports_same = false;
                        break;
                    }
                    let fid = FileId(u32::try_from(item.file_idx).unwrap_or(u32::MAX));
                    let _: bool = dirty_files.insert(fid);
                    patches.push((fid, extracted));
                }

                if parse_ok && all_exports_same {
                    let need_calls = options.layer != DagLayer::Types;
                    let need_types = options.layer != DagLayer::Calls;
                    if let Some(mut inc) = cache::load_incremental_cache(
                        config,
                        root,
                        registry,
                        &cached_keys,
                        need_calls,
                    ) && inc
                        .workspace
                        .patch_body_only_files(patches, options.include_tests)
                    {
                        inc.workspace.meta.skipped_files = manifest.skipped_sources();
                        inc.workspace.meta.tests_excluded = !options.include_tests;
                        // From here on `manifest` describes the patched state, and everything
                        // saved below is keyed by it.
                        for item in &changed {
                            if let Some(entry) = manifest.files.get_mut(item.file_idx) {
                                entry.stat = item.stat;
                                entry.blake3 = item.blake3;
                            }
                        }

                        // The type graph carries line numbers of every file: a run that needs
                        // it rebuilds it from the patched workspace, and a run that does not
                        // leaves the cached one to its seal (which no longer matches).
                        let (types_dag, partial_res) = thread::scope(|scope| {
                            let ws_ref = &inc.workspace;
                            let h_types =
                                need_types.then(|| scope.spawn(move || type_dag::build(ws_ref)));
                            let res = if need_calls {
                                calls::resolve_calls_only(ws_ref, registry)
                            } else {
                                calls::ResolutionOutput::default()
                            };
                            let td = h_types.map(|handle| {
                                handle
                                    .join()
                                    .unwrap_or_else(|payload| panic::resume_unwind(payload))
                            });
                            (td, res)
                        });

                        let changed_count = changed.len();
                        let hits = manifest.files.len().saturating_sub(changed_count);

                        if !need_calls {
                            let td = types_dag.unwrap_or_default();
                            let file_count = inc.workspace.files.len();
                            let mut dirty_shards = vec![false; inc.num_shards];
                            #[expect(
                                clippy::iter_over_hash_type,
                                reason = "each file sets its shard's flag: the order is immaterial"
                            )]
                            for fid in &dirty_files {
                                let shard = mmap_cache::shard_for_file(
                                    usize::try_from(fid.0).unwrap_or(usize::MAX),
                                    file_count,
                                    inc.num_shards,
                                );
                                if let Some(flag) = dirty_shards.get_mut(shard) {
                                    *flag = true;
                                }
                            }
                            cache::save_incremental_resolved_cache(
                                config,
                                root,
                                &manifest,
                                &inc.workspace,
                                inc.num_shards,
                                &dirty_shards,
                                None,
                                Some(&td),
                            );
                            let borrowed = BorrowedDag::from_owned(&td);
                            let out = visit(&borrowed, None);
                            drop(borrowed);
                            drop_in_background((inc.workspace, td));
                            return Ok((out, CacheStats::new(hits, changed_count)));
                        }

                        let (updated_slots, dirty_shards) = cache::splice_resolution_into_shards(
                            &inc.workspace,
                            inc.res_shards,
                            &dirty_files,
                            partial_res,
                        );
                        let (fresh_overrides, cached_generated, _lines_changed) =
                            inc.res_overrides.as_ref().map_or_else(
                                || (Vec::new(), Vec::new(), false),
                                |ovr| {
                                    ovr.decode_and_refresh(Some(&inc.workspace), Some(&dirty_files))
                                },
                            );
                        // A registration call in an edited body is evidence for an rpc's
                        // implementation: the generated-service edges follow the bodies.
                        let fresh_generated = if inc.workspace.generated_rpcs.is_empty() {
                            cached_generated
                        } else {
                            calls::compute_generated_service_edges(&inc.workspace, registry)
                        };

                        // Clone only the dirty resolution shards (~few MB) + the override
                        // edges (always rewritten: they are keyed by the whole state) so we can
                        // persist the updated cache concurrently with SCC condensation + output.
                        let dirty_res_clones: Vec<(usize, cache::ResolutionShard)> = updated_slots
                            .iter()
                            .enumerate()
                            .filter_map(|(idx, slot)| match slot {
                                mmap_cache::ResShardSlot::Owned(shard)
                                    if dirty_shards.get(idx).copied().unwrap_or(false) =>
                                {
                                    Some((idx, shard.clone()))
                                }
                                mmap_cache::ResShardSlot::Mapped(_)
                                | mmap_cache::ResShardSlot::Owned(_) => None,
                            })
                            .collect();
                        let overrides_save_clone =
                            (fresh_overrides.clone(), fresh_generated.clone());

                        let full_res = mmap_cache::assemble_resolution_from_slots(
                            updated_slots,
                            fresh_overrides,
                            fresh_generated,
                            options.boundaries,
                        );

                        let (out, done_res) = thread::scope(|scope| {
                            let ws_ref = &inc.workspace;
                            let manifest_ref = &manifest;
                            let td_save = types_dag.as_ref();
                            let dirty_res_ref = &dirty_res_clones;
                            let dirty_shards_ref = &dirty_shards;
                            let num_shards = inc.num_shards;
                            let over_save_ref = &overrides_save_clone;
                            let h_save = scope.spawn(move || {
                                cache::save_incremental_resolved_cache(
                                    config,
                                    root,
                                    manifest_ref,
                                    ws_ref,
                                    num_shards,
                                    dirty_shards_ref,
                                    Some((
                                        dirty_res_ref.as_slice(),
                                        over_save_ref.0.as_slice(),
                                        over_save_ref.1.as_slice(),
                                    )),
                                    td_save,
                                );
                            });
                            let repo_dir = cache::repo_cache_dir(&config.dir, root);
                            let manifest_gen =
                                StateKeys::of(&manifest).calls_dag(options.boundaries);
                            let bounds = options.boundaries;
                            let save_mmap = options.layer == DagLayer::Calls;
                            let scc_out = scc::with_condensed_dag(
                                ws_ref,
                                full_res,
                                types_dag.as_ref(),
                                |dag| {
                                    if save_mmap {
                                        if save_mmap_in_driver {
                                            thread::scope(|inner| {
                                                let dir_ref = &repo_dir;
                                                let h_mmap = inner.spawn(move || {
                                                    mmap_cache::save_borrowed_dag_mmap(
                                                        dir_ref,
                                                        bounds,
                                                        manifest_gen,
                                                        dag,
                                                    );
                                                });
                                                let out = visit(dag, None);
                                                drop(h_mmap.join());
                                                out
                                            })
                                        } else {
                                            visit(dag, Some((&repo_dir, bounds, manifest_gen)))
                                        }
                                    } else {
                                        visit(dag, None)
                                    }
                                },
                            );
                            h_save
                                .join()
                                .unwrap_or_else(|payload| panic::resume_unwind(payload));
                            scc_out
                        });
                        drop_in_background((
                            inc.workspace,
                            inc.res_overrides,
                            done_res,
                            types_dag,
                            dirty_res_clones,
                            overrides_save_clone,
                        ));
                        return Ok((out, CacheStats::new(hits, changed_count)));
                    }
                }
            }
            ChangeDetection::SameTopology {
                manifest: _,
                changed: _,
            }
            | ChangeDetection::FullRebuildNeeded => {}
        }

        // Cold populate, signature edit, or topology change.
        return rebuild_from_parse_cache(
            root,
            registry,
            options,
            config,
            save_mmap_in_driver,
            observed_secs,
            visit,
        );
    }

    let (prepared, meta) = extract_from_disk_prepared(root, registry, options.include_tests)?;
    let total_files: usize = prepared.iter().map(PrePreparedBatch::len).sum();
    let out =
        build_borrowed_dag_from_prepared(prepared, meta, registry, options, |dag| visit(dag, None));
    Ok((out, CacheStats::new(0_usize, total_files)))
}

/// The full-rebuild path of a cached run: discovers the tree, extracts every file through the
/// single-packfile parse cache (overlapping the packfile write with the manifest and
/// `Workspace` build), builds the graph, and saves every derived artefact keyed by the new
/// manifest. `observed_secs` is the clock reading from before the run looked at any file.
fn rebuild_from_parse_cache<R, F>(
    root: &Path,
    registry: &Registry,
    options: &DagOptions,
    config: &ParseCacheConfig,
    save_mmap_in_driver: bool,
    observed_secs: u64,
    visit: F,
) -> io::Result<(R, CacheStats)>
where
    F: FnOnce(&BorrowedDag<'_>, Option<mmap_cache::DagCacheSlot<'_>>) -> R,
{
    let discovered = discover::files(root, registry, cache::WALK_TEST_FILES)?;
    let (mut extracted, stamps, skipped_files, stats, pending_pack) =
        cache::extract_discovered_with_cache_deferred(
            root,
            &discovered.files,
            registry,
            &discovered.meta,
            MAX_CODE_FILE_BYTES,
            is_binary_or_ansi,
            config,
        );
    let out = thread::scope(|scope| {
        let h_pack = scope.spawn(move || pending_pack.commit());
        apply_go_module_resolutions(
            &mut extracted,
            &go_module_mappings_of(&discovered.manifests),
        );
        let manifest = cache::build_cache_manifest(
            root,
            &extracted,
            Some(&stamps),
            skipped_files,
            &discovered.meta,
            &discovered.manifests,
            options.include_tests,
            MAX_CODE_FILE_BYTES,
            observed_secs,
        );
        let mut meta = discovered.meta;
        meta.skipped_files = manifest.skipped_sources();
        let res = build_borrowed_dag_from_extracted_and_save_cache(
            extracted,
            meta,
            registry,
            options,
            config,
            root,
            &manifest,
            save_mmap_in_driver,
            visit,
        );
        h_pack
            .join()
            .unwrap_or_else(|payload| panic::resume_unwind(payload));
        res
    });
    Ok((out, stats))
}

/// The Go module mappings declared by the workspace manifests the walk read: every `go.mod`
/// (its module line and local `replace` directives) and `go.work`, wherever it sits. This is
/// what the uncached walk collects, from the same bytes the cache records digests of.
fn go_module_mappings_of(manifests: &[discover::DiscoveredManifest]) -> Vec<GoModuleMapping> {
    let mut mappings = Vec::new();
    for found in manifests {
        if let Some(content) = found
            .bytes
            .as_deref()
            .and_then(|raw| str::from_utf8(raw).ok())
        {
            record_go_manifest_mappings(&found.rel_path, content, &mut mappings);
        }
    }
    sort_go_module_mappings(&mut mappings);
    mappings
}

/// [`go_module_mappings_of`] for manifests named by path and read from disk now: used by the
/// body-only incremental path, whose change detection has just confirmed every manifest still
/// has the content the cached state was built from.
fn go_module_mappings_on_disk<'path>(
    root: &Path,
    manifest_paths: impl Iterator<Item = &'path str>,
) -> Vec<GoModuleMapping> {
    let mut mappings = Vec::new();
    let mut read_buf = Vec::new();
    for rel_path in manifest_paths {
        if let Some(content) = read_utf8_into(&root.join(rel_path), u64::MAX, &mut read_buf) {
            record_go_manifest_mappings(rel_path, content, &mut mappings);
        }
    }
    sort_go_module_mappings(&mut mappings);
    mappings
}

/// Builds paired `(base_dag, head_dag)` for diffing, reusing `ExtractedFile` HIRs across
/// untouched files in local git repos and building both DAGs concurrently via [`thread::scope`].
///
/// # Errors
///
/// Returns [`io::Error`] if `root` cannot be read or git extraction fails.
#[expect(
    clippy::too_many_lines,
    reason = "orchestrates dual base/head extraction, indexing, and DAG condensation"
)]
pub fn build_base_and_head_dags(
    root: &Path,
    registry: &Registry,
    request: &DualDagRequest<'_>,
    options: &DagOptions,
) -> io::Result<DualDagResult> {
    let base_dirty_paths = collect_base_dirty_paths(request);

    if let Some(head_map) = request.preloaded_head {
        let (head_extracted, head_meta) =
            extract_from_map(head_map, registry, options.include_tests);
        let head_files = capture_extracted_subset(&head_extracted, request.changed_paths);

        if let Some(base_map) = request.preloaded_base {
            let (base_extracted, base_meta) =
                extract_from_map(base_map, registry, options.include_tests);
            let base_files = capture_extracted_subset(&base_extracted, &base_dirty_paths);
            let (base_dag, head_dag) = thread::scope(|scope| {
                let base_handle = scope.spawn(|| {
                    build_dag_from_extracted(base_extracted, base_meta, registry, options)
                });
                let head_dag =
                    build_dag_from_extracted(head_extracted, head_meta, registry, options);
                let base_dag = base_handle
                    .join()
                    .unwrap_or_else(|panic| panic::resume_unwind(panic));
                (base_dag, head_dag)
            });
            return Ok(DualDagResult {
                base: Some(base_dag),
                head: head_dag,
                base_files,
                head_files,
            });
        }

        let head_dag = build_dag_from_extracted(head_extracted, head_meta, registry, options);
        return Ok(DualDagResult {
            base: None,
            head: head_dag,
            base_files: BTreeMap::new(),
            head_files,
        });
    }

    let (head_extracted, head_meta) = match request.head_rev {
        Some(rev) => extract_from_git_rev_parallel(root, rev, registry, options.include_tests)?,
        None => extract_from_disk(root, registry, options.include_tests)?,
    };
    let head_files = capture_extracted_subset(&head_extracted, request.changed_paths);

    let base_input = if let Some(base_rev) = request.base_rev
        && git_rev_exists(root, base_rev)
    {
        let manifest_changed = has_manifest_change(request);
        let (base_extracted, base_meta) = if manifest_changed {
            extract_from_git_rev_parallel(root, base_rev, registry, options.include_tests)?
        } else {
            let mut reused: Vec<ExtractedFile> = head_extracted
                .iter()
                .filter(|file| !request.changed_paths.contains(&file.rel_path))
                .cloned()
                .collect();
            let base_meta = head_meta.clone();
            let dirty_vec: Vec<String> = base_dirty_paths.iter().cloned().collect();
            let dirty_extracted = extract_git_paths_parallel(
                root,
                base_rev,
                &dirty_vec,
                registry,
                &base_meta,
                options.include_tests,
            );
            reused.extend(dirty_extracted);
            reused.sort_by(|left, right| left.rel_path.cmp(&right.rel_path));
            (reused, base_meta)
        };
        let base_files = capture_extracted_subset(&base_extracted, &base_dirty_paths);
        Some((base_extracted, base_meta, base_files))
    } else if let Some(base_map) = request.preloaded_base {
        let (base_extracted, base_meta) =
            extract_from_map(base_map, registry, options.include_tests);
        let base_files = capture_extracted_subset(&base_extracted, &base_dirty_paths);
        Some((base_extracted, base_meta, base_files))
    } else {
        None
    };

    if let Some((base_extracted, base_meta, base_files)) = base_input {
        let (base_dag, head_dag) = thread::scope(|scope| {
            let base_handle = scope
                .spawn(|| build_dag_from_extracted(base_extracted, base_meta, registry, options));
            let head_dag = build_dag_from_extracted(head_extracted, head_meta, registry, options);
            let base_dag = base_handle
                .join()
                .unwrap_or_else(|panic| panic::resume_unwind(panic));
            (base_dag, head_dag)
        });
        Ok(DualDagResult {
            base: Some(base_dag),
            head: head_dag,
            base_files,
            head_files,
        })
    } else {
        let head_dag = build_dag_from_extracted(head_extracted, head_meta, registry, options);
        Ok(DualDagResult {
            base: None,
            head: head_dag,
            base_files: BTreeMap::new(),
            head_files,
        })
    }
}

/// Builds a [`Dag`] from pre-extracted files and workspace metadata according to `options`.
fn build_dag_from_extracted(
    extracted: Vec<ExtractedFile>,
    mut meta: WorkspaceMeta,
    registry: &Registry,
    options: &DagOptions,
) -> Dag {
    meta.tests_excluded = !options.include_tests;
    let mut index = Workspace::build(extracted, meta, options.include_tests);

    let report = match options.layer {
        DagLayer::Types => type_dag::build(&index),
        DagLayer::Calls => {
            let mut resolution = calls::resolve_all(&index, registry);
            filter_boundaries(&mut resolution, options.boundaries);
            release_call_sites(&mut index);
            scc::condense_to_dag(&index, resolution)
        }
        DagLayer::Both => {
            let (mut call_dag, types_dag) = thread::scope(|scope| {
                let types_handle = scope.spawn(|| Box::new(type_dag::build(&index)));
                let mut resolution = calls::resolve_all(&index, registry);
                filter_boundaries(&mut resolution, options.boundaries);
                let condensed = scc::condense_to_dag(&index, resolution);
                let built_types = types_handle
                    .join()
                    .unwrap_or_else(|panic| panic::resume_unwind(panic));
                (condensed, built_types)
            });
            call_dag.companion_types_dag = Some(types_dag);
            call_dag
        }
    };

    drop_in_background(index);
    report
}

/// Builds paired `(base_dag, head_dag)` incrementally from Base to Head.
///
/// Builds Base with dependency recording and forks Head via [`IncrementalSession::update`],
/// re-resolving only files affected by the diff while overlapping Base condensation with Head
/// workspace construction.
#[must_use]
#[expect(
    clippy::implicit_hasher,
    reason = "internal workspace pipeline uses FxHashSet consistently"
)]
pub fn build_dual_dags_incremental(
    base_extracted: Vec<ExtractedFile>,
    base_meta: WorkspaceMeta,
    head_extracted: Vec<ExtractedFile>,
    head_meta: WorkspaceMeta,
    edited_paths: &FxHashSet<String>,
    registry: &Registry,
    options: &DagOptions,
) -> (Dag, Dag, IncrementalStats, IncrementalTiming) {
    let base_ws = Workspace::build(base_extracted, base_meta, options.include_tests);
    let (mut session, mut base_res) = IncrementalSession::build(&base_ws, registry);
    filter_boundaries(&mut base_res, options.boundaries);

    let (base_dag, head_ws) = thread::scope(|scope| {
        let head_ws_handle =
            scope.spawn(|| Workspace::build(head_extracted, head_meta, options.include_tests));
        let base_dag = match options.layer {
            DagLayer::Types => type_dag::build(&base_ws),
            DagLayer::Calls => scc::condense_to_dag(&base_ws, base_res),
            DagLayer::Both => {
                let mut call_dag = scc::condense_to_dag(&base_ws, base_res);
                call_dag.companion_types_dag = Some(Box::new(type_dag::build(&base_ws)));
                call_dag
            }
        };
        let head_ws = head_ws_handle
            .join()
            .unwrap_or_else(|panic| panic::resume_unwind(panic));
        (base_dag, head_ws)
    });

    let (mut head_res, stats, timing) = session.update(&base_ws, &head_ws, registry, edited_paths);
    filter_boundaries(&mut head_res, options.boundaries);

    let head_dag = match options.layer {
        DagLayer::Types => type_dag::build(&head_ws),
        DagLayer::Calls => scc::condense_to_dag(&head_ws, head_res),
        DagLayer::Both => {
            let (mut call_dag, types_dag) = thread::scope(|scope| {
                let types_handle = scope.spawn(|| Box::new(type_dag::build(&head_ws)));
                let condensed = scc::condense_to_dag(&head_ws, head_res);
                let built_types = types_handle
                    .join()
                    .unwrap_or_else(|panic| panic::resume_unwind(panic));
                (condensed, built_types)
            });
            call_dag.companion_types_dag = Some(types_dag);
            call_dag
        }
    };

    drop_in_background((base_ws, head_ws, session));
    (base_dag, head_dag, stats, timing)
}

/// Demand-driven incremental session backed by compact declaration skeletons.
///
/// Omits call sites and local variable bindings for untouched files, with lazy on-demand body
/// hydration for edited files and their invalidated [`DepKey`](uhdiff_index::dep::DepKey)
/// dependents.
#[derive(Debug)]
pub struct DemandDrivenSession {
    /// Current revision's declaration-skeleton workspace (call sites stripped after each revision).
    skeleton_ws: Workspace,
    /// Shared per-file declaration skeletons in sorted `rel_path` order (call sites & local
    /// bindings stripped), stored behind `Arc` to eliminate serial deep-clones on incremental edits.
    skeletons: Vec<Arc<ExtractedFile>>,
    /// Workspace manifest metadata.
    meta: WorkspaceMeta,
    /// Push-driven incremental resolution session holding per-file cached outputs + inverted `DepKey` index.
    session: IncrementalSession,
    /// Whether test callables are included.
    include_tests: bool,
}

/// Phase-by-phase breakdown of a [`DemandDrivenSession::update_with_edits`] call.
#[derive(Debug, Clone, Copy, Default)]
#[non_exhaustive]
pub struct DemandDrivenTiming {
    /// Time spent building the compact declaration-skeleton workspace (ms).
    pub skeleton_ws_ms: f64,
    /// Time spent computing `DemandDrivenPlan` (delta remap + diff + `DepKey` lookup) (ms).
    pub plan_ms: f64,
    /// Time spent lazily loading and hydrating call bodies for invalidated dependent files (ms).
    pub hydrate_ms: f64,
    /// Time spent resolving dirty files, updating overrides, and assembling `ResolutionOutput` (ms).
    pub resolve_ms: f64,
    /// Time spent condensing the resolved graph into a [`Dag`] (ms).
    pub scc_ms: f64,
    /// Number of untouched dependent files whose call bodies were lazily hydrated on demand.
    pub hydrated_dependents: usize,
}

impl DemandDrivenSession {
    /// Initializes a [`DemandDrivenSession`] from a full initial extraction, recording per-file
    /// [`DepKey`](uhdiff_index::dep::DepKey) dependencies and stripping untouched call bodies into
    /// compact declaration skeletons.
    #[must_use]
    pub fn from_extracted(
        mut extracted: Vec<ExtractedFile>,
        meta: WorkspaceMeta,
        registry: &Registry,
        include_tests: bool,
    ) -> (Self, calls::ResolutionOutput) {
        let skeletons: Vec<Arc<ExtractedFile>> = extracted
            .iter()
            .cloned()
            .map(|file| Arc::new(file.into_skeleton()))
            .collect();
        let mut ws = Workspace::build(mem::take(&mut extracted), meta.clone(), include_tests);
        let (session, res) = IncrementalSession::build(&ws, registry);
        ws.release_call_bodies();
        (
            Self {
                skeleton_ws: ws,
                skeletons,
                meta,
                session,
                include_tests,
            },
            res,
        )
    }

    /// Returns the number of indexed files in the current skeleton workspace.
    #[must_use]
    pub const fn file_count(&self) -> usize {
        self.skeleton_ws.files.len()
    }

    /// Persists this session's compact declaration skeletons and flat `StringInterner` into a
    /// zero-copy `.uhdm` archive.
    ///
    /// # Errors
    ///
    /// Returns [`io::Error`] if writing the archive atomically fails.
    pub fn save_skeleton_mmap(&self, path: &Path) -> io::Result<()> {
        mmap_cache::save_skeleton_archive_with_interner(
            path,
            &self.skeletons,
            Some(&self.skeleton_ws.interner),
        )
    }

    /// Opens a persisted declaration-skeleton `.uhdm` archive via `mmap` in O(1).
    ///
    /// # Errors
    ///
    /// Returns [`io::Error`] if opening, mapping, or validating the archive fails.
    pub fn open_skeleton_mmap(path: &Path) -> io::Result<mmap_cache::MmapSkeletonArchive> {
        mmap_cache::MmapSkeletonArchive::open(path)
    }

    /// Attempts to apply `edited_files` in-place on `self.skeleton_ws` without rebuilding global
    /// symbol or type-hierarchy tables. Returns `Some(diff)` on success, or `None` (leaving
    /// `self.skeleton_ws` untouched) when a structural rebuild is required.
    fn try_patch_in_place(
        &mut self,
        edited_files: &BTreeMap<String, Option<ExtractedFile>>,
    ) -> Option<uhdiff_index::InPlaceSignatureDiff> {
        let mut patches: Vec<(FileId, ExtractedFile)> = Vec::with_capacity(edited_files.len());
        for (rel_path, edit_opt) in edited_files {
            let full_file = edit_opt.as_ref()?;
            let &fid = self.skeleton_ws.files_by_path.get(rel_path.as_str())?;
            patches.push((fid, full_file.clone()));
        }
        let diff = self
            .skeleton_ws
            .patch_signatures_in_place(&patches, self.include_tests)?;
        for (fid, full_file) in patches {
            if let Some(slot) = self.skeletons.get_mut(fid.idx()) {
                *slot = Arc::new(full_file.into_skeleton());
            }
        }
        Some(diff)
    }

    /// Applies a set of edited/added/deleted files (`rel_path -> Some(full_extracted)` or `None`
    /// for deletion) using compact declaration skeletons and lazy body hydration.
    ///
    /// Untouched files are never given call bodies unless invalidated via `DepKey`, in which case
    /// `load_body(&rel_path)` is called lazily ONLY for those invalidated dependent files.
    /// Produces a [`Dag`] 100% identical to a full cold build.
    #[must_use]
    #[expect(
        clippy::too_many_lines,
        clippy::float_arithmetic,
        reason = "orchestrates skeleton rebuild, demand-driven planning, lazy dependent hydration, and condensation"
    )]
    pub fn update_with_edits<L>(
        &mut self,
        edited_files: &BTreeMap<String, Option<ExtractedFile>>,
        load_body: L,
        registry: &Registry,
        options: &DagOptions,
    ) -> (Dag, IncrementalStats, IncrementalTiming, DemandDrivenTiming)
    where
        L: Fn(&str) -> Option<ExtractedFile> + Sync,
    {
        let mut dd_timing = DemandDrivenTiming::default();
        let t_ws = Instant::now();

        let edited_paths: FxHashSet<String> = edited_files.keys().cloned().collect();
        if let Some(sig_diff) = self.try_patch_in_place(edited_files) {
            dd_timing.skeleton_ws_ms = t_ws.elapsed().as_secs_f64() * 1e3_f64;

            let t_plan = Instant::now();
            let plan = self
                .session
                .prepare_in_place_demand_driven_update(&self.skeleton_ws, &sig_diff);
            dd_timing.plan_ms = t_plan.elapsed().as_secs_f64() * 1e3_f64;

            let dirty_snapshot = plan.dirty_files.clone();
            let t_hydrate = Instant::now();
            dd_timing.hydrated_dependents = hydrate_dirty_dependents(
                &mut self.skeleton_ws,
                &plan.dirty_files,
                &edited_paths,
                &load_body,
                self.include_tests,
            );
            dd_timing.hydrate_ms = t_hydrate.elapsed().as_secs_f64() * 1e3_f64;

            let t_resolve = Instant::now();
            let (mut res, stats, inc_timing) =
                self.session
                    .finish_demand_driven_update(&self.skeleton_ws, registry, plan);
            filter_boundaries(&mut res, options.boundaries);
            dd_timing.resolve_ms = t_resolve.elapsed().as_secs_f64() * 1e3_f64;

            let t_scc = Instant::now();
            let dag = match options.layer {
                DagLayer::Types => type_dag::build(&self.skeleton_ws),
                DagLayer::Calls => scc::condense_to_dag(&self.skeleton_ws, res),
                DagLayer::Both => {
                    let ws_ref = &self.skeleton_ws;
                    let (mut call_dag, types_dag) = thread::scope(|scope| {
                        let types_handle = scope.spawn(move || Box::new(type_dag::build(ws_ref)));
                        let condensed = scc::condense_to_dag(ws_ref, res);
                        let built_types = types_handle
                            .join()
                            .unwrap_or_else(|panic| panic::resume_unwind(panic));
                        (condensed, built_types)
                    });
                    call_dag.companion_types_dag = Some(types_dag);
                    call_dag
                }
            };
            dd_timing.scc_ms = t_scc.elapsed().as_secs_f64() * 1e3_f64;

            self.skeleton_ws.release_hydrated_bodies(&dirty_snapshot);
            return (dag, stats, inc_timing, dd_timing);
        }
        let old_skeletons = mem::take(&mut self.skeletons);
        let cap = old_skeletons.len().saturating_add(edited_files.len());
        let mut next_skeletons: Vec<Arc<ExtractedFile>> = Vec::with_capacity(cap);
        let mut build_inputs: Vec<Arc<ExtractedFile>> = Vec::with_capacity(cap);

        // Merge existing shared declaration skeletons with edited/added/deleted files via O(1)
        // `Arc::clone` pointers (zero serial deep-cloning of untouched files).
        let mut seen_edited: FxHashSet<String> = FxHashSet::default();
        for skel in old_skeletons {
            if let Some(edit_opt) = edited_files.get(&skel.rel_path) {
                let _: bool = seen_edited.insert(skel.rel_path.clone());
                if let Some(full_file) = edit_opt {
                    next_skeletons.push(Arc::new(full_file.clone().into_skeleton()));
                    build_inputs.push(Arc::new(full_file.clone()));
                }
            } else {
                build_inputs.push(Arc::clone(&skel));
                next_skeletons.push(skel);
            }
        }
        for (rel_path, edit_opt) in edited_files {
            if !seen_edited.contains(rel_path)
                && let Some(full_file) = edit_opt
            {
                next_skeletons.push(Arc::new(full_file.clone().into_skeleton()));
                build_inputs.push(Arc::new(full_file.clone()));
            }
        }
        if !seen_edited.len().eq(&edited_files.len()) {
            next_skeletons.sort_unstable_by(|left, right| left.rel_path.cmp(&right.rel_path));
            build_inputs.sort_unstable_by(|left, right| left.rel_path.cmp(&right.rel_path));
        }

        let mut new_ws = Workspace::build_from_skeleton_arcs(
            &build_inputs,
            self.meta.clone(),
            self.include_tests,
            Some(self.skeleton_ws.interner.clone()),
        );
        dd_timing.skeleton_ws_ms = t_ws.elapsed().as_secs_f64() * 1e3_f64;

        // Phase 1: demand-driven invalidation over declaration skeletons (zero untouched bodies).
        let t_plan = Instant::now();
        let plan =
            self.session
                .prepare_demand_driven_update(&self.skeleton_ws, &new_ws, &edited_paths);
        dd_timing.plan_ms = t_plan.elapsed().as_secs_f64() * 1e3_f64;

        // Phase 2: lazily load and hydrate call bodies ONLY for invalidated non-edited dependents.
        let t_hydrate = Instant::now();
        let deps_to_hydrate: Vec<(FileId, String)> = plan
            .dirty_files
            .iter()
            .filter_map(|&fidx| {
                let file = new_ws.files.get(fidx)?;
                if edited_paths.contains(&file.rel_path) {
                    return None;
                }
                Some((file.id, file.rel_path.clone()))
            })
            .collect();
        dd_timing.hydrated_dependents = deps_to_hydrate.len();
        if !deps_to_hydrate.is_empty() {
            let hydrated: Vec<(FileId, ExtractedFile)> = if deps_to_hydrate.len() <= 2 {
                deps_to_hydrate
                    .into_iter()
                    .filter_map(|(fid, rel_path)| load_body(&rel_path).map(|file| (fid, file)))
                    .collect()
            } else {
                let next_idx = AtomicUsize::new(0);
                let workers = thread::available_parallelism()
                    .map_or(1, NonZeroUsize::get)
                    .min(deps_to_hydrate.len());
                let deps_ref = deps_to_hydrate.as_slice();
                let load_ref = &load_body;
                thread::scope(|scope| {
                    let handles: Vec<_> = iter::repeat_with(|| {
                        scope.spawn(|| {
                            let mut local = Vec::new();
                            loop {
                                let pos = next_idx.fetch_add(1, Ordering::Relaxed);
                                let Some((fid, rel_path)) = deps_ref.get(pos) else {
                                    break;
                                };
                                if let Some(file) = load_ref(rel_path) {
                                    local.push((*fid, file));
                                }
                            }
                            local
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
                })
            };
            _ = new_ws.hydrate_file_bodies(hydrated, self.include_tests);
        }
        dd_timing.hydrate_ms = t_hydrate.elapsed().as_secs_f64() * 1e3_f64;

        // Phase 3: resolve ONLY dirty files + incremental overrides + assemble ResolutionOutput.
        let t_resolve = Instant::now();
        let (mut res, stats, inc_timing) = self
            .session
            .finish_demand_driven_update(&new_ws, registry, plan);
        filter_boundaries(&mut res, options.boundaries);
        dd_timing.resolve_ms = t_resolve.elapsed().as_secs_f64() * 1e3_f64;

        // Phase 4: condense DAG.
        let t_scc = Instant::now();
        let dag = match options.layer {
            DagLayer::Types => type_dag::build(&new_ws),
            DagLayer::Calls => scc::condense_to_dag(&new_ws, res),
            DagLayer::Both => {
                let (mut call_dag, types_dag) = thread::scope(|scope| {
                    let types_handle = scope.spawn(|| Box::new(type_dag::build(&new_ws)));
                    let condensed = scc::condense_to_dag(&new_ws, res);
                    let built_types = types_handle
                        .join()
                        .unwrap_or_else(|panic| panic::resume_unwind(panic));
                    (condensed, built_types)
                });
                call_dag.companion_types_dag = Some(types_dag);
                call_dag
            }
        };
        dd_timing.scc_ms = t_scc.elapsed().as_secs_f64() * 1e3_f64;

        new_ws.release_call_bodies();
        let old_ws = mem::replace(&mut self.skeleton_ws, new_ws);
        self.skeletons = next_skeletons;
        drop_in_background(old_ws);

        (dag, stats, inc_timing, dd_timing)
    }

    /// Same as [`Self::update_with_edits`], but condenses via parallel zero-copy
    /// [`scc::with_condensed_dag`] and passes the [`BorrowedDag`] directly to `visit` (avoiding
    /// owned-`Dag` cloning on the JSON fast path).
    #[expect(
        clippy::too_many_lines,
        clippy::float_arithmetic,
        reason = "orchestrates skeleton rebuild, demand-driven planning, lazy hydration, and parallel BorrowedDag condensation"
    )]
    pub fn update_with_edits_borrowed<L, R, F>(
        &mut self,
        edited_files: &BTreeMap<String, Option<ExtractedFile>>,
        load_body: L,
        registry: &Registry,
        options: &DagOptions,
        visit: F,
    ) -> (R, IncrementalStats, IncrementalTiming, DemandDrivenTiming)
    where
        L: Fn(&str) -> Option<ExtractedFile> + Sync,
        F: FnOnce(&BorrowedDag<'_>) -> R,
    {
        let mut dd_timing = DemandDrivenTiming::default();
        let t_ws = Instant::now();

        let edited_paths: FxHashSet<String> = edited_files.keys().cloned().collect();
        if let Some(sig_diff) = self.try_patch_in_place(edited_files) {
            dd_timing.skeleton_ws_ms = t_ws.elapsed().as_secs_f64() * 1e3_f64;

            let t_plan = Instant::now();
            let plan = self
                .session
                .prepare_in_place_demand_driven_update(&self.skeleton_ws, &sig_diff);
            dd_timing.plan_ms = t_plan.elapsed().as_secs_f64() * 1e3_f64;

            let dirty_snapshot = plan.dirty_files.clone();
            let t_hydrate = Instant::now();
            dd_timing.hydrated_dependents = hydrate_dirty_dependents(
                &mut self.skeleton_ws,
                &plan.dirty_files,
                &edited_paths,
                &load_body,
                self.include_tests,
            );
            dd_timing.hydrate_ms = t_hydrate.elapsed().as_secs_f64() * 1e3_f64;

            let t_resolve = Instant::now();
            let (mut res, stats, inc_timing) =
                self.session
                    .finish_demand_driven_update(&self.skeleton_ws, registry, plan);
            filter_boundaries(&mut res, options.boundaries);
            dd_timing.resolve_ms = t_resolve.elapsed().as_secs_f64() * 1e3_f64;

            let t_scc = Instant::now();
            let (out, done_res) = match options.layer {
                DagLayer::Types => {
                    let td = type_dag::build(&self.skeleton_ws);
                    let borrowed = BorrowedDag::from_owned(&td);
                    let visited = visit(&borrowed);
                    drop(borrowed);
                    drop_in_background(td);
                    (visited, res)
                }
                DagLayer::Calls => scc::with_condensed_dag(&self.skeleton_ws, res, None, visit),
                DagLayer::Both => {
                    let td = type_dag::build(&self.skeleton_ws);
                    let (visited, done) =
                        scc::with_condensed_dag(&self.skeleton_ws, res, Some(&td), visit);
                    drop_in_background(td);
                    (visited, done)
                }
            };
            dd_timing.scc_ms = t_scc.elapsed().as_secs_f64() * 1e3_f64;

            self.skeleton_ws.release_hydrated_bodies(&dirty_snapshot);
            drop_in_background(done_res);
            return (out, stats, inc_timing, dd_timing);
        }
        let old_skeletons = mem::take(&mut self.skeletons);
        let cap = old_skeletons.len().saturating_add(edited_files.len());
        let mut next_skeletons: Vec<Arc<ExtractedFile>> = Vec::with_capacity(cap);
        let mut build_inputs: Vec<Arc<ExtractedFile>> = Vec::with_capacity(cap);

        let mut seen_edited: FxHashSet<String> = FxHashSet::default();
        for skel in old_skeletons {
            if let Some(edit_opt) = edited_files.get(&skel.rel_path) {
                let _: bool = seen_edited.insert(skel.rel_path.clone());
                if let Some(full_file) = edit_opt {
                    next_skeletons.push(Arc::new(full_file.clone().into_skeleton()));
                    build_inputs.push(Arc::new(full_file.clone()));
                }
            } else {
                build_inputs.push(Arc::clone(&skel));
                next_skeletons.push(skel);
            }
        }
        for (rel_path, edit_opt) in edited_files {
            if !seen_edited.contains(rel_path)
                && let Some(full_file) = edit_opt
            {
                next_skeletons.push(Arc::new(full_file.clone().into_skeleton()));
                build_inputs.push(Arc::new(full_file.clone()));
            }
        }
        if !seen_edited.len().eq(&edited_files.len()) {
            next_skeletons.sort_unstable_by(|left, right| left.rel_path.cmp(&right.rel_path));
            build_inputs.sort_unstable_by(|left, right| left.rel_path.cmp(&right.rel_path));
        }

        let mut new_ws = Workspace::build_from_skeleton_arcs(
            &build_inputs,
            self.meta.clone(),
            self.include_tests,
            Some(self.skeleton_ws.interner.clone()),
        );
        dd_timing.skeleton_ws_ms = t_ws.elapsed().as_secs_f64() * 1e3_f64;

        let t_plan = Instant::now();
        let plan =
            self.session
                .prepare_demand_driven_update(&self.skeleton_ws, &new_ws, &edited_paths);
        dd_timing.plan_ms = t_plan.elapsed().as_secs_f64() * 1e3_f64;

        let t_hydrate = Instant::now();
        let deps_to_hydrate: Vec<(FileId, String)> = plan
            .dirty_files
            .iter()
            .filter_map(|&fidx| {
                let file = new_ws.files.get(fidx)?;
                if edited_paths.contains(&file.rel_path) {
                    return None;
                }
                Some((file.id, file.rel_path.clone()))
            })
            .collect();
        dd_timing.hydrated_dependents = deps_to_hydrate.len();
        if !deps_to_hydrate.is_empty() {
            let hydrated: Vec<(FileId, ExtractedFile)> = deps_to_hydrate
                .into_iter()
                .filter_map(|(fid, rel_path)| load_body(&rel_path).map(|file| (fid, file)))
                .collect();
            _ = new_ws.hydrate_file_bodies(hydrated, self.include_tests);
        }
        dd_timing.hydrate_ms = t_hydrate.elapsed().as_secs_f64() * 1e3_f64;

        let t_resolve = Instant::now();
        let (mut res, stats, inc_timing) = self
            .session
            .finish_demand_driven_update(&new_ws, registry, plan);
        filter_boundaries(&mut res, options.boundaries);
        dd_timing.resolve_ms = t_resolve.elapsed().as_secs_f64() * 1e3_f64;

        let t_scc = Instant::now();
        let (out, done_res) = match options.layer {
            DagLayer::Types => {
                let td = type_dag::build(&new_ws);
                let borrowed = BorrowedDag::from_owned(&td);
                let visited = visit(&borrowed);
                drop(borrowed);
                drop_in_background(td);
                (visited, res)
            }
            DagLayer::Calls => scc::with_condensed_dag(&new_ws, res, None, visit),
            DagLayer::Both => {
                let td = type_dag::build(&new_ws);
                let (visited, done) = scc::with_condensed_dag(&new_ws, res, Some(&td), visit);
                drop_in_background(td);
                (visited, done)
            }
        };
        dd_timing.scc_ms = t_scc.elapsed().as_secs_f64() * 1e3_f64;

        new_ws.release_call_bodies();
        let old_ws = mem::replace(&mut self.skeleton_ws, new_ws);
        self.skeletons = next_skeletons;
        drop_in_background((old_ws, done_res));

        (out, stats, inc_timing, dd_timing)
    }
}

/// Lazily loads and hydrates call bodies in parallel ONLY for invalidated non-edited dependent
/// files in `dirty_files`, returning the count of hydrated dependents.
fn hydrate_dirty_dependents<L>(
    ws: &mut Workspace,
    dirty_files: &[usize],
    edited_paths: &FxHashSet<String>,
    load_body: &L,
    include_tests: bool,
) -> usize
where
    L: Fn(&str) -> Option<ExtractedFile> + Sync,
{
    let deps_to_hydrate: Vec<(FileId, String)> = dirty_files
        .iter()
        .filter_map(|&fidx| {
            let file = ws.files.get(fidx)?;
            if edited_paths.contains(&file.rel_path) {
                return None;
            }
            Some((file.id, file.rel_path.clone()))
        })
        .collect();
    let count = deps_to_hydrate.len();
    if count == 0 {
        return 0;
    }
    let hydrated: Vec<(FileId, ExtractedFile)> = if count <= 2 {
        deps_to_hydrate
            .into_iter()
            .filter_map(|(fid, rel_path)| load_body(&rel_path).map(|file| (fid, file)))
            .collect()
    } else {
        let next_idx = AtomicUsize::new(0);
        let workers = thread::available_parallelism()
            .map_or(1, NonZeroUsize::get)
            .min(count);
        let deps_ref = deps_to_hydrate.as_slice();
        thread::scope(|scope| {
            let handles: Vec<_> = iter::repeat_with(|| {
                scope.spawn(|| {
                    let mut local = Vec::new();
                    loop {
                        let pos = next_idx.fetch_add(1, Ordering::Relaxed);
                        let Some((fid, rel_path)) = deps_ref.get(pos) else {
                            break;
                        };
                        if let Some(file) = load_body(rel_path) {
                            local.push((*fid, file));
                        }
                    }
                    local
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
        })
    };
    _ = ws.hydrate_file_bodies(hydrated, include_tests);
    count
}

/// Builds paired `(base_dag, head_dag)` using two independent full builds (baseline for
/// verifying and benchmarking [`build_dual_dags_incremental`]).
#[must_use]
pub fn build_dual_dags_cold(
    base_extracted: Vec<ExtractedFile>,
    base_meta: WorkspaceMeta,
    head_extracted: Vec<ExtractedFile>,
    head_meta: WorkspaceMeta,
    registry: &Registry,
    options: &DagOptions,
) -> (Dag, Dag) {
    thread::scope(|scope| {
        let base_handle =
            scope.spawn(|| build_dag_from_extracted(base_extracted, base_meta, registry, options));
        let head_dag = build_dag_from_extracted(head_extracted, head_meta, registry, options);
        let base_dag = base_handle
            .join()
            .unwrap_or_else(|panic| panic::resume_unwind(panic));
        (base_dag, head_dag)
    })
}

/// Builds a [`BorrowedDag`] from an already-indexed [`Workspace`] and passes it to `visit`, then
/// drops large intermediate tables on a background thread.
fn build_borrowed_dag_from_workspace<R, F>(
    mut index: Workspace,
    registry: &Registry,
    options: &DagOptions,
    visit: F,
) -> R
where
    F: FnOnce(&BorrowedDag<'_>) -> R,
{
    match options.layer {
        DagLayer::Types => {
            let types_dag = type_dag::build(&index);
            let borrowed = BorrowedDag::from_owned(&types_dag);
            let out = visit(&borrowed);
            drop(borrowed);
            drop_in_background((index, types_dag));
            out
        }
        DagLayer::Calls => {
            let mut resolution = calls::resolve_all(&index, registry);
            filter_boundaries(&mut resolution, options.boundaries);
            release_call_sites(&mut index);
            let (out, done_resolution) = scc::with_condensed_dag(&index, resolution, None, visit);
            drop_in_background((index, done_resolution));
            out
        }
        DagLayer::Both => {
            let (types_dag, resolution) = thread::scope(|scope| {
                let types_handle = scope.spawn(|| type_dag::build(&index));
                let mut res = calls::resolve_all(&index, registry);
                filter_boundaries(&mut res, options.boundaries);
                let built_types = types_handle
                    .join()
                    .unwrap_or_else(|panic| panic::resume_unwind(panic));
                (built_types, res)
            });
            release_call_sites(&mut index);
            let (out, done_resolution) =
                scc::with_condensed_dag(&index, resolution, Some(&types_dag), visit);
            drop_in_background((index, done_resolution, types_dag));
            out
        }
    }
}

/// Builds a [`BorrowedDag`] from pre-prepared Phase-2 batches and passes it to `visit`.
fn build_borrowed_dag_from_prepared<R, F>(
    prepared: Vec<PrePreparedBatch>,
    mut meta: WorkspaceMeta,
    registry: &Registry,
    options: &DagOptions,
    visit: F,
) -> R
where
    F: FnOnce(&BorrowedDag<'_>) -> R,
{
    meta.tests_excluded = !options.include_tests;
    let index = Workspace::build_from_prepared_batches(prepared, meta);
    build_borrowed_dag_from_workspace(index, registry, options, visit)
}

/// Builds a [`BorrowedDag`] from pre-extracted files, persists the resolved-graph and symbol-table
/// cache before releasing call sites, and passes the borrowed DAG to `visit`.
#[expect(
    clippy::too_many_arguments,
    reason = "internal helper pairing extracted workspace build with resolved-graph cache save"
)]
fn build_borrowed_dag_from_extracted_and_save_cache<R, F>(
    extracted: Vec<ExtractedFile>,
    mut meta: WorkspaceMeta,
    registry: &Registry,
    options: &DagOptions,
    config: &ParseCacheConfig,
    root: &Path,
    manifest: &cache::CacheManifest,
    save_mmap_in_driver: bool,
    visit: F,
) -> R
where
    F: FnOnce(&BorrowedDag<'_>, Option<mmap_cache::DagCacheSlot<'_>>) -> R,
{
    meta.tests_excluded = !options.include_tests;
    let mut index = Workspace::build(extracted, meta, options.include_tests);

    match options.layer {
        DagLayer::Types => {
            let types_dag = type_dag::build(&index);
            cache::save_full_resolved_cache(config, root, manifest, &index, None, Some(&types_dag));
            let borrowed = BorrowedDag::from_owned(&types_dag);
            let out = visit(&borrowed, None);
            drop(borrowed);
            drop_in_background((index, types_dag));
            out
        }
        DagLayer::Calls => {
            let mut resolution = calls::resolve_all(&index, registry);
            cache::save_full_resolved_cache(
                config,
                root,
                manifest,
                &index,
                Some(&resolution),
                None,
            );
            filter_boundaries(&mut resolution, options.boundaries);
            release_call_sites(&mut index);
            let repo_dir = cache::repo_cache_dir(&config.dir, root);
            let manifest_gen = StateKeys::of(manifest).calls_dag(options.boundaries);
            let bounds = options.boundaries;
            let (out, done_resolution) = scc::with_condensed_dag(&index, resolution, None, |dag| {
                if save_mmap_in_driver {
                    thread::scope(|scope| {
                        let dir_ref = &repo_dir;
                        let h_mmap = scope.spawn(move || {
                            mmap_cache::save_borrowed_dag_mmap(dir_ref, bounds, manifest_gen, dag);
                        });
                        let res = visit(dag, None);
                        drop(h_mmap.join());
                        res
                    })
                } else {
                    visit(dag, Some((&repo_dir, bounds, manifest_gen)))
                }
            });
            drop_in_background((index, done_resolution));
            out
        }
        DagLayer::Both => {
            let (types_dag, mut resolution) = thread::scope(|scope| {
                let types_handle = scope.spawn(|| type_dag::build(&index));
                let res = calls::resolve_all(&index, registry);
                let built_types = types_handle
                    .join()
                    .unwrap_or_else(|panic| panic::resume_unwind(panic));
                (built_types, res)
            });
            cache::save_full_resolved_cache(
                config,
                root,
                manifest,
                &index,
                Some(&resolution),
                Some(&types_dag),
            );
            filter_boundaries(&mut resolution, options.boundaries);
            release_call_sites(&mut index);
            let (out, done_resolution) =
                scc::with_condensed_dag(&index, resolution, Some(&types_dag), |dag| {
                    visit(dag, None)
                });
            drop_in_background((index, done_resolution, types_dag));
            out
        }
    }
}

/// Collects the set of base-side relative paths that must be re-extracted from `base_rev`.
fn collect_base_dirty_paths(request: &DualDagRequest<'_>) -> BTreeSet<String> {
    let mut dirty = BTreeSet::new();
    for path in request.changed_paths {
        let base_path = request.old_paths.get(path).unwrap_or(path);
        let _: bool = dirty.insert(base_path.clone());
    }
    for path in request.deleted_paths {
        let _: bool = dirty.insert(path.clone());
    }
    dirty
}

/// Returns `true` if any changed, renamed, or deleted file is a workspace manifest.
fn has_manifest_change(request: &DualDagRequest<'_>) -> bool {
    request
        .changed_paths
        .iter()
        .chain(request.deleted_paths.iter())
        .chain(request.old_paths.values())
        .any(|path| is_manifest_path(path))
}

/// Returns `true` if `rel_path` is a workspace manifest affecting import resolution: one
/// [`discover::is_workspace_manifest_name`] names, or a `MODULE.bazel`.
fn is_manifest_path(rel_path: &str) -> bool {
    Path::new(rel_path)
        .file_name()
        .and_then(|name| name.to_str())
        .is_some_and(|name| name == "MODULE.bazel" || discover::is_workspace_manifest_name(name))
}

/// A Go module root discovered from `go.mod` or a local `replace` directive in `go.mod`/`go.work`,
/// mapping its module import prefix (e.g. `"example.com/root/submod"`) to its repo-relative
/// directory (`""` for the workspace root, `"submod"` for `submod/go.mod`).
#[derive(Debug, Clone, PartialEq, Eq)]
struct GoModuleMapping {
    /// Module import path prefix (e.g. `"example.com/root/submod"`).
    module_path: String,
    /// Slash-normalized repo-relative directory containing the module root (`""` for workspace root).
    rel_dir: String,
}

/// Resolves a relative Go path (e.g. `"./api"`, `"../pkg"`) against a slash-normalized
/// repo-relative base directory (`""` for workspace root). Returns `None` if it escapes the root.
fn resolve_go_rel_dir(base_dir: &str, raw_target: &str) -> Option<String> {
    let cleaned = raw_target.trim().trim_matches('"').replace('\\', "/");
    let is_local = cleaned == "."
        || cleaned == ".."
        || cleaned.starts_with("./")
        || cleaned.starts_with("../");
    if !is_local {
        return None;
    }
    let mut parts: Vec<&str> = base_dir.split('/').filter(|seg| !seg.is_empty()).collect();
    for seg in cleaned.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                let _: &str = parts.pop()?;
            }
            other => parts.push(other),
        }
    }
    Some(parts.join("/"))
}

/// Parses local `replace` directives from a `go.mod` or `go.work` file located in `rel_dir`.
fn parse_go_local_replaces(content: &str, rel_dir: &str, out: &mut Vec<GoModuleMapping>) {
    let mut in_replace_block = false;
    for raw_line in content.lines() {
        let line = raw_line.split("//").next().unwrap_or(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        if in_replace_block {
            if line == ")" || line.starts_with(')') {
                in_replace_block = false;
                continue;
            }
            if let Some(mapping) = parse_go_replace_entry(line, rel_dir) {
                out.push(mapping);
            }
            continue;
        }
        if let Some(rest) = line.strip_prefix("replace") {
            let after = rest.trim_start();
            if after.is_empty()
                || (!rest.starts_with(char::is_whitespace) && !rest.starts_with('('))
            {
                continue;
            }
            if let Some(inner) = after.strip_prefix('(') {
                let trimmed_inner = inner.trim();
                if let Some(before_close) = trimmed_inner.strip_suffix(')') {
                    if let Some(mapping) = parse_go_replace_entry(before_close.trim(), rel_dir) {
                        out.push(mapping);
                    }
                } else {
                    in_replace_block = true;
                    if let Some(mapping) = parse_go_replace_entry(trimmed_inner, rel_dir) {
                        out.push(mapping);
                    }
                }
            } else if let Some(mapping) = parse_go_replace_entry(after, rel_dir) {
                out.push(mapping);
            } else {
                // Non-local replace directive.
            }
        }
    }
}

/// Parses a single `old/mod [v1.2.3] => ./local/dir` replace entry.
fn parse_go_replace_entry(entry: &str, rel_dir: &str) -> Option<GoModuleMapping> {
    let (lhs, rhs) = entry.split_once("=>")?;
    let old_mod = lhs.split_whitespace().next()?.trim_matches('"');
    if old_mod.is_empty() {
        return None;
    }
    let mut rhs_tokens = rhs.split_whitespace();
    let target = rhs_tokens.next()?;
    // A local path replacement never has a trailing version token.
    if rhs_tokens.next().is_some() {
        return None;
    }
    let target_dir = resolve_go_rel_dir(rel_dir, target)?;
    Some(GoModuleMapping {
        module_path: old_mod.to_owned(),
        rel_dir: target_dir,
    })
}

/// Records Go module mappings from a `go.mod` or `go.work` file at `rel_path`.
fn record_go_manifest_mappings(rel_path: &str, content: &str, out: &mut Vec<GoModuleMapping>) {
    let path_obj = Path::new(rel_path);
    let file_name = path_obj.file_name().and_then(|name| name.to_str());
    let rel_dir = path_obj
        .parent()
        .and_then(Path::to_str)
        .unwrap_or("")
        .replace('\\', "/");
    if file_name == Some("go.mod") {
        if let Some(module_path) = parse_go_mod_module(content) {
            out.push(GoModuleMapping {
                module_path,
                rel_dir: rel_dir.clone(),
            });
        }
        parse_go_local_replaces(content, &rel_dir, out);
    } else if file_name == Some("go.work") {
        parse_go_local_replaces(content, &rel_dir, out);
    } else {
        // Not a Go workspace/module manifest.
    }
}

/// Sorts Go module mappings longest-module-path-prefix first and deduplicates them.
fn sort_go_module_mappings(mappings: &mut Vec<GoModuleMapping>) {
    mappings.sort_unstable_by(|left, right| {
        right
            .module_path
            .len()
            .cmp(&left.module_path.len())
            .then_with(|| left.module_path.cmp(&right.module_path))
            .then_with(|| left.rel_dir.cmp(&right.rel_dir))
    });
    mappings.dedup();
}

/// Rewrites Go import candidates on extracted Go files using discovered multi-module `go.mod` /
/// `go.work` mappings (longest module-path prefix first).
fn apply_go_module_resolutions(files: &mut [ExtractedFile], mappings: &[GoModuleMapping]) {
    if mappings.is_empty() {
        return;
    }
    for file in files {
        apply_go_module_resolutions_to_file(file, mappings);
    }
}

/// Rewrites Go import candidates on a single extracted Go file using discovered `go.mod` /
/// `go.work` mappings (longest module-path prefix first).
fn apply_go_module_resolutions_to_file(file: &mut ExtractedFile, mappings: &[GoModuleMapping]) {
    if mappings.is_empty() || file.language_id != "go" {
        return;
    }
    let count = file.hir.imports.len();
    if file.import_candidates.len() < count {
        file.import_candidates.resize_with(count, Vec::new);
    }
    if file.import_resolutions.len() < count {
        file.import_resolutions.resize(count, None);
    }
    for (idx, import) in file.hir.imports.iter().enumerate() {
        let Some(candidates) = file.import_candidates.get_mut(idx) else {
            continue;
        };
        for mapping in mappings {
            let resolved = if import.path == mapping.module_path {
                mapping.rel_dir.clone()
            } else if let Some(sub) = import
                .path
                .strip_prefix(mapping.module_path.as_str())
                .and_then(|rest| rest.strip_prefix('/'))
            {
                if mapping.rel_dir.is_empty() {
                    sub.to_owned()
                } else {
                    format!("{}/{sub}", mapping.rel_dir)
                }
            } else {
                continue;
            };
            if !candidates.contains(&resolved) {
                candidates.push(resolved);
            }
        }
        if let Some(slot) = file.import_resolutions.get_mut(idx)
            && slot.is_none()
            && let Some(first) = candidates.first()
        {
            *slot = Some(first.clone());
        }
    }
}

/// Clones the subset of `extracted` whose `rel_path` is in `wanted` (or all if `wanted` is empty).
fn capture_extracted_subset(
    extracted: &[ExtractedFile],
    wanted: &BTreeSet<String>,
) -> BTreeMap<String, ExtractedFile> {
    let mut out = BTreeMap::new();
    for file in extracted {
        if wanted.is_empty() || wanted.contains(&file.rel_path) {
            drop(out.insert(file.rel_path.clone(), file.clone()));
        }
    }
    out
}

/// Returns `true` if `rev` resolves to a valid commit/tree in the git repository at `root`.
fn git_rev_exists(root: &Path, rev: &str) -> bool {
    let spec = format!("{rev}^{{tree}}");
    Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["rev-parse", "--verify", "--quiet", &spec])
        .output()
        .is_ok_and(|output| output.status.success())
}

/// Extracts supported files and workspace manifests from an in-memory `rel_path -> source` map.
fn extract_from_map(
    files_map: &BTreeMap<String, String>,
    registry: &Registry,
    include_tests: bool,
) -> (Vec<ExtractedFile>, WorkspaceMeta) {
    let mut meta = WorkspaceMeta::default();
    let mut go_module_mappings = Vec::new();
    for (rel_path, content) in files_map {
        record_manifest(&mut meta, rel_path, content);
        record_go_manifest_mappings(rel_path, content, &mut go_module_mappings);
    }
    meta.go_modules.sort();
    meta.go_modules.dedup();
    sort_go_module_mappings(&mut go_module_mappings);

    let entries: Vec<(&String, &String)> = files_map.iter().collect();
    let mut order: Vec<usize> = (0..entries.len()).collect();
    order.sort_unstable_by(|&left, &right| {
        let left_len = entries.get(left).map_or(0, |(_, src)| src.len());
        let right_len = entries.get(right).map_or(0, |(_, src)| src.len());
        right_len.cmp(&left_len).then_with(|| left.cmp(&right))
    });
    let next = AtomicUsize::new(0);
    let workers = thread::available_parallelism()
        .map_or(1, NonZeroUsize::get)
        .min(order.len().max(1));

    let mut parsed: Vec<(usize, ExtractedFile)> = thread::scope(|scope| {
        let handles: Vec<_> = iter::repeat_with(|| {
            scope.spawn(|| {
                let mut done = Vec::new();
                loop {
                    let pos = next.fetch_add(1, Ordering::Relaxed);
                    let Some(&at) = order.get(pos) else {
                        break;
                    };
                    let Some(&(rel_path, source)) = entries.get(at) else {
                        continue;
                    };
                    if let Some(extracted_file) =
                        extract_from_source(rel_path, source, registry, &meta, include_tests)
                    {
                        done.push((at, extracted_file));
                    }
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
    parsed.sort_unstable_by_key(|(at, _)| *at);
    let mut extracted: Vec<ExtractedFile> = parsed.into_iter().map(|(_, file)| file).collect();
    apply_go_module_resolutions(&mut extracted, &go_module_mappings);
    (extracted, meta)
}

/// Lists `(rel_path, blob_oid)` pairs for all blobs in git revision `rev`, excluding `vendor/`.
fn git_ls_tree_blobs(root: &Path, rev: &str) -> io::Result<Vec<(String, String)>> {
    let list_out = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["ls-tree", "-r", "-z", rev])
        .output()?;
    if !list_out.status.success() {
        let stderr = String::from_utf8_lossy(&list_out.stderr);
        return Err(io::Error::other(format!("git ls-tree failed: {stderr}")));
    }

    let mut entries = Vec::new();
    let mut links: Vec<(String, String)> = Vec::new();
    for record in list_out.stdout.split(|&byte| byte == 0) {
        if record.is_empty() {
            continue;
        }
        let Some(tab_pos) = record.iter().position(|&byte| byte == b'\t') else {
            continue;
        };
        let (Some(meta_bytes), Some(path_bytes)) = (
            record.get(..tab_pos),
            record.get(tab_pos.saturating_add(1)..),
        ) else {
            continue;
        };
        let Ok(meta_str) = str::from_utf8(meta_bytes) else {
            continue;
        };
        let mut parts = meta_str.split_ascii_whitespace();
        let (Some(mode), Some(kind), Some(oid)) = (parts.next(), parts.next(), parts.next()) else {
            continue;
        };
        if kind != "blob" {
            continue;
        }
        let rel_path = String::from_utf8_lossy(path_bytes).into_owned();
        if rel_path.is_empty() || rel_path.starts_with("vendor/") || rel_path.contains("/vendor/") {
            continue;
        }
        if mode == GIT_SYMLINK_MODE {
            links.push((rel_path, oid.to_owned()));
        } else {
            entries.push((rel_path, oid.to_owned()));
        }
    }
    entries.sort_unstable_by(|left, right| left.0.cmp(&right.0));
    if !links.is_empty() {
        resolve_git_symlinks(root, &mut entries, &links)?;
        entries.sort_unstable_by(|left, right| left.0.cmp(&right.0));
    }
    Ok(entries)
}

/// The mode `git ls-tree` prints for a symbolic link (its blob holds the target path).
const GIT_SYMLINK_MODE: &str = "120000";

/// Longest chain of links to links followed before giving up on one.
const MAX_GIT_SYMLINK_HOPS: usize = 8;

/// Adds to `entries` (sorted by path) one `(link path, target blob)` entry per symbolic link
/// of the revision that points, directly or through other links, at a file of the revision.
///
/// This is the working-tree rule ([`discover`]) applied to a revision: a link to a file is
/// that file's content under the link's path. A link to a directory, to a path outside the
/// repository, or to nothing is not followed, so it yields no entry.
fn resolve_git_symlinks(
    root: &Path,
    entries: &mut Vec<(String, String)>,
    links: &[(String, String)],
) -> io::Result<()> {
    let mut batch = diff::GitCatFileBatch::spawn(root)?;
    let mut targets: Vec<(&str, Option<String>)> = Vec::with_capacity(links.len());
    for (link_path, oid) in links {
        let target = batch
            .read_blob_lossy(oid, Some(MAX_GIT_SYMLINK_TARGET_BYTES))?
            .and_then(|text| normalize_link_target(link_path, &text));
        targets.push((link_path.as_str(), target));
    }
    let blob_of = |path: &str, files: &[(String, String)]| {
        files
            .binary_search_by(|(candidate, _)| candidate.as_str().cmp(path))
            .ok()
            .and_then(|at| files.get(at))
            .map(|(_, oid)| oid.clone())
    };
    let mut resolved: Vec<(String, String)> = Vec::new();
    for (link_path, first_target) in &targets {
        let mut current = first_target.clone();
        for _ in 0..MAX_GIT_SYMLINK_HOPS {
            let Some(path) = current else {
                break;
            };
            if let Some(oid) = blob_of(&path, entries) {
                resolved.push(((*link_path).to_owned(), oid));
                break;
            }
            current = targets
                .iter()
                .find(|(other, _)| *other == path)
                .and_then(|(_, next)| next.clone());
        }
    }
    entries.append(&mut resolved);
    Ok(())
}

/// Longest symbolic-link target read from a revision (`PATH_MAX` on the common platforms).
const MAX_GIT_SYMLINK_TARGET_BYTES: u64 = 4096;

/// The repository-relative path the link at `link_path` names with `target`, or `None` when
/// the target is absolute or leaves the repository.
fn normalize_link_target(link_path: &str, target: &str) -> Option<String> {
    if target.is_empty() || target.starts_with('/') {
        return None;
    }
    let mut parts: Vec<&str> = link_path.split('/').collect();
    let _: Option<&str> = parts.pop();
    for part in target.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                let _: &str = parts.pop()?;
            }
            name => parts.push(name),
        }
    }
    (!parts.is_empty()).then(|| parts.join("/"))
}

/// Extracts all supported files and workspace manifests from git revision `rev` in parallel
/// using `git ls-tree -r -z` and one persistent `git cat-file --batch` process per worker thread.
pub(crate) fn extract_from_git_rev_parallel(
    root: &Path,
    rev: &str,
    registry: &Registry,
    include_tests: bool,
) -> io::Result<(Vec<ExtractedFile>, WorkspaceMeta)> {
    let entries = git_ls_tree_blobs(root, rev)?;

    let mut meta = WorkspaceMeta::default();
    let mut go_module_mappings = Vec::new();
    let mut manifest_entries = Vec::new();
    let mut source_entries = Vec::new();
    for (rel_path, oid) in entries {
        if is_manifest_path(&rel_path) {
            manifest_entries.push((rel_path, oid));
            continue;
        }
        let path_obj = Path::new(&rel_path);
        let Some(adapter) = registry.adapter_for(path_obj) else {
            continue;
        };
        let is_test = adapter.is_test_path(path_obj);
        if is_test && !include_tests {
            continue;
        }
        source_entries.push((rel_path, oid, is_test));
    }

    if !manifest_entries.is_empty() {
        let mut batch = diff::GitCatFileBatch::spawn(root)?;
        for (rel_path, oid) in &manifest_entries {
            if let Ok(Some(content)) = batch.read_blob_lossy(oid, None) {
                record_manifest(&mut meta, rel_path, &content);
                record_go_manifest_mappings(rel_path, &content, &mut go_module_mappings);
            }
        }
    }
    meta.go_modules.sort();
    meta.go_modules.dedup();
    sort_go_module_mappings(&mut go_module_mappings);

    let skipped = Mutex::new(Vec::new());
    let mut extracted =
        extract_git_blobs_parallel(root, &source_entries, registry, &meta, &skipped);
    apply_go_module_resolutions(&mut extracted, &go_module_mappings);
    meta.skipped_files = sorted_skipped(skipped);
    Ok((extracted, meta))
}

/// Extracts a list of `(rel_path, blob_oid, is_test)` entries in parallel using one persistent
/// `git cat-file --batch` worker per thread. A blob that is too large, binary or unparsable
/// is recorded in `skipped`, by the rule of [`extract_source_bytes`].
fn extract_git_blobs_parallel(
    root: &Path,
    entries: &[(String, String, bool)],
    registry: &Registry,
    meta: &WorkspaceMeta,
    skipped: &Mutex<Vec<discover::SkippedSource>>,
) -> Vec<ExtractedFile> {
    if entries.is_empty() {
        return Vec::new();
    }
    let skip = |rel_path: &str, reason: SkipReason| {
        skipped
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push(discover::SkippedSource {
                rel_path: rel_path.to_owned(),
                reason: reason.as_str(),
            });
    };
    let next = AtomicUsize::new(0);
    let workers = thread::available_parallelism()
        .map_or(1, NonZeroUsize::get)
        .min(entries.len().max(1));

    let mut parsed: Vec<(usize, ExtractedFile)> = thread::scope(|scope| {
        let handles: Vec<_> = iter::repeat_with(|| {
            scope.spawn(|| {
                let Ok(mut batch) = diff::GitCatFileBatch::spawn(root) else {
                    return Vec::new();
                };
                let mut done = Vec::new();
                loop {
                    let at = next.fetch_add(1, Ordering::Relaxed);
                    let Some((rel_path, oid, is_test)) = entries.get(at) else {
                        break;
                    };
                    let Some(adapter) = registry.adapter_for(Path::new(rel_path)) else {
                        continue;
                    };
                    let source = match batch.read_blob_lossy(oid, Some(MAX_CODE_FILE_BYTES)) {
                        Ok(Some(source)) => source,
                        Ok(None) => {
                            skip(rel_path, SkipReason::TooLarge);
                            continue;
                        }
                        Err(_) => {
                            skip(rel_path, SkipReason::Unreadable);
                            continue;
                        }
                    };
                    if is_binary_or_ansi(&source) {
                        skip(rel_path, SkipReason::Binary);
                        continue;
                    }
                    match ExtractedFile::extract(adapter, rel_path.clone(), *is_test, &source, meta)
                    {
                        Ok(file) => done.push((at, file)),
                        Err(_) => skip(rel_path, SkipReason::ParseFailed),
                    }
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
    parsed.sort_unstable_by_key(|(at, _)| *at);
    parsed.into_iter().map(|(_, file)| file).collect()
}

/// Extracts a specific list of repo-relative paths from git revision `rev` in parallel
/// using one persistent `git cat-file --batch` process per worker thread.
fn extract_git_paths_parallel(
    root: &Path,
    rev: &str,
    paths: &[String],
    registry: &Registry,
    meta: &WorkspaceMeta,
    include_tests: bool,
) -> Vec<ExtractedFile> {
    if paths.is_empty() {
        return Vec::new();
    }
    let next = AtomicUsize::new(0);
    let workers = thread::available_parallelism()
        .map_or(1, NonZeroUsize::get)
        .min(paths.len().max(1));

    let mut parsed: Vec<(usize, ExtractedFile)> = thread::scope(|scope| {
        let handles: Vec<_> = iter::repeat_with(|| {
            scope.spawn(|| {
                let Ok(mut batch) = diff::GitCatFileBatch::spawn(root) else {
                    return Vec::new();
                };
                let mut done = Vec::new();
                loop {
                    let at = next.fetch_add(1, Ordering::Relaxed);
                    let Some(rel_path) = paths.get(at) else {
                        break;
                    };
                    let path_obj = Path::new(rel_path);
                    let Some(adapter) = registry.adapter_for(path_obj) else {
                        continue;
                    };
                    let is_test = adapter.is_test_path(path_obj);
                    if is_test && !include_tests {
                        continue;
                    }
                    let Ok(Some(source)) =
                        batch.read_rev_path_lossy(rev, rel_path, Some(MAX_CODE_FILE_BYTES))
                    else {
                        continue;
                    };
                    if is_binary_or_ansi(&source) {
                        continue;
                    }
                    if let Ok(file) =
                        ExtractedFile::extract(adapter, rel_path.clone(), is_test, &source, meta)
                    {
                        done.push((at, file));
                    }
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
    parsed.sort_unstable_by_key(|(at, _)| *at);
    parsed.into_iter().map(|(_, file)| file).collect()
}

/// Extracts one in-memory source file if it matches a registered language adapter.
fn extract_from_source(
    rel_path: &str,
    source: &str,
    registry: &Registry,
    meta: &WorkspaceMeta,
    include_tests: bool,
) -> Option<ExtractedFile> {
    if u64::try_from(source.len()).is_ok_and(|len| len > MAX_CODE_FILE_BYTES)
        || is_binary_or_ansi(source)
    {
        return None;
    }
    let path_obj = Path::new(rel_path);
    let adapter = registry.adapter_for(path_obj)?;
    let is_test = adapter.is_test_path(path_obj);
    if is_test && !include_tests {
        return None;
    }
    ExtractedFile::extract(adapter, rel_path.to_owned(), is_test, source, meta).ok()
}

/// Parses a manifest file into `meta` ([`WorkspaceMeta::record_manifest`]).
fn record_manifest(meta: &mut WorkspaceMeta, rel_path: &str, content: &str) {
    meta.record_manifest(rel_path, content);
}

/// Frees the call-site and binding tables once every call is resolved and the type layer is
/// built: condensing the call graph reads only declarations, so this lowers peak memory.
fn release_call_sites(index: &mut Workspace) {
    drop_in_background((
        mem::take(&mut index.calls),
        mem::take(&mut index.calls_by_start),
        mem::take(&mut index.bindings),
        mem::take(&mut index.globals_by_name),
        mem::take(&mut index.bindings_by_file_name),
    ));
}

/// Drops `value` on a detached thread, so freeing a large table overlaps the work after it.
fn drop_in_background<T>(value: T)
where
    T: Send + 'static,
{
    drop(thread::spawn(move || drop(value)));
}

/// Discovers and extracts all supported files from the working tree on disk, using the opt-in
/// binary disk cache when `cache` is `Some`.
///
/// # Errors
///
/// Returns [`io::Error`] if `root` cannot be read.
pub fn extract_from_disk_with_cache(
    root: &Path,
    registry: &Registry,
    include_tests: bool,
    cache: Option<&ParseCacheConfig>,
) -> io::Result<(Vec<ExtractedFile>, WorkspaceMeta, CacheStats)> {
    if let Some(config) = cache {
        let discovered = discover::files(root, registry, include_tests)?;
        let (mut extracted, skipped, stats) = cache::extract_discovered_with_cache(
            root,
            &discovered.files,
            registry,
            &discovered.meta,
            MAX_CODE_FILE_BYTES,
            is_binary_or_ansi,
            config,
        );
        apply_go_module_resolutions(
            &mut extracted,
            &go_module_mappings_of(&discovered.manifests),
        );
        let mut meta = discovered.meta;
        meta.skipped_files = cache::skipped_sources(&skipped);
        return Ok((extracted, meta, stats));
    }
    let (extracted, meta) = extract_from_disk(root, registry, include_tests)?;
    let misses = extracted.len();
    Ok((extracted, meta, CacheStats::new(0_usize, misses)))
}

/// Initial per-worker reusable file read buffer capacity (256 KiB), covering almost all source
/// files in a single `read(2)` without per-file heap allocation or `fstat(2)` syscalls.
pub(crate) const READ_BUF_INITIAL_BYTES: usize = 256 * 1024;

/// Maximum number of discovered files an I/O worker keeps locally from a single directory before
/// publishing the remainder to the shared queue for other I/O workers to steal.
const LOCAL_FILE_CHUNK: usize = 8;

/// Maximum number of source files packed into a single recycled [`IoChunk`] before flushing to
/// CPU parse workers.
const IO_CHUNK_MAX_FILES: usize = 8;

/// Byte threshold at which a partially filled [`IoChunk`] is flushed to CPU parse workers so
/// large files begin parsing immediately without waiting for [`IO_CHUNK_MAX_FILES`].
const IO_CHUNK_FLUSH_BYTES: usize = 64 * 1024;

/// Maximum buffer capacity retained when recycling an [`IoChunk`] after reading an unusually
/// large file.
const IO_CHUNK_RETAIN_BYTES: usize = 512 * 1024;

/// Maximum number of dedicated I/O threads spawned for oversubscribed filesystem traversal and
/// file reading.
const MAX_IO_WORKERS: usize = 32;

/// Multiplier applied to `available_parallelism()` when sizing dedicated I/O threads.
const IO_WORKERS_MULTIPLIER: usize = 3;

/// A discovered source file queued for reading during overlapped traversal.
struct PendingFile {
    /// Absolute or root-joined path on disk.
    abs_path: PathBuf,
    /// Slash-normalized path relative to the workspace root.
    rel_path: String,
    /// Matched language adapter identifier.
    language_id: &'static str,
    /// Whether the file is classified as a test file.
    is_test: bool,
}

/// Metadata and byte slice bounds for one source file packed into an [`IoChunk`].
struct PackedFile {
    /// Slash-normalized path relative to the workspace root.
    rel_path: String,
    /// Matched language adapter identifier.
    language_id: &'static str,
    /// Whether the file is classified as a test file.
    is_test: bool,
    /// Inclusive start offset in [`IoChunk::bytes`].
    start: usize,
    /// Exclusive end offset in [`IoChunk::bytes`].
    end: usize,
}

/// Reusable batch of file contents read by an I/O worker and recycled by CPU parse workers.
struct IoChunk {
    /// Contiguous reusable read buffer (kept pre-sized to avoid re-zeroing on reuse).
    bytes: Vec<u8>,
    /// Number of valid bytes currently populated in `bytes`.
    used: usize,
    /// Packed file descriptors referencing slices within `bytes[..used]`.
    files: Vec<PackedFile>,
}

impl IoChunk {
    /// Allocates a new reusable chunk with [`READ_BUF_INITIAL_BYTES`] capacity.
    fn new() -> Self {
        Self {
            bytes: vec![0_u8; READ_BUF_INITIAL_BYTES],
            used: 0,
            files: Vec::with_capacity(IO_CHUNK_MAX_FILES),
        }
    }

    /// Wraps an existing reusable read buffer as an empty [`IoChunk`].
    fn from_buf(bytes: Vec<u8>) -> Self {
        Self {
            bytes,
            used: 0,
            files: Vec::with_capacity(IO_CHUNK_MAX_FILES),
        }
    }

    /// Resets the chunk for reuse by an I/O worker, shrinking oversized buffers.
    fn reset(&mut self) {
        self.used = 0;
        self.files.clear();
        if self.bytes.len() > IO_CHUNK_RETAIN_BYTES {
            self.bytes.truncate(READ_BUF_INITIAL_BYTES);
            self.bytes.shrink_to_fit();
        }
    }

    /// Returns `true` when no files are currently packed in this chunk.
    const fn is_empty(&self) -> bool {
        self.files.is_empty()
    }

    /// Returns `true` when this chunk has accumulated enough files or bytes to flush to CPU
    /// parse workers.
    const fn should_flush(&self) -> bool {
        self.files.len() >= IO_CHUNK_MAX_FILES || self.used >= IO_CHUNK_FLUSH_BYTES
    }

    /// Reads `pending.abs_path` directly into `self.bytes[self.used..]` without `fstat(2)` or
    /// per-file heap allocation, recording its slice in `self.files` on success.
    ///
    /// # Errors
    ///
    /// The file as the report lists it when it cannot be read or is over the size cap.
    fn append_file(&mut self, pending: PendingFile) -> Result<(), discover::SkippedSource> {
        match self.read_into(&pending.abs_path) {
            Ok((start, end)) => {
                self.files.push(PackedFile {
                    rel_path: pending.rel_path,
                    language_id: pending.language_id,
                    is_test: pending.is_test,
                    start,
                    end,
                });
                Ok(())
            }
            Err(reason) => Err(discover::SkippedSource {
                rel_path: pending.rel_path,
                reason: reason.as_str(),
            }),
        }
    }

    /// Reads all of `path` into `self.bytes[self.used..]`, returning the slice bounds.
    fn read_into(&mut self, path: &Path) -> Result<(usize, usize), SkipReason> {
        let max_len = usize::try_from(MAX_CODE_FILE_BYTES).unwrap_or(usize::MAX);
        let mut file = fs::File::open(path).map_err(|_err| SkipReason::Unreadable)?;
        let start = self.used;
        let mut pos = start;
        loop {
            let read_so_far = pos.saturating_sub(start);
            if pos == self.bytes.len() {
                if read_so_far > max_len {
                    return Err(SkipReason::TooLarge);
                }
                let max_buf_len = start.saturating_add(max_len).saturating_add(1);
                let next_len = self
                    .bytes
                    .len()
                    .saturating_mul(2)
                    .max(start.saturating_add(READ_BUF_INITIAL_BYTES))
                    .min(max_buf_len);
                if next_len <= self.bytes.len() {
                    return Err(SkipReason::TooLarge);
                }
                self.bytes.resize(next_len, 0_u8);
            }
            let Some(dst) = self.bytes.get_mut(pos..) else {
                return Err(SkipReason::Unreadable);
            };
            match file.read(dst) {
                Ok(0) => break,
                Ok(bytes_read) => {
                    pos = pos.saturating_add(bytes_read);
                    if pos.saturating_sub(start) > max_len {
                        return Err(SkipReason::TooLarge);
                    }
                }
                Err(err) if err.kind() == io::ErrorKind::Interrupted => {}
                Err(_) => return Err(SkipReason::Unreadable),
            }
        }
        self.used = pos;
        Ok((start, pos))
    }
}

/// Bounded queue and buffer recycler connecting oversubscribed I/O workers to CPU parse workers.
struct ChunkPipeState {
    /// Filled chunks waiting for CPU parse workers (LIFO for L2/L3 cache warmth).
    ready: Vec<IoChunk>,
    /// Recycled empty chunks available to I/O workers.
    free: Vec<IoChunk>,
    /// Total chunks allocated so far (lazily grown up to `max_chunks`).
    allocated: usize,
    /// Upper bound on in-flight chunks providing backpressure from CPU to I/O workers.
    max_chunks: usize,
    /// Set to `true` once all I/O workers have flushed their final chunk and exited.
    io_done: bool,
}

/// Synchronization wrapper around [`ChunkPipeState`].
struct ChunkPipe {
    /// Protected queue and recycler state.
    state: Mutex<ChunkPipeState>,
    /// Notified when a chunk becomes ready for CPU workers or `io_done` flips to `true`.
    ready_cv: Condvar,
    /// Notified when a CPU worker recycles an empty chunk back to `free`.
    free_cv: Condvar,
}

impl ChunkPipe {
    /// Creates a bounded recycled-chunk pipe pre-seeded with `initial_buf`.
    fn new(max_chunks: usize, initial_buf: Vec<u8>) -> Self {
        let cap = max_chunks.max(1);
        let mut free = Vec::with_capacity(cap);
        free.push(IoChunk::from_buf(initial_buf));
        Self {
            state: Mutex::new(ChunkPipeState {
                ready: Vec::with_capacity(cap),
                free,
                allocated: 1,
                max_chunks: cap,
                io_done: false,
            }),
            ready_cv: Condvar::new(),
            free_cv: Condvar::new(),
        }
    }

    /// Acquires an empty [`IoChunk`] from the recycler, lazily allocating up to `max_chunks` or
    /// blocking until a CPU worker recycles one.
    fn acquire_free(&self) -> IoChunk {
        let mut state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        loop {
            if let Some(chunk) = state.free.pop() {
                drop(state);
                return chunk;
            }
            if state.allocated < state.max_chunks {
                state.allocated = state.allocated.saturating_add(1);
                drop(state);
                return IoChunk::new();
            }
            state = self
                .free_cv
                .wait(state)
                .unwrap_or_else(PoisonError::into_inner);
        }
    }

    /// Submits a filled [`IoChunk`] to CPU workers and immediately acquires a replacement empty
    /// chunk in a single lock acquisition.
    fn submit_and_acquire(&self, chunk: IoChunk) -> IoChunk {
        let mut state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        state.ready.push(chunk);
        self.ready_cv.notify_one();
        loop {
            if let Some(next_chunk) = state.free.pop() {
                drop(state);
                return next_chunk;
            }
            if state.allocated < state.max_chunks {
                state.allocated = state.allocated.saturating_add(1);
                drop(state);
                return IoChunk::new();
            }
            state = self
                .free_cv
                .wait(state)
                .unwrap_or_else(PoisonError::into_inner);
        }
    }

    /// Submits a final chunk (if non-empty) or returns an empty chunk back to `free` without
    /// waiting for a replacement.
    fn finish_chunk(&self, chunk: IoChunk) {
        let mut state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        if chunk.is_empty() {
            state.free.push(chunk);
            drop(state);
            self.free_cv.notify_one();
        } else {
            state.ready.push(chunk);
            drop(state);
            self.ready_cv.notify_one();
        }
    }

    /// Signals CPU workers that all I/O workers have finished and no further chunks will arrive.
    fn mark_io_done(&self) {
        let mut state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        state.io_done = true;
        drop(state);
        self.ready_cv.notify_all();
    }

    /// Pops the next ready [`IoChunk`] for a CPU parse worker, returning `None` once all I/O
    /// workers have finished and the queue is drained.
    fn pop_ready(&self) -> Option<IoChunk> {
        let mut state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        loop {
            if let Some(chunk) = state.ready.pop() {
                drop(state);
                return Some(chunk);
            }
            if state.io_done {
                drop(state);
                return None;
            }
            state = self
                .ready_cv
                .wait(state)
                .unwrap_or_else(PoisonError::into_inner);
        }
    }

    /// Returns a processed chunk to the I/O recycler after resetting it.
    fn recycle(&self, mut chunk: IoChunk) {
        chunk.reset();
        let mut state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        state.free.push(chunk);
        drop(state);
        self.free_cv.notify_one();
    }
}

/// Immutable parameters shared across overlapped discovery/extraction workers.
#[derive(Clone, Copy)]
struct OverlappedContext<'ctx> {
    /// Workspace root path.
    root: &'ctx Path,
    /// Registered language adapters.
    registry: &'ctx Registry,
    /// Extraction metadata (only `bazel_module_name` from root `MODULE.bazel` affects extraction).
    extract_meta: &'ctx WorkspaceMeta,
    /// Whether the declarations of test files are indexed (not `--exclude-tests`).
    include_tests: bool,
    /// Whether the walk reads test files at all. A graph run always does, and leaves
    /// `--exclude-tests` to the index (see `cache::WALK_TEST_FILES`).
    scan_tests: bool,
    /// Every discovered source file a worker could not turn into an [`ExtractedFile`], with
    /// the reason. Rarely touched, so one lock for all workers.
    skipped: &'ctx Mutex<Vec<discover::SkippedSource>>,
}

impl OverlappedContext<'_> {
    /// Records a file that is left out of the graph.
    fn skip(&self, skipped: discover::SkippedSource) {
        self.skipped
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push(skipped);
    }

    /// Extracts one packed file, recording it as skipped when that fails.
    fn extract_packed(&self, packed: PackedFile, raw: &[u8]) -> Option<ExtractedFile> {
        match extract_source_bytes(
            self.registry,
            self.extract_meta,
            packed.rel_path,
            packed.language_id,
            packed.is_test,
            raw,
        ) {
            Ok(file) => Some(file),
            Err(skipped) => {
                self.skip(skipped);
                None
            }
        }
    }
}

/// The skipped files `workers` recorded, as [`WorkspaceMeta::skipped_files`] holds them.
fn sorted_skipped(workers: Mutex<Vec<discover::SkippedSource>>) -> Vec<discover::SkippedSource> {
    let mut skipped = workers.into_inner().unwrap_or_else(PoisonError::into_inner);
    skipped.sort();
    skipped
}

/// Turns the bytes of one discovered source file into its [`ExtractedFile`].
///
/// Every reader (the cache in `cache::process_one_file`, the uncached workers here, the git
/// blob readers) applies the same rule, so a file is in the graph or skipped for the same
/// reason whichever way it was read: the bytes are decoded as UTF-8 with invalid sequences
/// replaced ([`decode_source`]), content that looks binary is skipped, and so is a file its
/// language's parser rejects outright.
///
/// # Errors
///
/// The file as the report lists it, with the reason it is skipped.
fn extract_source_bytes(
    registry: &Registry,
    meta: &WorkspaceMeta,
    rel_path: String,
    language_id: &str,
    is_test: bool,
    raw: &[u8],
) -> Result<ExtractedFile, discover::SkippedSource> {
    let source = decode_source(raw);
    if is_binary_or_ansi(&source) {
        return Err(discover::SkippedSource {
            rel_path,
            reason: SkipReason::Binary.as_str(),
        });
    }
    let Some(adapter) = registry.by_id(language_id) else {
        return Err(discover::SkippedSource {
            rel_path,
            reason: SkipReason::ParseFailed.as_str(),
        });
    };
    ExtractedFile::extract(adapter, rel_path.clone(), is_test, &source, meta).map_err(|_err| {
        discover::SkippedSource {
            rel_path,
            reason: SkipReason::ParseFailed.as_str(),
        }
    })
}

/// Per-worker outputs accumulated without locking, merged deterministically after joining.
#[derive(Default)]
struct ExtractBatch {
    /// Extracted HIR files.
    extracted: Vec<ExtractedFile>,
    /// Discovered `go.mod` module paths.
    go_modules: Vec<String>,
    /// Discovered Go `(module_path, rel_dir)` mappings from `go.mod` and `go.work`.
    go_module_mappings: Vec<GoModuleMapping>,
    /// Discovered `Cargo.toml` `(rel_dir, content)` pairs.
    cargo_tomls: Vec<(String, String)>,
    /// Discovered TS/JS module-mapping manifests `(rel_path, content)`
    /// ([`discover::WorkspaceMeta::record_manifest`]).
    js_manifests: Vec<(String, String)>,
}

/// Shared work-stealing state for overlapped directory traversal and file extraction.
struct OverlappedQueue {
    /// Directories waiting to be scanned.
    dirs: Vec<PathBuf>,
    /// Overflow files published from large directories for parallel extraction.
    files: Vec<PendingFile>,
    /// Number of workers currently holding local work.
    active: usize,
}

/// Discovers and extracts all supported files from the working tree on disk.
///
/// Runs in a single overlapped pass with per-worker reusable read buffers (no Phase 1 -> Phase 2
/// barrier, no per-file `fstat(2)` or `lstat(2)` on regular files, and zero per-file content
/// allocations).
///
/// # Errors
///
/// Returns an [`io::Error`] if `root` is not a directory or cannot be traversed.
pub fn extract_from_disk(
    root: &Path,
    registry: &Registry,
    include_tests: bool,
) -> io::Result<(Vec<ExtractedFile>, WorkspaceMeta)> {
    if !root.is_dir() {
        return Err(io::Error::new(
            io::ErrorKind::NotFound,
            format!("not a directory: '{}'", root.display()),
        ));
    }

    let mut read_buf = vec![0_u8; READ_BUF_INITIAL_BYTES];
    let mut root_batch = ExtractBatch::default();
    let mut initial_subdirs = Vec::new();
    let mut root_files = Vec::new();
    let mut bazel_module_name = None;

    scan_dir_for_extract(
        root,
        root,
        true,
        registry,
        include_tests,
        &mut read_buf,
        &mut bazel_module_name,
        &mut root_batch,
        &mut initial_subdirs,
        &mut root_files,
    )?;

    let extract_meta = WorkspaceMeta {
        bazel_module_name: bazel_module_name.clone(),
        ..WorkspaceMeta::default()
    };
    let skipped = Mutex::new(Vec::new());
    let ctx = OverlappedContext {
        root,
        registry,
        extract_meta: &extract_meta,
        include_tests,
        scan_tests: include_tests,
        skipped: &skipped,
    };

    let cpu_workers = thread::available_parallelism().map_or(1, NonZeroUsize::get);

    // If the workspace has a single top-level directory and no root source files, expand it once
    // serially so tiny repos avoid thread spawns while deep single-root repos fan out immediately.
    if cpu_workers > 1
        && initial_subdirs.len() == 1
        && root_files.is_empty()
        && let Some(only_dir) = initial_subdirs.pop()
    {
        let mut ignored_bazel = None;
        if scan_dir_for_extract(
            root,
            &only_dir,
            false,
            registry,
            include_tests,
            &mut read_buf,
            &mut ignored_bazel,
            &mut root_batch,
            &mut initial_subdirs,
            &mut root_files,
        )
        .is_err()
        {
            // Ignore unreadable subdirectories, matching recursive traversal semantics.
        }
    }

    let batches = if cpu_workers <= 1 || (initial_subdirs.is_empty() && root_files.len() <= 1) {
        extract_serial(
            ctx,
            initial_subdirs,
            root_files,
            &mut read_buf,
            &mut root_batch,
        );
        Vec::new()
    } else {
        extract_parallel(ctx, initial_subdirs, root_files, cpu_workers, read_buf)
    };

    let (extracted, mut meta) = merge_extract_batches(root_batch, batches, bazel_module_name);
    meta.skipped_files = sorted_skipped(skipped);
    Ok((extracted, meta))
}

/// Discovers, extracts, and immediately pre-prepares all supported files from the working tree.
///
/// Produces per-worker [`PrePreparedBatch`]es by fusing Phase 1 + Phase 2 + Phase 3a while each
/// file's HIR is still hot in L1/L2 cache.
///
/// # Errors
///
/// Returns an [`io::Error`] if `root` is not a directory or cannot be traversed.
#[expect(
    clippy::too_many_lines,
    reason = "overlapped directory scan, parallel extraction+pre-preparation, and manifest merge"
)]
pub fn extract_from_disk_prepared(
    root: &Path,
    registry: &Registry,
    include_tests: bool,
) -> io::Result<(Vec<PrePreparedBatch>, WorkspaceMeta)> {
    if !root.is_dir() {
        return Err(io::Error::new(
            io::ErrorKind::NotFound,
            format!("not a directory: '{}'", root.display()),
        ));
    }

    let mut read_buf = vec![0_u8; READ_BUF_INITIAL_BYTES];
    let mut root_batch = ExtractBatch::default();
    let mut initial_subdirs = Vec::new();
    let mut root_files = Vec::new();
    let mut bazel_module_name = None;

    scan_dir_for_extract(
        root,
        root,
        true,
        registry,
        cache::WALK_TEST_FILES,
        &mut read_buf,
        &mut bazel_module_name,
        &mut root_batch,
        &mut initial_subdirs,
        &mut root_files,
    )?;

    let extract_meta = WorkspaceMeta {
        bazel_module_name: bazel_module_name.clone(),
        ..WorkspaceMeta::default()
    };
    let skipped = Mutex::new(Vec::new());
    let ctx = OverlappedContext {
        root,
        registry,
        extract_meta: &extract_meta,
        include_tests,
        scan_tests: cache::WALK_TEST_FILES,
        skipped: &skipped,
    };

    let cpu_workers = thread::available_parallelism().map_or(1, NonZeroUsize::get);

    if cpu_workers > 1
        && initial_subdirs.len() == 1
        && root_files.is_empty()
        && let Some(only_dir) = initial_subdirs.pop()
    {
        let mut ignored_bazel = None;
        if scan_dir_for_extract(
            root,
            &only_dir,
            false,
            registry,
            cache::WALK_TEST_FILES,
            &mut read_buf,
            &mut ignored_bazel,
            &mut root_batch,
            &mut initial_subdirs,
            &mut root_files,
        )
        .is_err()
        {
            // Ignore unreadable subdirectories, matching recursive traversal semantics.
        }
    }

    let (mut prepared_batches, manifest_batches) =
        if cpu_workers <= 1 || (initial_subdirs.is_empty() && root_files.len() <= 1) {
            extract_serial(
                ctx,
                initial_subdirs,
                root_files,
                &mut read_buf,
                &mut root_batch,
            );
            let mut single = PrePreparedBatch::new();
            for file in mem::take(&mut root_batch.extracted) {
                single.push_extracted(file, include_tests);
            }
            (vec![single], Vec::new())
        } else {
            extract_parallel_prepared(ctx, initial_subdirs, root_files, cpu_workers, read_buf)
        };

    let mut all_go_modules = root_batch.go_modules;
    let mut all_go_mappings = root_batch.go_module_mappings;
    let mut all_cargo_tomls = root_batch.cargo_tomls;
    let mut all_js_manifests = root_batch.js_manifests;
    for mut batch in manifest_batches {
        all_go_modules.append(&mut batch.go_modules);
        all_go_mappings.append(&mut batch.go_module_mappings);
        all_cargo_tomls.append(&mut batch.cargo_tomls);
        all_js_manifests.append(&mut batch.js_manifests);
    }

    all_go_modules.sort();
    all_go_modules.dedup();
    sort_go_module_mappings(&mut all_go_mappings);
    if !all_go_mappings.is_empty() {
        for batch in &mut prepared_batches {
            for file in batch.files_mut() {
                apply_go_module_resolutions_to_indexed_file(file, &all_go_mappings);
            }
        }
    }
    all_cargo_tomls.sort_unstable_by(|(left_dir, _), (right_dir, _)| left_dir.cmp(right_dir));

    let mut meta = WorkspaceMeta {
        go_modules: all_go_modules,
        bazel_module_name,
        ..WorkspaceMeta::default()
    };
    for (rel_dir, content) in all_cargo_tomls {
        meta.record_cargo_toml(&rel_dir, &content);
    }
    for (rel_path, content) in all_js_manifests {
        meta.record_manifest(&rel_path, &content);
    }
    meta.skipped_files = sorted_skipped(skipped);

    Ok((prepared_batches, meta))
}

/// Rewrites Go import candidates on a pre-prepared [`IndexedFile`] using discovered multi-module
/// `go.mod` / `go.work` mappings (longest module-path prefix first).
fn apply_go_module_resolutions_to_indexed_file(
    file: &mut IndexedFile,
    mappings: &[GoModuleMapping],
) {
    if mappings.is_empty() || file.language_id != "go" {
        return;
    }
    let count = file.imports.len();
    if file.import_candidates.len() < count {
        file.import_candidates.resize_with(count, Vec::new);
    }
    if file.import_resolutions.len() < count {
        file.import_resolutions.resize(count, None);
    }
    for (idx, import) in file.imports.iter().enumerate() {
        let Some(candidates) = file.import_candidates.get_mut(idx) else {
            continue;
        };
        for mapping in mappings {
            let resolved = if import.path == mapping.module_path {
                mapping.rel_dir.clone()
            } else if let Some(sub) = import
                .path
                .strip_prefix(mapping.module_path.as_str())
                .and_then(|rest| rest.strip_prefix('/'))
            {
                if mapping.rel_dir.is_empty() {
                    sub.to_owned()
                } else {
                    format!("{}/{sub}", mapping.rel_dir)
                }
            } else {
                continue;
            };
            if !candidates.contains(&resolved) {
                candidates.push(resolved);
            }
        }
        if let Some(slot) = file.import_resolutions.get_mut(idx)
            && slot.is_none()
            && let Some(first) = candidates.first()
        {
            *slot = Some(first.clone());
        }
    }
}

/// Runs split oversubscribed I/O discovery/reading feeding `cpu_workers` parse+pre-prepare
/// threads via a bounded recycled [`IoChunk`] pipe.
fn extract_parallel_prepared(
    ctx: OverlappedContext<'_>,
    initial_subdirs: Vec<PathBuf>,
    root_files: Vec<PendingFile>,
    cpu_workers: usize,
    caller_read_buf: Vec<u8>,
) -> (Vec<PrePreparedBatch>, Vec<ExtractBatch>) {
    let io_workers = cpu_workers
        .saturating_mul(IO_WORKERS_MULTIPLIER)
        .clamp(2, MAX_IO_WORKERS);
    let max_chunks = io_workers.saturating_add(cpu_workers.saturating_mul(2));
    let io_queue = Mutex::new(OverlappedQueue {
        dirs: initial_subdirs,
        files: root_files,
        active: 0,
    });
    let io_condvar = Condvar::new();
    let remaining_io = AtomicUsize::new(io_workers);
    let chunk_pipe = ChunkPipe::new(max_chunks, caller_read_buf);
    let spawned_cpu = cpu_workers.saturating_sub(1);

    thread::scope(|scope| {
        let io_handles: Vec<_> = iter::repeat_with(|| {
            scope.spawn(|| {
                let batch = run_io_worker(ctx, &io_queue, &io_condvar, &chunk_pipe);
                if remaining_io.fetch_sub(1, Ordering::AcqRel) == 1 {
                    chunk_pipe.mark_io_done();
                }
                batch
            })
        })
        .take(io_workers)
        .collect();

        let cpu_handles: Vec<_> =
            iter::repeat_with(|| scope.spawn(|| run_cpu_worker_prepared(ctx, &chunk_pipe)))
                .take(spawned_cpu)
                .collect();

        let caller_batch = run_cpu_worker_prepared(ctx, &chunk_pipe);

        let mut prepared = Vec::with_capacity(cpu_workers);
        prepared.push(caller_batch);
        for handle in cpu_handles {
            let batch = handle
                .join()
                .unwrap_or_else(|payload| panic::resume_unwind(payload));
            prepared.push(batch);
        }
        let mut manifests = Vec::with_capacity(io_workers);
        for handle in io_handles {
            let batch = handle
                .join()
                .unwrap_or_else(|payload| panic::resume_unwind(payload));
            manifests.push(batch);
        }
        (prepared, manifests)
    })
}

/// CPU parse+pre-prepare worker loop that parses each file from an [`IoChunk`] and immediately
/// lowers it into a worker-local [`PrePreparedBatch`] while its HIR is still hot in cache.
fn run_cpu_worker_prepared(ctx: OverlappedContext<'_>, pipe: &ChunkPipe) -> PrePreparedBatch {
    let mut local = PrePreparedBatch::new();
    while let Some(mut chunk) = pipe.pop_ready() {
        for packed in chunk.files.drain(..) {
            let Some(raw) = chunk.bytes.get(packed.start..packed.end) else {
                continue;
            };
            if let Some(file) = ctx.extract_packed(packed, raw) {
                local.push_extracted(file, ctx.include_tests);
            }
        }
        pipe.recycle(chunk);
    }
    local
}

/// Merges per-worker extraction batches into a deterministic `(files, WorkspaceMeta)` pair and
/// applies Go multi-module import resolutions.
fn merge_extract_batches(
    mut root_batch: ExtractBatch,
    mut batches: Vec<ExtractBatch>,
    bazel_module_name: Option<String>,
) -> (Vec<ExtractedFile>, WorkspaceMeta) {
    let mut total_extracted = root_batch.extracted.len();
    let mut total_go_modules = root_batch.go_modules.len();
    let mut total_go_mappings = root_batch.go_module_mappings.len();
    let mut total_cargo_tomls = root_batch.cargo_tomls.len();
    for batch in &batches {
        total_extracted = total_extracted.saturating_add(batch.extracted.len());
        total_go_modules = total_go_modules.saturating_add(batch.go_modules.len());
        total_go_mappings = total_go_mappings.saturating_add(batch.go_module_mappings.len());
        total_cargo_tomls = total_cargo_tomls.saturating_add(batch.cargo_tomls.len());
    }

    let mut extracted = Vec::with_capacity(total_extracted);
    let mut all_go_modules = Vec::with_capacity(total_go_modules);
    let mut all_go_mappings = Vec::with_capacity(total_go_mappings);
    let mut all_cargo_tomls = Vec::with_capacity(total_cargo_tomls);

    let mut all_js_manifests = mem::take(&mut root_batch.js_manifests);
    extracted.append(&mut root_batch.extracted);
    all_go_modules.append(&mut root_batch.go_modules);
    all_go_mappings.append(&mut root_batch.go_module_mappings);
    all_cargo_tomls.append(&mut root_batch.cargo_tomls);
    for batch in &mut batches {
        extracted.append(&mut batch.extracted);
        all_go_modules.append(&mut batch.go_modules);
        all_go_mappings.append(&mut batch.go_module_mappings);
        all_cargo_tomls.append(&mut batch.cargo_tomls);
        all_js_manifests.append(&mut batch.js_manifests);
    }

    extracted.sort_unstable_by(|left, right| left.rel_path.cmp(&right.rel_path));
    all_go_modules.sort();
    all_go_modules.dedup();
    sort_go_module_mappings(&mut all_go_mappings);
    apply_go_module_resolutions(&mut extracted, &all_go_mappings);
    all_cargo_tomls.sort_unstable_by(|(left_dir, _), (right_dir, _)| left_dir.cmp(right_dir));

    let mut meta = WorkspaceMeta {
        go_modules: all_go_modules,
        bazel_module_name,
        ..WorkspaceMeta::default()
    };
    for (rel_dir, content) in all_cargo_tomls {
        meta.record_cargo_toml(&rel_dir, &content);
    }
    for (rel_path, content) in all_js_manifests {
        meta.record_manifest(&rel_path, &content);
    }

    (extracted, meta)
}

/// Walks and extracts all remaining directories and files serially on the calling thread.
fn extract_serial(
    ctx: OverlappedContext<'_>,
    mut dirs: Vec<PathBuf>,
    mut pending_files: Vec<PendingFile>,
    read_buf: &mut Vec<u8>,
    out: &mut ExtractBatch,
) {
    let mut ignored_bazel = None;
    loop {
        while let Some(pending) = pending_files.pop() {
            if let Some(file) = extract_pending(pending, ctx, read_buf) {
                out.extracted.push(file);
            }
        }
        let Some(dir) = dirs.pop() else {
            break;
        };
        if scan_dir_for_extract(
            ctx.root,
            &dir,
            false,
            ctx.registry,
            ctx.scan_tests,
            read_buf,
            &mut ignored_bazel,
            out,
            &mut dirs,
            &mut pending_files,
        )
        .is_err()
        {
            // Ignore unreadable subdirectories.
        }
    }
}

/// Runs split oversubscribed I/O discovery/reading feeding `cpu_workers` parse/extract threads
/// (including the calling thread) via a bounded recycled [`IoChunk`] pipe.
fn extract_parallel(
    ctx: OverlappedContext<'_>,
    initial_subdirs: Vec<PathBuf>,
    root_files: Vec<PendingFile>,
    cpu_workers: usize,
    caller_read_buf: Vec<u8>,
) -> Vec<ExtractBatch> {
    let io_workers = cpu_workers
        .saturating_mul(IO_WORKERS_MULTIPLIER)
        .clamp(2, MAX_IO_WORKERS);
    let max_chunks = io_workers.saturating_add(cpu_workers.saturating_mul(2));
    let io_queue = Mutex::new(OverlappedQueue {
        dirs: initial_subdirs,
        files: root_files,
        active: 0,
    });
    let io_condvar = Condvar::new();
    let remaining_io = AtomicUsize::new(io_workers);
    let chunk_pipe = ChunkPipe::new(max_chunks, caller_read_buf);
    let spawned_cpu = cpu_workers.saturating_sub(1);

    thread::scope(|scope| {
        let io_handles: Vec<_> = iter::repeat_with(|| {
            scope.spawn(|| {
                let batch = run_io_worker(ctx, &io_queue, &io_condvar, &chunk_pipe);
                if remaining_io.fetch_sub(1, Ordering::AcqRel) == 1 {
                    chunk_pipe.mark_io_done();
                }
                batch
            })
        })
        .take(io_workers)
        .collect();

        let cpu_handles: Vec<_> =
            iter::repeat_with(|| scope.spawn(|| run_cpu_worker(ctx, &chunk_pipe)))
                .take(spawned_cpu)
                .collect();

        let caller_batch = run_cpu_worker(ctx, &chunk_pipe);

        let mut batches = Vec::with_capacity(cpu_workers.saturating_add(io_workers));
        batches.push(caller_batch);
        for handle in cpu_handles {
            let batch = handle
                .join()
                .unwrap_or_else(|payload| panic::resume_unwind(payload));
            batches.push(batch);
        }
        for handle in io_handles {
            let batch = handle
                .join()
                .unwrap_or_else(|payload| panic::resume_unwind(payload));
            batches.push(batch);
        }
        batches
    })
}

/// Dedicated I/O worker loop that scans directories, collects manifests, reads matching source
/// files into recycled [`IoChunk`]s, and publishes them to CPU parse workers.
fn run_io_worker(
    ctx: OverlappedContext<'_>,
    queue: &Mutex<OverlappedQueue>,
    condvar: &Condvar,
    pipe: &ChunkPipe,
) -> ExtractBatch {
    let mut manifests = ExtractBatch::default();
    let mut manifest_buf: Vec<u8> = Vec::new();
    let mut local_subdirs: Vec<PathBuf> = Vec::new();
    let mut local_files: Vec<PendingFile> = Vec::new();
    let mut current_dir: Option<PathBuf> = None;
    let mut is_active = false;
    let mut ignored_bazel = None;
    let mut chunk: Option<IoChunk> = None;

    loop {
        if let Some(pending) = local_files.pop() {
            let active_chunk = chunk.get_or_insert_with(|| pipe.acquire_free());
            if let Err(skipped) = active_chunk.append_file(pending) {
                ctx.skip(skipped);
            }
            if active_chunk.should_flush()
                && let Some(full_chunk) = chunk.take()
            {
                chunk = Some(pipe.submit_and_acquire(full_chunk));
            }
            continue;
        }

        if let Some(dir) = current_dir.take() {
            drop(scan_dir_for_extract(
                ctx.root,
                &dir,
                false,
                ctx.registry,
                ctx.scan_tests,
                &mut manifest_buf,
                &mut ignored_bazel,
                &mut manifests,
                &mut local_subdirs,
                &mut local_files,
            ));
            if publish_scan_results(
                queue,
                condvar,
                &mut local_subdirs,
                &mut local_files,
                &mut current_dir,
            ) {
                continue;
            }
        }

        // No local work remaining: release our active slot (if held) and claim the next item.
        let mut state = queue.lock().unwrap_or_else(PoisonError::into_inner);
        if is_active {
            state.active = state.active.saturating_sub(1);
        }
        loop {
            if let Some(next_dir) = state.dirs.pop() {
                state.active = state.active.saturating_add(1);
                is_active = true;
                drop(state);
                current_dir = Some(next_dir);
                break;
            }
            if let Some(next_file) = state.files.pop() {
                state.active = state.active.saturating_add(1);
                is_active = true;
                drop(state);
                local_files.push(next_file);
                break;
            }
            if state.active == 0 {
                drop(state);
                condvar.notify_all();
                if let Some(final_chunk) = chunk.take() {
                    pipe.finish_chunk(final_chunk);
                }
                return manifests;
            }
            if chunk.as_ref().is_some_and(|held| !held.is_empty()) {
                drop(state);
                if let Some(partial) = chunk.take() {
                    pipe.finish_chunk(partial);
                }
                state = queue.lock().unwrap_or_else(PoisonError::into_inner);
                continue;
            }
            state = condvar.wait(state).unwrap_or_else(PoisonError::into_inner);
        }
    }
}

/// Publishes discovered subdirectories and overflow files to `queue`, keeping one local item for
/// the calling I/O worker and returning `true` when local work remains.
fn publish_scan_results(
    queue: &Mutex<OverlappedQueue>,
    condvar: &Condvar,
    local_subdirs: &mut Vec<PathBuf>,
    local_files: &mut Vec<PendingFile>,
    current_dir: &mut Option<PathBuf>,
) -> bool {
    if !local_files.is_empty() {
        if !local_subdirs.is_empty() || local_files.len() > LOCAL_FILE_CHUNK {
            let mut state = queue.lock().unwrap_or_else(PoisonError::into_inner);
            state.dirs.append(local_subdirs);
            if local_files.len() > LOCAL_FILE_CHUNK {
                state.files.extend(local_files.drain(LOCAL_FILE_CHUNK..));
            }
            drop(state);
            condvar.notify_all();
        }
        return true;
    }

    if local_subdirs.len() == 1 {
        *current_dir = local_subdirs.pop();
        return true;
    }

    if let Some(next_dir) = local_subdirs.pop() {
        *current_dir = Some(next_dir);
        let pushed = local_subdirs.len();
        let mut state = queue.lock().unwrap_or_else(PoisonError::into_inner);
        state.dirs.append(local_subdirs);
        drop(state);
        if pushed == 1 {
            condvar.notify_one();
        } else {
            condvar.notify_all();
        }
        return true;
    }

    false
}

/// CPU parse/extract worker loop that drains filled [`IoChunk`]s from `pipe`, parses each packed
/// file without touching the filesystem, and recycles the buffer back to the I/O pool.
fn run_cpu_worker(ctx: OverlappedContext<'_>, pipe: &ChunkPipe) -> ExtractBatch {
    let mut local = ExtractBatch::default();
    while let Some(mut chunk) = pipe.pop_ready() {
        for packed in chunk.files.drain(..) {
            let Some(raw) = chunk.bytes.get(packed.start..packed.end) else {
                continue;
            };
            if let Some(file) = ctx.extract_packed(packed, raw) {
                local.extracted.push(file);
            }
        }
        pipe.recycle(chunk);
    }
    local
}

/// Scans one directory non-recursively, recording manifests into `out`, child directories into
/// `subdirs`, and matching source files into `pending_files` without `lstat(2)` on regular files.
#[expect(
    clippy::too_many_arguments,
    reason = "internal directory-scan helper avoiding temporary wrapper allocations"
)]
fn scan_dir_for_extract(
    root: &Path,
    dir: &Path,
    is_root: bool,
    registry: &Registry,
    include_tests: bool,
    read_buf: &mut Vec<u8>,
    bazel_module_name: &mut Option<String>,
    out: &mut ExtractBatch,
    subdirs: &mut Vec<PathBuf>,
    pending_files: &mut Vec<PendingFile>,
) -> io::Result<()> {
    for entry_res in fs::read_dir(dir)? {
        let Ok(entry) = entry_res else {
            continue;
        };
        let Ok(file_type) = entry.file_type() else {
            continue;
        };
        let path = entry.path();

        if file_type.is_symlink() {
            // Follow file symlinks, but skip directory symlinks to avoid cycles.
            let Ok(meta) = fs::metadata(&path) else {
                continue;
            };
            if !meta.is_file() {
                continue;
            }
        } else if file_type.is_dir() {
            let name = entry.file_name();
            let name_str = name.to_string_lossy();
            if discover::is_skipped_dir(&path, &name_str) {
                continue;
            }
            subdirs.push(path);
            continue;
        } else {
            // Non-directory, non-symlink entry: proceed without `stat(2)`.
        }

        let name = entry.file_name();
        let name_str = name.to_string_lossy();

        // Also a Starlark source file (its `use_extension` calls): go on to the adapter match.
        if name_str == "MODULE.bazel"
            && is_root
            && let Some(content) = read_utf8_into(&path, MAX_CODE_FILE_BYTES, read_buf)
        {
            *bazel_module_name = parse_bazel_module_name(content);
        }

        if name_str == "Cargo.toml" {
            if let Some(content) = read_utf8_into(&path, MAX_CODE_FILE_BYTES, read_buf) {
                let rel_dir = normalize_rel_path(dir.strip_prefix(root).unwrap_or(dir));
                out.cargo_tomls.push((rel_dir, content.to_owned()));
            }
            continue;
        }

        if name_str == "go.mod" {
            if let Some(content) = read_utf8_into(&path, MAX_CODE_FILE_BYTES, read_buf) {
                let rel_dir = normalize_rel_path(dir.strip_prefix(root).unwrap_or(dir));
                if let Some(module_path) = parse_go_mod_module(content) {
                    out.go_modules.push(module_path.clone());
                    out.go_module_mappings.push(GoModuleMapping {
                        module_path,
                        rel_dir: rel_dir.clone(),
                    });
                }
                parse_go_local_replaces(content, &rel_dir, &mut out.go_module_mappings);
            }
            continue;
        }

        if name_str == "go.work" {
            if let Some(content) = read_utf8_into(&path, MAX_CODE_FILE_BYTES, read_buf) {
                let rel_dir = normalize_rel_path(dir.strip_prefix(root).unwrap_or(dir));
                parse_go_local_replaces(content, &rel_dir, &mut out.go_module_mappings);
            }
            continue;
        }

        if discover::is_workspace_manifest_name(&name_str) {
            // A TS/JS module-mapping manifest (`package.json`, `tsconfig.json`, ..).
            if let Some(content) = read_utf8_into(&path, MAX_CODE_FILE_BYTES, read_buf) {
                let rel_path = normalize_rel_path(path.strip_prefix(root).unwrap_or(&path));
                out.js_manifests.push((rel_path, content.to_owned()));
            }
            continue;
        }

        // Root-relative, as discovery gives it: a directory rule (Go `testdata/`, a `tests/`
        // directory) must not depend on where the workspace sits.
        let rel_path_obj = path.strip_prefix(root).unwrap_or(&path);
        let Some(adapter) = registry.adapter_for(rel_path_obj) else {
            continue;
        };
        let is_test = adapter.is_test_path(rel_path_obj);
        if is_test && !include_tests {
            continue;
        }

        let rel_path = normalize_rel_path(path.strip_prefix(root).unwrap_or(&path));
        pending_files.push(PendingFile {
            abs_path: path,
            rel_path,
            language_id: adapter.id(),
            is_test,
        });
    }

    Ok(())
}

/// Converts a relative [`Path`] to a slash-normalized [`String`] without extra allocation when
/// no backslashes are present.
fn normalize_rel_path(path: &Path) -> String {
    let raw = path.to_string_lossy();
    if raw.contains('\\') {
        raw.replace('\\', "/")
    } else {
        raw.into_owned()
    }
}

/// Reads `path` into the reusable `buf` without calling `fstat(2)` or allocating per file,
/// returning `None` if opening/reading fails or if the file exceeds `max_bytes`.
pub(crate) fn read_file_into<'buf>(
    path: &Path,
    max_bytes: u64,
    buf: &'buf mut Vec<u8>,
) -> Option<&'buf [u8]> {
    let max_len = usize::try_from(max_bytes).unwrap_or(usize::MAX);
    let mut file = fs::File::open(path).ok()?;
    let mut len = 0_usize;
    loop {
        if len == buf.len() {
            if len > max_len {
                return None;
            }
            let next_len = buf
                .len()
                .saturating_mul(2)
                .max(READ_BUF_INITIAL_BYTES)
                .min(max_len.saturating_add(1));
            if next_len <= buf.len() {
                return None;
            }
            buf.resize(next_len, 0_u8);
        }
        let dst = buf.get_mut(len..)?;
        match file.read(dst) {
            Ok(0) => break,
            Ok(n) => {
                len = len.saturating_add(n);
                if len > max_len {
                    return None;
                }
            }
            Err(err) if err.kind() == io::ErrorKind::Interrupted => {}
            Err(_) => return None,
        }
    }
    buf.get(..len)
}

/// Reads `path` into `buf` and captures its stat identity via `fstat(2)` on the already-open
/// file descriptor, BEFORE reading: a write that races with the read then leaves a timestamp
/// later than the recorded one, which the next change detection sees.
///
/// # Errors
///
/// The reason the file cannot be indexed: larger than `max_bytes`, or unreadable.
pub(crate) fn read_file_with_stamp_into<'buf>(
    path: &Path,
    max_bytes: u64,
    buf: &'buf mut Vec<u8>,
) -> Result<(&'buf [u8], FileStat), SkipReason> {
    let max_len = usize::try_from(max_bytes).unwrap_or(usize::MAX);
    let mut file = fs::File::open(path).map_err(|_err| SkipReason::Unreadable)?;
    let stat = file
        .metadata()
        .map(|meta| FileStat::of(&meta))
        .map_err(|_err| SkipReason::Unreadable)?;
    if stat.size > max_bytes {
        return Err(SkipReason::TooLarge);
    }
    let mut len = 0_usize;
    loop {
        if len == buf.len() {
            if len > max_len {
                return Err(SkipReason::TooLarge);
            }
            let next_len = buf
                .len()
                .saturating_mul(2)
                .max(READ_BUF_INITIAL_BYTES)
                .min(max_len.saturating_add(1));
            if next_len <= buf.len() {
                return Err(SkipReason::TooLarge);
            }
            buf.resize(next_len, 0_u8);
        }
        let dst = buf.get_mut(len..).ok_or(SkipReason::Unreadable)?;
        match file.read(dst) {
            Ok(0) => break,
            Ok(n) => {
                len = len.saturating_add(n);
                if len > max_len {
                    return Err(SkipReason::TooLarge);
                }
            }
            Err(err) if err.kind() == io::ErrorKind::Interrupted => {}
            Err(_) => return Err(SkipReason::Unreadable),
        }
    }
    let bytes = buf.get(..len).ok_or(SkipReason::Unreadable)?;
    Ok((bytes, stat))
}

/// Reads `path` as UTF-8 into the reusable `buf` without per-file heap allocation.
fn read_utf8_into<'buf>(path: &Path, max_bytes: u64, buf: &'buf mut Vec<u8>) -> Option<&'buf str> {
    let bytes = read_file_into(path, max_bytes, buf)?;
    str::from_utf8(bytes).ok()
}

/// The text of a source file's `bytes`: UTF-8 as it is, anything else with each invalid
/// sequence replaced by U+FFFD. Every path that turns file content into source text goes
/// through this (disk and `git` revisions, cached and not), so the same bytes always parse to
/// the same thing. Line numbers are those of the file; in a file that is not UTF-8, bytes
/// outside ASCII (in practice comments and string literals in a legacy encoding) are not
/// preserved.
pub(crate) fn decode_source(bytes: &[u8]) -> Cow<'_, str> {
    String::from_utf8_lossy(bytes)
}

/// Maximum source file size (8 MiB) read for AST extraction. A larger file is listed in the
/// report's `skipped_files` as "too large" rather than indexed: extraction time is not linear
/// in file size for every adapter (a generated 26 MB Python file of 560 000 functions did not
/// finish in three minutes), so the cap stays until that is.
const MAX_CODE_FILE_BYTES: u64 = 8 * 1024 * 1024;

/// Leading bytes inspected to reject binary or ANSI-escape-corrupted files before parsing.
const SNIFF_BYTES: usize = 8192;

/// Returns `true` if `source` looks like a binary or ANSI-escaped output fixture (NUL byte or
/// ANSI CSI `\x1b[` sequence in the leading [`SNIFF_BYTES`]).
fn is_binary_or_ansi(source: &str) -> bool {
    let sample = source.as_bytes();
    let prefix = sample
        .get(..sample.len().min(SNIFF_BYTES))
        .unwrap_or(sample);
    prefix.contains(&0) || prefix.windows(2).any(|pair| pair == b"\x1b[")
}

/// Reads and extracts one queued source file using the worker's reusable `read_buf`.
fn extract_pending(
    file: PendingFile,
    ctx: OverlappedContext<'_>,
    read_buf: &mut Vec<u8>,
) -> Option<ExtractedFile> {
    let raw = match read_file_with_stamp_into(&file.abs_path, MAX_CODE_FILE_BYTES, read_buf) {
        Ok((raw, _stat)) => raw,
        Err(reason) => {
            ctx.skip(discover::SkippedSource {
                rel_path: file.rel_path,
                reason: reason.as_str(),
            });
            return None;
        }
    };
    match extract_source_bytes(
        ctx.registry,
        ctx.extract_meta,
        file.rel_path,
        file.language_id,
        file.is_test,
        raw,
    ) {
        Ok(extracted) => Some(extracted),
        Err(skipped) => {
            ctx.skip(skipped);
            None
        }
    }
}

/// Applies `--boundaries` filtering to external hits, and to the opaque chain steps that start
/// at an external head of the same kind, before DAG condensation.
fn filter_boundaries(resolution: &mut calls::ResolutionOutput, mode: BoundaryMode) {
    if mode == BoundaryMode::All {
        return;
    }
    resolution
        .externals
        .retain(|hit| mmap_cache::keep_ext_kind(hit.kind, mode));
    resolution
        .opaque
        .retain(|chain| mmap_cache::keep_ext_kind(chain.kind, mode));
}

#[cfg(test)]
mod tests {
    use std::path::Path;
    use std::{env, fs, io, process};

    use super::{extract_from_disk, read_file_into};
    use uhdiff_hir::hir;
    use uhdiff_hir::language::{Adapter, Registry};
    use uhdiff_hir::parse::treesitter::ParseError;

    struct StubAdapter;

    #[expect(
        clippy::missing_trait_methods,
        reason = "test stub relies on default Adapter hooks"
    )]
    impl Adapter for StubAdapter {
        fn id(&self) -> &'static str {
            "stub"
        }

        fn matches_path(&self, path: &Path) -> bool {
            path.extension().and_then(|ext| ext.to_str()) == Some("stub")
        }

        fn is_test_path(&self, path: &Path) -> bool {
            path.file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| name.ends_with("_test.stub"))
        }

        fn extract(&self, _source: &str) -> Result<hir::File, ParseError> {
            Ok(hir::File::default())
        }

        fn is_stdlib_import(&self, _import_path: &str) -> bool {
            false
        }

        fn is_builtin(&self, _name: &str) -> bool {
            false
        }
    }

    #[test]
    #[expect(
        clippy::panic_in_result_fn,
        reason = "unit test propagates fixture I/O errors via `?` and asserts expectations"
    )]
    fn reusable_read_buffer_handles_empty_growth_limit_and_reuse() -> io::Result<()> {
        let dir = env::temp_dir().join(format!("uhdiff_pipeline_read_buf_{}", process::id()));
        if dir.exists() {
            drop(fs::remove_dir_all(&dir));
        }
        fs::create_dir_all(&dir)?;

        let empty = dir.join("empty.txt");
        let small = dir.join("small.txt");
        let exact = dir.join("exact.txt");
        let over = dir.join("over.txt");
        fs::write(&empty, b"")?;
        fs::write(&small, b"hello world")?;
        fs::write(&exact, vec![b'a'; 64])?;
        fs::write(&over, vec![b'b'; 65])?;

        let mut buf = vec![0_u8; 8];
        let empty_res = read_file_into(&empty, 64, &mut buf).map(<[u8]>::to_vec);
        let small_res = read_file_into(&small, 64, &mut buf).map(<[u8]>::to_vec);
        let exact_res = read_file_into(&exact, 64, &mut buf).map(<[u8]>::to_vec);
        let over_res = read_file_into(&over, 64, &mut buf).map(<[u8]>::to_vec);
        let reuse_res = read_file_into(&small, 64, &mut buf).map(<[u8]>::to_vec);

        drop(fs::remove_dir_all(&dir));

        assert_eq!(empty_res.as_deref(), Some(&b""[..]));
        assert_eq!(small_res.as_deref(), Some(&b"hello world"[..]));
        assert_eq!(exact_res.as_deref(), Some([b'a'; 64].as_slice()));
        assert_eq!(over_res, None);
        assert_eq!(reuse_res.as_deref(), Some(&b"hello world"[..]));
        Ok(())
    }

    #[test]
    #[expect(
        clippy::panic_in_result_fn,
        reason = "unit test propagates fixture I/O errors via `?` and asserts expectations"
    )]
    fn overlapped_extract_from_disk_is_deterministic_and_captures_manifests() -> io::Result<()> {
        let base = env::temp_dir().join(format!("uhdiff_pipeline_overlap_{}", process::id()));
        if base.exists() {
            drop(fs::remove_dir_all(&base));
        }
        fs::create_dir_all(base.join("alpha/nested"))?;
        fs::create_dir_all(base.join("beta/many"))?;
        fs::create_dir_all(base.join("target/debug"))?;
        fs::create_dir_all(base.join("bazel-out/bin"))?;

        fs::write(base.join("MODULE.bazel"), "module(name = \"demo\")\n")?;
        fs::write(base.join("alpha/go.mod"), "module example.com/alpha\n")?;
        fs::write(
            base.join("beta/Cargo.toml"),
            "[package]\nname = \"beta-pkg\"\n",
        )?;
        fs::write(base.join("alpha/nested/a.stub"), "fn a() {}")?;
        for idx in 0_u8..12_u8 {
            fs::write(
                base.join(format!("beta/many/f_{idx:02}.stub")),
                format!("fn f{idx}() {{}}"),
            )?;
        }
        fs::write(base.join("beta/c_test.stub"), "fn t() {}")?;
        fs::write(base.join("beta/binary.stub"), b"abc\0def")?;
        fs::write(
            base.join("target/CACHEDIR.TAG"),
            "Signature: 8a477f597d28d172789f06886806bc55",
        )?;
        fs::write(base.join("target/debug/ignored.stub"), "ignored")?;
        fs::write(base.join("bazel-out/bin/ignored.stub"), "ignored")?;

        let mut registry = Registry::new();
        registry.register(StubAdapter);

        let (first_files, first_meta) = extract_from_disk(&base, &registry, true)?;
        let (second_files, second_meta) = extract_from_disk(&base, &registry, true)?;
        let (no_tests_files, _) = extract_from_disk(&base, &registry, false)?;
        let missing = extract_from_disk(&base.join("does_not_exist"), &registry, true);

        drop(fs::remove_dir_all(&base));

        assert_eq!(first_meta, second_meta);
        let first_paths: Vec<&str> = first_files
            .iter()
            .map(|file| file.rel_path.as_str())
            .collect();
        let second_paths: Vec<&str> = second_files
            .iter()
            .map(|file| file.rel_path.as_str())
            .collect();
        assert_eq!(first_paths, second_paths);
        assert_eq!(first_paths.len(), 14);
        assert_eq!(no_tests_files.len(), 13);
        assert!(
            first_paths
                .windows(2)
                .all(|pair| matches!(pair, [left, right] if left < right))
        );
        assert_eq!(first_meta.bazel_module_name.as_deref(), Some("demo"));
        assert_eq!(first_meta.go_modules, ["example.com/alpha"]);
        assert_eq!(
            first_meta.packages.get("beta_pkg").map(String::as_str),
            Some("beta")
        );
        assert_eq!(
            missing.err().map(|err| err.kind()),
            Some(io::ErrorKind::NotFound)
        );
        Ok(())
    }
}
