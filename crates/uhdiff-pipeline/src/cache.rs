//! Opt-in fast zero-copy `.uhdm` flat packfile disk cache for parsed [`ExtractedFile`] values.
//!
//! Stores parsed file HIRs in a single atomic `.uhdm` flat packfile (`parse_base.uhdm`) plus tiny
//! incremental delta overlays (`parse_delta_XXXX.uhdm`) under `<cache_dir>/<repo_key>/`. Packfiles
//! are memory-mapped in O(1) via `uhdiff-mmap` (`FlatArchive`), searched by sorted
//! `(blake3, path_hash, lang_flags)` index rows with zero heap allocation, and automatically
//! compacted back into `parse_base.uhdm` once delta count or size exceeds the compaction threshold.
//! Corrupted, truncated, or schema-mismatched packfiles are ignored gracefully and rebuilt
//! atomically on save.

use alloc::collections::{BTreeMap, BTreeSet};
use core::cmp::Reverse;
use core::iter;
use core::mem;
use core::num::NonZeroUsize;
use core::str;
use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::fs;
use std::io;
use std::panic;
use std::path::{Path, PathBuf};
use std::process::{self, Command};
use std::sync::{Condvar, Mutex, PoisonError};
use std::thread;
use std::time::{SystemTime, UNIX_EPOCH};

use crate::mmap_cache::{
    self, MAX_GRAPH_SHARDS, MmapResOverrides, MmapResShard, MmapSymtabShard, MmapSymtabTables,
    ResShardSlot,
};
use crate::pipeline::{
    BoundaryMode, READ_BUF_INITIAL_BYTES, read_file_into, read_file_with_stamp_into,
};
use uhdiff_hir::edge::{Confidence, DispatchKind, ExternalKind, PossibleReason, UnresolvedCall};
use uhdiff_hir::fx::{FxBuildHasher, FxHashMap, FxHashSet};
use uhdiff_hir::hir::{
    Binding, BindingSource, CallSite, Callable, CallableKind, ContextualArg, ExportMember, Field,
    File as HirFile, GeneratedName, ImplementsEvidence, Import, MethodSig, ModDecl, Param,
    ReturnedValue, TraitImpl, TypeDecl, TypeKind, Visibility,
};
use uhdiff_hir::ids::{CallableId, FileId, TypeId};
use uhdiff_hir::intern::{StringInterner, SymId};
use uhdiff_hir::language::{Registry, Subtyping};
use uhdiff_hir::parse::discover::{self, DiscoveredFile, WorkspaceMeta};
use uhdiff_hir::parse::treesitter::Span;
use uhdiff_index::{
    CachedSymtabParts, ExtractedFile, FileFlags, IndexedBinding, IndexedBindingExtra, IndexedCall,
    IndexedCallExtra, IndexedCallable, IndexedFile, IndexedType, TypeBaseEntry, Workspace,
};
use uhdiff_mmap::rows::{ParsePackEntryRow, ParsePackMetaRow};
use uhdiff_mmap::{FlatArchive, FlatArchiveWriter};
use uhdiff_report::{Dag, DagEdge, DagNode, DagNodeKind, DagStats, ExternalBoundary};
use uhdiff_resolve::calls::{ExternalHit, ResolutionOutput, ResolvedEdge};

/// Binary parse-packfile schema version; bumped whenever the layout or `ExtractedFile` fields change.
const PARSE_PACK_SCHEMA_VERSION: u32 = 3_u32;

/// `.uhdm` section tag for `[ParsePackMetaRow; 1]`.
const TAG_PARSE_META: u32 = 201_u32;

/// `.uhdm` section tag for sorted `&[ParsePackEntryRow]`.
const TAG_PARSE_INDEX: u32 = 202_u32;

/// `.uhdm` section tag for contiguous serialized `ExtractedFile` payload bytes.
const TAG_PARSE_PAYLOADS: u32 = 203_u32;

/// `ParsePackMetaRow::flags` bit indicating a delta overlay packfile.
const PARSE_PACK_FLAG_DELTA: u32 = 1_u32;

/// Filename of the base parse-cache flat packfile inside `<cache_dir>/<repo_key>/`.
const PARSE_BASE_FILENAME: &str = "parse_base.uhdm";

/// Filename prefix for incremental delta overlay packfiles.
const PARSE_DELTA_PREFIX: &str = "parse_delta_";

/// Filename suffix for incremental delta overlay packfiles.
const PARSE_DELTA_SUFFIX: &str = ".uhdm";

/// Maximum number of delta overlay files allowed before automatic compaction into `parse_base.uhdm`.
const MAX_DELTA_FILES: usize = 16_usize;

/// Denominator for size-based compaction: compact when total delta bytes exceed `base_bytes / 10`.
const COMPACTION_RATIO_DENOM: usize = 10_usize;

/// Minimum total delta bytes (64 KiB) before size-ratio compaction triggers (avoids compacting tiny
/// repos on the very first edit while `MAX_DELTA_FILES` still bounds delta count).
const MIN_COMPACT_DELTA_BYTES: usize = 64_usize * 1024_usize;

/// Maximum preallocated vector capacity when decoding untrusted cache counts.
const MAX_PREALLOC_ITEMS: usize = 4096_usize;

/// Maximum recursion depth allowed when decoding nested [`BindingSource::OrFallback`] values.
const MAX_BINDING_DEPTH: usize = 64_usize;

/// Configuration for the opt-in disk parse cache.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct ParseCacheConfig {
    /// Root directory where per-repository cache shards are stored.
    pub dir: PathBuf,
    /// Retained for backwards compatibility as a no-op: cache lookups always read source files
    /// once and verify their 256-bit BLAKE3 content hash.
    pub verify_content_hash: bool,
}

impl ParseCacheConfig {
    /// Creates a new [`ParseCacheConfig`] rooted at `dir` with content-addressed BLAKE3 validation.
    #[must_use]
    pub const fn new(dir: PathBuf) -> Self {
        Self {
            dir,
            verify_content_hash: true,
        }
    }

    /// Backwards-compatible no-op builder; BLAKE3 content verification is always enabled.
    #[must_use]
    pub const fn with_verify_content_hash(mut self, verify_content_hash: bool) -> Self {
        self.verify_content_hash = verify_content_hash;
        self
    }
}

/// Hit/miss counters reported by cached disk extraction.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
#[non_exhaustive]
#[expect(
    clippy::module_name_repetitions,
    reason = "conventional cache statistics type name"
)]
pub struct CacheStats {
    /// Number of files satisfied from the disk cache without re-parsing.
    pub hits: usize,
    /// Number of files parsed from disk (cold miss, modification, or corrupt shard).
    pub misses: usize,
}

impl CacheStats {
    /// Creates a new [`CacheStats`] counter pair.
    #[must_use]
    pub const fn new(hits: usize, misses: usize) -> Self {
        Self { hits, misses }
    }

    /// Total number of extracted files (`hits + misses`).
    #[must_use]
    pub const fn total(self) -> usize {
        self.hits.saturating_add(self.misses)
    }
}

/// Cached stat + BLAKE3 stamp collected during parse-cache extraction so manifest construction
/// avoids a redundant second pass over all source files on disk.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ExtractedFileStamp {
    /// File byte size on disk.
    pub size: u64,
    /// Last modification timestamp seconds since Unix epoch.
    pub mtime_secs: i64,
    /// Last modification timestamp sub-second nanoseconds.
    pub mtime_nanos: u32,
    /// 256-bit BLAKE3 content hash of the source file bytes.
    pub blake3: [u8; 32],
}

/// Identifies which memory-mapped packfile layer owns a cached payload slice.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PackLayerRef {
    /// Base packfile (`parse_base.uhdm`).
    Base,
    /// Delta overlay packfile at `LoadedPackStack::deltas[idx]`.
    Delta(usize),
}

/// One validated, memory-mapped `.uhdm` parse-cache packfile (base or delta).
#[derive(Debug)]
struct LoadedPackLayer {
    /// Zero-copy validated `.uhdm` flat archive.
    archive: FlatArchive,
}

impl LoadedPackLayer {
    /// Opens `path` via `mmap` and validates its parse-packfile metadata, index, and payload
    /// sections in O(1). Returns `None` on any I/O, truncation, corruption, or schema mismatch.
    fn open_validated(path: &Path, expected_meta_hash: u64, expect_delta: bool) -> Option<Self> {
        let archive = FlatArchive::open(path).ok()?;
        let meta = archive
            .section_slice::<ParsePackMetaRow>(TAG_PARSE_META)?
            .first()
            .copied()?;
        if meta.schema_version != PARSE_PACK_SCHEMA_VERSION {
            return None;
        }
        if meta.meta_hash != expected_meta_hash {
            return None;
        }
        if ((meta.flags & PARSE_PACK_FLAG_DELTA) != 0) != expect_delta {
            return None;
        }
        let index = archive.section_slice::<ParsePackEntryRow>(TAG_PARSE_INDEX)?;
        let expected_count = usize::try_from(meta.entry_count).ok()?;
        if index.len() != expected_count {
            return None;
        }
        let _payloads = archive.section_bytes(TAG_PARSE_PAYLOADS)?;
        Some(Self { archive })
    }

    /// Binary-searches the sorted `mmap` index for `(blake3, path_hash, lang_flags)` with zero
    /// heap allocations, returning `(payload_offset, payload_len, payload_bytes)`.
    #[inline]
    fn lookup(
        &self,
        blake3: &[u8; 32],
        path_hash: u64,
        lang_flags: u32,
    ) -> Option<(u64, u32, &[u8])> {
        let index = self
            .archive
            .section_slice::<ParsePackEntryRow>(TAG_PARSE_INDEX)?;
        let payloads = self.archive.section_bytes(TAG_PARSE_PAYLOADS)?;
        let key = (*blake3, path_hash, lang_flags);
        let idx = index
            .binary_search_by(|row| entry_sort_key(row).cmp(&key))
            .ok()?;
        let row = index.get(idx)?;
        let start = usize::try_from(row.payload_offset).ok()?;
        let len = usize::try_from(row.payload_len).ok()?;
        let end = start.checked_add(len)?;
        let slice = payloads.get(start..end)?;
        Some((row.payload_offset, row.payload_len, slice))
    }

    /// Borrows a previously-located payload slice directly from the `mmap` buffer (used during
    /// compaction without re-decoding or re-encoding).
    #[inline]
    fn payload_slice(&self, offset: u64, len: u32) -> Option<&[u8]> {
        let payloads = self.archive.section_bytes(TAG_PARSE_PAYLOADS)?;
        let start = usize::try_from(offset).ok()?;
        let byte_len = usize::try_from(len).ok()?;
        let end = start.checked_add(byte_len)?;
        payloads.get(start..end)
    }
}

/// Memory-mapped base packfile plus zero or more delta overlay packfiles (newest first).
#[derive(Debug, Default)]
struct LoadedPackStack {
    /// Base packfile (`parse_base.uhdm`), if present and valid.
    base: Option<LoadedPackLayer>,
    /// Validated delta packfiles sorted by `seq` descending (newest checked first).
    deltas: Vec<LoadedPackLayer>,
    /// Highest delta sequence number observed on disk (including corrupt files).
    max_delta_seq: u32,
    /// All `parse_delta_*.uhdm` paths observed on disk (including corrupt files, for cleanup).
    all_delta_paths: Vec<PathBuf>,
}

impl LoadedPackStack {
    /// Looks up `(blake3, path_hash, lang_flags)` across deltas (newest first), then base.
    #[inline]
    fn lookup(
        &self,
        blake3: &[u8; 32],
        path_hash: u64,
        lang_flags: u32,
    ) -> Option<(PackLayerRef, u64, u32, &[u8])> {
        for (idx, delta) in self.deltas.iter().enumerate() {
            if let Some((offset, len, bytes)) = delta.lookup(blake3, path_hash, lang_flags) {
                return Some((PackLayerRef::Delta(idx), offset, len, bytes));
            }
        }
        if let Some(base) = &self.base
            && let Some((offset, len, bytes)) = base.lookup(blake3, path_hash, lang_flags)
        {
            return Some((PackLayerRef::Base, offset, len, bytes));
        }
        None
    }

    /// Borrows a payload slice from the referenced packfile layer.
    #[inline]
    fn payload_slice(&self, layer: PackLayerRef, offset: u64, len: u32) -> Option<&[u8]> {
        match layer {
            PackLayerRef::Base => self.base.as_ref()?.payload_slice(offset, len),
            PackLayerRef::Delta(idx) => self.deltas.get(idx)?.payload_slice(offset, len),
        }
    }
}

/// Per-file outcome produced by a parallel extraction worker.
struct WorkerOutcome {
    /// Index into the discovered file slice (for deterministic output ordering).
    discovery_idx: usize,
    /// Extracted HIR bundle ready for workspace indexing.
    extracted: ExtractedFile,
    /// File stat + BLAKE3 stamp collected during the single source read.
    stamp: ExtractedFileStamp,
    /// Whether this file was satisfied from cache (`true`) or freshly parsed (`false`).
    hit: bool,
    /// Metadata and payload reference retained for packfile persistence.
    persist: PersistRecord,
}

/// Metadata and payload reference retained for packfile persistence.
struct PersistRecord {
    /// 256-bit BLAKE3 content hash of the source file bytes.
    blake3: [u8; 32],
    /// 64-bit FNV-1a hash of `rel_path`.
    path_hash: u64,
    /// Packed `(language_id_hash << 1) | is_test`.
    lang_flags: u32,
    /// Either a slice reference into an `mmap`'d packfile layer (hit) or freshly encoded bytes (miss).
    payload: PersistPayload,
}

/// Storage for a [`PersistRecord`]'s serialized [`ExtractedFile`] payload.
enum PersistPayload {
    /// Existing payload slice inside a memory-mapped packfile layer.
    Existing {
        /// Owning memory-mapped packfile layer (base or delta).
        layer: PackLayerRef,
        /// Byte offset inside the layer's payload section.
        offset: u64,
        /// Byte length of the serialized payload.
        len: u32,
    },
    /// Newly encoded payload bytes produced on a cache miss.
    Fresh(Vec<u8>),
}

/// Deferred packfile persistence handle allowing callers (such as `pipeline.rs`) to overlap
/// packfile disk I/O with workspace construction and call resolution.
pub(crate) struct PendingPackPersist {
    /// Per-repository cache directory.
    repo_dir: PathBuf,
    /// 64-bit hash of workspace manifest metadata.
    meta_hash: u64,
    /// Loaded `mmap` packfile stack (kept alive so compaction can copy unmodified payloads).
    stack: LoadedPackStack,
    /// All live extracted file records in deterministic discovery order.
    records: Vec<PersistRecord>,
    /// Number of cache misses in this extraction run.
    misses: usize,
}

impl PendingPackPersist {
    /// Persists the parse-cache base packfile, tiny delta overlay, or compacted base packfile
    /// atomically to disk. I/O errors are ignored gracefully so cache failures never fail builds.
    pub(crate) fn commit(self) {
        if self.records.is_empty() {
            return;
        }
        if self.stack.base.is_none() {
            let base_path = parse_base_path(&self.repo_dir);
            if write_full_packfile(&base_path, self.meta_hash, &self.stack, &self.records).is_ok() {
                cleanup_delta_files(&self.stack.all_delta_paths);
            }
            return;
        }
        if self.misses == 0_usize {
            return;
        }

        let base_bytes = self
            .stack
            .base
            .as_ref()
            .map_or(0_usize, |layer| layer.archive.byte_len());
        let existing_delta_bytes: usize = self
            .stack
            .deltas
            .iter()
            .map(|layer| layer.archive.byte_len())
            .sum();
        let fresh_payload_bytes: usize = self
            .records
            .iter()
            .filter_map(|rec| match &rec.payload {
                PersistPayload::Fresh(buf) => Some(buf.len()),
                PersistPayload::Existing {
                    layer: _,
                    offset: _,
                    len: _,
                } => None,
            })
            .sum();
        let next_delta_count = self.stack.deltas.len().saturating_add(1_usize);
        let projected_delta_bytes = existing_delta_bytes.saturating_add(fresh_payload_bytes);

        let should_compact = next_delta_count > MAX_DELTA_FILES
            || (projected_delta_bytes >= MIN_COMPACT_DELTA_BYTES
                && projected_delta_bytes.saturating_mul(COMPACTION_RATIO_DENOM) > base_bytes);

        if should_compact {
            let base_path = parse_base_path(&self.repo_dir);
            if write_full_packfile(&base_path, self.meta_hash, &self.stack, &self.records).is_ok() {
                cleanup_delta_files(&self.stack.all_delta_paths);
            }
        } else {
            let next_seq = self.stack.max_delta_seq.saturating_add(1_u32);
            let delta_path = parse_delta_path(&self.repo_dir, next_seq);
            drop(write_delta_packfile(
                &delta_path,
                self.meta_hash,
                &self.records,
            ));
        }
    }
}

/// Extracts discovered files using the single-packfile `.uhdm` parse cache configured by `config`,
/// returning extracted files, precomputed file stamps (for zero-reread manifest building), cache
/// statistics, and a [`PendingPackPersist`] handle to commit packfile updates concurrently.
pub(crate) fn extract_discovered_with_cache_deferred(
    root: &Path,
    files: &[DiscoveredFile],
    registry: &Registry,
    meta: &WorkspaceMeta,
    max_code_file_bytes: u64,
    is_binary_or_ansi: fn(&str) -> bool,
    config: &ParseCacheConfig,
) -> (
    Vec<ExtractedFile>,
    Vec<ExtractedFileStamp>,
    CacheStats,
    PendingPackPersist,
) {
    let repo_dir = repo_cache_dir(&config.dir, root);
    let meta_hash = hash_workspace_meta(meta);

    // Phase 1: O(1) mmap of `parse_base.uhdm` + any tiny `parse_delta_*.uhdm` overlays.
    let stack = load_parse_pack_stack(&repo_dir, meta_hash);

    // Build LPT (largest-file-first) work order so large cache misses start immediately.
    let mut order: Vec<(usize, u64)> = files
        .iter()
        .enumerate()
        .filter_map(|(at, file)| (file.size <= max_code_file_bytes).then_some((at, file.size)))
        .collect();
    order.sort_unstable_by(|left, right| right.1.cmp(&left.1).then_with(|| left.0.cmp(&right.0)));

    let next = AtomicUsize::new(0_usize);
    let workers = thread::available_parallelism()
        .map_or(1_usize, NonZeroUsize::get)
        .min(order.len().max(1_usize));

    // Phase 2: validate via BLAKE3, zero-copy lookup in mmap'd packfiles, decode hits, and
    // parse+encode misses in parallel.
    let process_ctx = ProcessContext {
        stack: &stack,
        registry,
        meta,
        max_code_file_bytes,
        is_binary_or_ansi,
    };
    let mut outcomes: Vec<WorkerOutcome> = thread::scope(|scope| {
        let handles: Vec<_> = iter::repeat_with(|| {
            scope.spawn(|| {
                let mut done = Vec::new();
                let mut read_buf = vec![0_u8; READ_BUF_INITIAL_BYTES];
                loop {
                    let pos = next.fetch_add(1_usize, Ordering::Relaxed);
                    let Some(&(at, _size)) = order.get(pos) else {
                        break;
                    };
                    let Some(file) = files.get(at) else {
                        continue;
                    };
                    if let Some(outcome) = process_one_file(at, file, process_ctx, &mut read_buf) {
                        done.push(outcome);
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

    outcomes.sort_unstable_by_key(|outcome| outcome.discovery_idx);

    let mut hits = 0_usize;
    let mut misses = 0_usize;
    let mut extracted = Vec::with_capacity(outcomes.len());
    let mut stamps = Vec::with_capacity(outcomes.len());
    let mut records = Vec::with_capacity(outcomes.len());

    for outcome in outcomes {
        if outcome.hit {
            hits = hits.saturating_add(1_usize);
        } else {
            misses = misses.saturating_add(1_usize);
        }
        extracted.push(outcome.extracted);
        stamps.push(outcome.stamp);
        records.push(outcome.persist);
    }

    let pending = PendingPackPersist {
        repo_dir,
        meta_hash,
        stack,
        records,
        misses,
    };
    (extracted, stamps, CacheStats::new(hits, misses), pending)
}

/// Extracts discovered files using the single-packfile `.uhdm` parse cache configured by `config`
/// and commits any base/delta packfile updates before returning.
pub(crate) fn extract_discovered_with_cache(
    root: &Path,
    files: &[DiscoveredFile],
    registry: &Registry,
    meta: &WorkspaceMeta,
    max_code_file_bytes: u64,
    is_binary_or_ansi: fn(&str) -> bool,
    config: &ParseCacheConfig,
) -> (Vec<ExtractedFile>, CacheStats) {
    let (extracted, _stamps, stats, pending) = extract_discovered_with_cache_deferred(
        root,
        files,
        registry,
        meta,
        max_code_file_bytes,
        is_binary_or_ansi,
        config,
    );
    pending.commit();
    (extracted, stats)
}

/// Immutable shared context for parallel cache validation and extraction workers.
#[derive(Clone, Copy)]
struct ProcessContext<'ctx> {
    /// Memory-mapped base + delta overlay packfile stack.
    stack: &'ctx LoadedPackStack,
    /// Language adapter registry.
    registry: &'ctx Registry,
    /// Workspace manifest metadata.
    meta: &'ctx WorkspaceMeta,
    /// Maximum source file size in bytes.
    max_code_file_bytes: u64,
    /// Binary/ANSI content filter.
    is_binary_or_ansi: fn(&str) -> bool,
}

/// Processes one discovered file against the memory-mapped packfile stack, returning a
/// [`WorkerOutcome`] on success or `None` if the file is unreadable, binary/ANSI, or fails to parse.
fn process_one_file(
    discovery_idx: usize,
    file: &DiscoveredFile,
    ctx: ProcessContext<'_>,
    read_buf: &mut Vec<u8>,
) -> Option<WorkerOutcome> {
    // Always read source bytes once into the worker's reusable buffer and capture (size, mtime)
    // via fstat on the already-open descriptor.
    let (raw_bytes, size, mtime_secs, mtime_nanos) =
        read_file_with_stamp_into(&file.abs_path, ctx.max_code_file_bytes, read_buf)?;
    let blake3 = blake3_hash(raw_bytes);
    let stamp = ExtractedFileStamp {
        size,
        mtime_secs,
        mtime_nanos,
        blake3,
    };
    let path_hash = fnv1a_64(file.rel_path.as_bytes());
    let lang_flags = pack_lang_flags(file.language_id, file.is_test);

    if let Some((layer, offset, len, payload_bytes)) =
        ctx.stack.lookup(&blake3, path_hash, lang_flags)
        && let Some(decoded) = decode_extracted_file(payload_bytes, file.language_id)
        && decoded.rel_path == file.rel_path
        && decoded.is_test == file.is_test
    {
        return Some(WorkerOutcome {
            discovery_idx,
            extracted: decoded,
            stamp,
            hit: true,
            persist: PersistRecord {
                blake3,
                path_hash,
                lang_flags,
                payload: PersistPayload::Existing { layer, offset, len },
            },
        });
    }

    let source = str::from_utf8(raw_bytes).ok()?;
    if (ctx.is_binary_or_ansi)(source) {
        return None;
    }
    parse_and_encode_miss(
        discovery_idx,
        file,
        source,
        stamp,
        path_hash,
        lang_flags,
        ctx.registry,
        ctx.meta,
    )
}

/// Parses a cache-missed file with its language adapter and encodes its binary payload.
#[expect(
    clippy::too_many_arguments,
    reason = "internal worker helper carrying precomputed hashes and file stamp"
)]
fn parse_and_encode_miss(
    discovery_idx: usize,
    file: &DiscoveredFile,
    source: &str,
    stamp: ExtractedFileStamp,
    path_hash: u64,
    lang_flags: u32,
    registry: &Registry,
    meta: &WorkspaceMeta,
) -> Option<WorkerOutcome> {
    let adapter = registry.by_id(file.language_id)?;
    let extracted =
        ExtractedFile::extract(adapter, file.rel_path.clone(), file.is_test, source, meta).ok()?;
    let encoded = encode_extracted_file(&extracted);
    Some(WorkerOutcome {
        discovery_idx,
        extracted,
        stamp,
        hit: false,
        persist: PersistRecord {
            blake3: stamp.blake3,
            path_hash,
            lang_flags,
            payload: PersistPayload::Fresh(encoded),
        },
    })
}

/// Computes the per-repository cache directory `<cache_dir>/<repo_hash_hex>`.
pub(crate) fn repo_cache_dir(cache_root: &Path, repo_root: &Path) -> PathBuf {
    let canonical = fs::canonicalize(repo_root).unwrap_or_else(|_err| repo_root.to_path_buf());
    let key_str = canonical.to_string_lossy();
    let repo_hash = fnv1a_64(key_str.as_bytes());
    cache_root.join(format!("{repo_hash:016x}"))
}

/// Computes an O(1) generation fingerprint for `manifest` so zero-copy `.uhdm` archives are
/// invalidated automatically whenever any file or manifest revision changes.
#[must_use]
#[expect(
    clippy::little_endian_bytes,
    reason = "deterministic little-endian fingerprint across hosts"
)]
pub(crate) fn manifest_generation(manifest: &CacheManifest) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325_u64;
    let mix = |acc: &mut u64, bytes: &[u8]| {
        for &byte in bytes {
            *acc ^= u64::from(byte);
            *acc = acc.wrapping_mul(0x0100_0000_01b3_u64);
        }
    };
    mix(&mut hash, &manifest.written_unix_secs.to_le_bytes());
    mix(
        &mut hash,
        &(u64::try_from(manifest.files.len()).unwrap_or(u64::MAX)).to_le_bytes(),
    );
    mix(&mut hash, &[u8::from(manifest.include_tests)]);
    for entry in &manifest.files {
        mix(&mut hash, &entry.blake3);
    }
    hash
}

/// Returns the base parse-cache packfile path `<repo_dir>/parse_base.uhdm`.
#[must_use]
fn parse_base_path(repo_dir: &Path) -> PathBuf {
    repo_dir.join(PARSE_BASE_FILENAME)
}

/// Returns the delta overlay packfile path `<repo_dir>/parse_delta_<seq:04>.uhdm`.
#[must_use]
fn parse_delta_path(repo_dir: &Path, seq: u32) -> PathBuf {
    repo_dir.join(format!("{PARSE_DELTA_PREFIX}{seq:04}{PARSE_DELTA_SUFFIX}"))
}

/// Parses a delta overlay filename (`parse_delta_<seq>.uhdm`) into its sequence number.
#[must_use]
fn parse_delta_seq(file_name: &str) -> Option<u32> {
    let rest = file_name.strip_prefix(PARSE_DELTA_PREFIX)?;
    let num_str = rest.strip_suffix(PARSE_DELTA_SUFFIX)?;
    if num_str.is_empty() {
        return None;
    }
    num_str.parse::<u32>().ok()
}

/// Packs a 31-bit language ID hash and the `is_test` flag into one `u32`.
#[must_use]
fn pack_lang_flags(language_id: &str, is_test: bool) -> u32 {
    let lang_hash =
        u32::try_from(fnv1a_64(language_id.as_bytes()) & 0x7fff_ffff_u64).unwrap_or(0_u32);
    (lang_hash << 1_u32) | u32::from(is_test)
}

/// Returns the deterministic sort/binary-search key for a [`ParsePackEntryRow`].
#[inline]
#[must_use]
const fn entry_sort_key(row: &ParsePackEntryRow) -> ([u8; 32], u64, u32) {
    (row.blake3, row.path_hash, row.lang_flags)
}

/// Computes a deterministic 64-bit hash of the [`WorkspaceMeta`] fields that affect
/// [`ExtractedFile::extract`] (`bazel_module_name`).
fn hash_workspace_meta(meta: &WorkspaceMeta) -> u64 {
    meta.bazel_module_name
        .as_ref()
        .map_or(0_u64, |name| fnv1a_64(name.as_bytes()))
}

/// Opens and validates `parse_base.uhdm` and all `parse_delta_*.uhdm` overlay files in `repo_dir`.
fn load_parse_pack_stack(repo_dir: &Path, expected_meta_hash: u64) -> LoadedPackStack {
    let base_path = parse_base_path(repo_dir);
    let base = LoadedPackLayer::open_validated(&base_path, expected_meta_hash, false);

    let mut delta_candidates: Vec<(u32, PathBuf)> = Vec::new();
    let mut max_delta_seq = 0_u32;
    let mut all_delta_paths = Vec::new();

    if let Ok(entries) = fs::read_dir(repo_dir) {
        for entry in entries.flatten() {
            let name = entry.file_name();
            let Some(name_str) = name.to_str() else {
                continue;
            };
            if let Some(seq) = parse_delta_seq(name_str) {
                let path = entry.path();
                if seq > max_delta_seq {
                    max_delta_seq = seq;
                }
                all_delta_paths.push(path.clone());
                delta_candidates.push((seq, path));
            }
        }
    }

    // Sort deltas descending by sequence number so newest edits win on lookup.
    delta_candidates.sort_unstable_by_key(|entry| Reverse(entry.0));

    let mut deltas = Vec::with_capacity(delta_candidates.len());
    for (_seq, path) in delta_candidates {
        if let Some(layer) = LoadedPackLayer::open_validated(&path, expected_meta_hash, true) {
            deltas.push(layer);
        }
    }

    LoadedPackStack {
        base,
        deltas,
        max_delta_seq,
        all_delta_paths,
    }
}

/// Writes a complete base packfile containing all live `records` (borrowing unmodified payloads
/// directly from `stack`'s `mmap` buffers) atomically in 1 `.uhdm` file.
fn write_full_packfile(
    target_path: &Path,
    meta_hash: u64,
    stack: &LoadedPackStack,
    records: &[PersistRecord],
) -> io::Result<()> {
    let mut total_payload_bytes = 0_usize;
    for rec in records {
        let len = match &rec.payload {
            PersistPayload::Existing {
                layer: _,
                offset: _,
                len,
            } => usize::try_from(*len).unwrap_or(0_usize),
            PersistPayload::Fresh(buf) => buf.len(),
        };
        total_payload_bytes = total_payload_bytes.saturating_add(len);
    }

    let mut payloads = Vec::with_capacity(total_payload_bytes);
    let mut index_rows = Vec::with_capacity(records.len());

    for rec in records {
        let slice = match &rec.payload {
            PersistPayload::Existing { layer, offset, len } => {
                let Some(bytes) = stack.payload_slice(*layer, *offset, *len) else {
                    continue;
                };
                bytes
            }
            PersistPayload::Fresh(buf) => buf.as_slice(),
        };
        let Ok(payload_len) = u32::try_from(slice.len()) else {
            continue;
        };
        let payload_offset = u64::try_from(payloads.len()).unwrap_or(u64::MAX);
        payloads.extend_from_slice(slice);
        index_rows.push(ParsePackEntryRow {
            blake3: rec.blake3,
            path_hash: rec.path_hash,
            payload_offset,
            payload_len,
            lang_flags: rec.lang_flags,
        });
    }

    write_packfile_sections(target_path, meta_hash, false, index_rows, payloads)
}

/// Writes a tiny delta overlay packfile containing ONLY freshly parsed (`PersistPayload::Fresh`)
/// records atomically in 1 `.uhdm` file.
fn write_delta_packfile(
    target_path: &Path,
    meta_hash: u64,
    records: &[PersistRecord],
) -> io::Result<()> {
    let mut total_payload_bytes = 0_usize;
    let mut fresh_count = 0_usize;
    for rec in records {
        if let PersistPayload::Fresh(buf) = &rec.payload {
            total_payload_bytes = total_payload_bytes.saturating_add(buf.len());
            fresh_count = fresh_count.saturating_add(1_usize);
        }
    }
    if fresh_count == 0_usize {
        return Ok(());
    }

    let mut payloads = Vec::with_capacity(total_payload_bytes);
    let mut index_rows = Vec::with_capacity(fresh_count);

    for rec in records {
        let PersistPayload::Fresh(buf) = &rec.payload else {
            continue;
        };
        let Ok(payload_len) = u32::try_from(buf.len()) else {
            continue;
        };
        let payload_offset = u64::try_from(payloads.len()).unwrap_or(u64::MAX);
        payloads.extend_from_slice(buf);
        index_rows.push(ParsePackEntryRow {
            blake3: rec.blake3,
            path_hash: rec.path_hash,
            payload_offset,
            payload_len,
            lang_flags: rec.lang_flags,
        });
    }

    write_packfile_sections(target_path, meta_hash, true, index_rows, payloads)
}

/// Sorts `index_rows`, builds a [`FlatArchiveWriter`], and writes the `.uhdm` packfile atomically.
fn write_packfile_sections(
    target_path: &Path,
    meta_hash: u64,
    is_delta: bool,
    mut index_rows: Vec<ParsePackEntryRow>,
    payloads: Vec<u8>,
) -> io::Result<()> {
    index_rows.sort_unstable_by_key(entry_sort_key);
    index_rows.dedup_by(|left, right| entry_sort_key(left) == entry_sort_key(right));

    let meta_row = ParsePackMetaRow {
        schema_version: PARSE_PACK_SCHEMA_VERSION,
        flags: if is_delta {
            PARSE_PACK_FLAG_DELTA
        } else {
            0_u32
        },
        meta_hash,
        entry_count: u64::try_from(index_rows.len()).unwrap_or(u64::MAX),
    };

    let mut writer = FlatArchiveWriter::new();
    writer.push_slice(TAG_PARSE_META, &[meta_row]);
    writer.push_slice(TAG_PARSE_INDEX, &index_rows);
    writer.push_owned_bytes(TAG_PARSE_PAYLOADS, payloads);
    writer.write_atomic(target_path)
}

/// Best-effort removal of superseded delta overlay packfiles after compaction into `parse_base.uhdm`.
fn cleanup_delta_files(paths: &[PathBuf]) {
    for path in paths {
        drop(fs::remove_file(path));
    }
}

/// Writes `bytes` to `tmp_path` and atomically renames it over `target_path`.
fn write_atomic(tmp_path: &Path, target_path: &Path, bytes: &[u8]) -> io::Result<()> {
    fs::write(tmp_path, bytes)?;
    fs::rename(tmp_path, target_path)
}

// ---------------------------------------------------------------------------
// Pure-Rust spec-exact BLAKE3-256 and deterministic shard hashing
// ---------------------------------------------------------------------------

/// FNV-1a 64-bit offset basis.
const FNV_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325_u64;

/// FNV-1a 64-bit prime.
const FNV_PRIME: u64 = 0x0100_0000_01b3_u64;

/// BLAKE3 initialization vector (standard SHA-256 initial state words).
const BLAKE3_IV: [u32; 8] = [
    0x6a09_e667_u32,
    0xbb67_ae85_u32,
    0x3c6e_f372_u32,
    0xa54f_f53a_u32,
    0x510e_527f_u32,
    0x9b05_688c_u32,
    0x1f83_d9ab_u32,
    0x5be0_cd19_u32,
];

/// BLAKE3 block length in bytes.
const BLAKE3_BLOCK_LEN: usize = 64_usize;

/// BLAKE3 chunk length in bytes (16 blocks).
const BLAKE3_CHUNK_LEN: usize = 1024_usize;

/// BLAKE3 domain flag: first block of a chunk.
const BLAKE3_CHUNK_START: u32 = 1_u32;

/// BLAKE3 domain flag: final block of a chunk.
const BLAKE3_CHUNK_END: u32 = 2_u32;

/// BLAKE3 domain flag: internal parent node.
const BLAKE3_PARENT: u32 = 4_u32;

/// BLAKE3 domain flag: root node output.
const BLAKE3_ROOT: u32 = 8_u32;

/// Maximum Merkle tree chaining-value stack depth (supports inputs up to 2^64 bytes).
const BLAKE3_MAX_STACK_DEPTH: usize = 54_usize;

/// Intermediate BLAKE3 compression node that can yield either a chaining value or root digest.
struct Blake3Output {
    /// Input chaining value words.
    input_cv: [u32; 8],
    /// Message block words.
    block_words: [u32; 16],
    /// Chunk counter (`0` for parent nodes).
    counter: u64,
    /// Number of valid bytes in the block.
    block_len: u32,
    /// Domain separation flags.
    flags: u32,
}

impl Blake3Output {
    /// Compresses this node into its 8-word chaining value.
    #[must_use]
    fn chaining_value(&self) -> [u32; 8] {
        blake3_first_8_words(blake3_compress(
            &self.input_cv,
            &self.block_words,
            self.counter,
            self.block_len,
            self.flags,
        ))
    }

    /// Compresses this node with the `ROOT` flag to produce the final 32-byte BLAKE3-256 digest.
    #[must_use]
    fn root_hash_bytes(&self) -> [u8; 32] {
        let state = blake3_compress(
            &self.input_cv,
            &self.block_words,
            0_u64,
            self.block_len,
            self.flags | BLAKE3_ROOT,
        );
        blake3_words_to_le_bytes(blake3_first_8_words(state))
    }
}

/// Computes the spec-exact 256-bit BLAKE3 digest of `input`.
#[must_use]
pub fn blake3_hash(input: &[u8]) -> [u8; 32] {
    if input.len() <= BLAKE3_CHUNK_LEN {
        return blake3_chunk_output(input, 0_u64).root_hash_bytes();
    }

    let mut cv_stack = [[0_u32; 8]; BLAKE3_MAX_STACK_DEPTH];
    let mut stack_len = 0_usize;
    let mut chunk_counter = 0_u64;
    let mut remaining = input;

    while remaining.len() > BLAKE3_CHUNK_LEN {
        let Some((chunk, tail)) = remaining.split_at_checked(BLAKE3_CHUNK_LEN) else {
            break;
        };
        let mut new_cv = blake3_chunk_output(chunk, chunk_counter).chaining_value();
        chunk_counter = chunk_counter.saturating_add(1_u64);
        let mut total_chunks = chunk_counter;

        while (total_chunks & 1_u64) == 0_u64 {
            let Some(next_len) = stack_len.checked_sub(1_usize) else {
                break;
            };
            stack_len = next_len;
            if let Some(&left_cv) = cv_stack.get(stack_len) {
                new_cv = blake3_parent_output(left_cv, new_cv).chaining_value();
            }
            total_chunks >>= 1_u32;
        }

        if let Some(slot) = cv_stack.get_mut(stack_len) {
            *slot = new_cv;
            stack_len = stack_len.saturating_add(1_usize);
        }
        remaining = tail;
    }

    let mut output = blake3_chunk_output(remaining, chunk_counter);
    while let Some(next_len) = stack_len.checked_sub(1_usize) {
        stack_len = next_len;
        if let Some(&left_cv) = cv_stack.get(stack_len) {
            output = blake3_parent_output(left_cv, output.chaining_value());
        }
    }
    output.root_hash_bytes()
}

/// Processes one BLAKE3 chunk (`0..=1024` bytes) into its final [`Blake3Output`].
#[must_use]
fn blake3_chunk_output(chunk: &[u8], chunk_counter: u64) -> Blake3Output {
    let mut cv = BLAKE3_IV;
    let mut rest = chunk;
    let mut blocks_compressed = 0_usize;

    while rest.len() > BLAKE3_BLOCK_LEN {
        let Some((block, tail)) = rest.split_first_chunk::<BLAKE3_BLOCK_LEN>() else {
            break;
        };
        let block_words = blake3_words_from_le_bytes(block);
        let start_flag = if blocks_compressed == 0_usize {
            BLAKE3_CHUNK_START
        } else {
            0_u32
        };
        let state = blake3_compress(
            &cv,
            &block_words,
            chunk_counter,
            u32::try_from(BLAKE3_BLOCK_LEN).unwrap_or(64_u32),
            start_flag,
        );
        cv = blake3_first_8_words(state);
        blocks_compressed = blocks_compressed.saturating_add(1_usize);
        rest = tail;
    }

    let mut last_block = [0_u8; BLAKE3_BLOCK_LEN];
    if let Some(dst) = last_block.get_mut(..rest.len()) {
        dst.copy_from_slice(rest);
    }
    let start_flag = if blocks_compressed == 0_usize {
        BLAKE3_CHUNK_START
    } else {
        0_u32
    };
    Blake3Output {
        input_cv: cv,
        block_words: blake3_words_from_le_bytes(&last_block),
        counter: chunk_counter,
        block_len: u32::try_from(rest.len()).unwrap_or(0_u32),
        flags: start_flag | BLAKE3_CHUNK_END,
    }
}

/// Builds a BLAKE3 internal parent node combining two child chaining values.
#[must_use]
const fn blake3_parent_output(left_cv: [u32; 8], right_cv: [u32; 8]) -> Blake3Output {
    let block_words = [
        left_cv[0],
        left_cv[1],
        left_cv[2],
        left_cv[3],
        left_cv[4],
        left_cv[5],
        left_cv[6],
        left_cv[7],
        right_cv[0],
        right_cv[1],
        right_cv[2],
        right_cv[3],
        right_cv[4],
        right_cv[5],
        right_cv[6],
        right_cv[7],
    ];
    Blake3Output {
        input_cv: BLAKE3_IV,
        block_words,
        counter: 0_u64,
        block_len: 64_u32,
        flags: BLAKE3_PARENT,
    }
}

/// Executes the 7-round BLAKE3 compression function.
#[must_use]
fn blake3_compress(
    chaining_value: &[u32; 8],
    block_words: &[u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u32; 16] {
    let counter_lo = u32::try_from(counter & 0xffff_ffff_u64).unwrap_or(0_u32);
    let counter_hi = u32::try_from(counter >> 32_u32).unwrap_or(0_u32);

    let mut state = [
        chaining_value[0],
        chaining_value[1],
        chaining_value[2],
        chaining_value[3],
        chaining_value[4],
        chaining_value[5],
        chaining_value[6],
        chaining_value[7],
        BLAKE3_IV[0],
        BLAKE3_IV[1],
        BLAKE3_IV[2],
        BLAKE3_IV[3],
        counter_lo,
        counter_hi,
        block_len,
        flags,
    ];

    let mut msg = *block_words;
    state = blake3_round(state, &msg);
    msg = blake3_permute(msg);
    state = blake3_round(state, &msg);
    msg = blake3_permute(msg);
    state = blake3_round(state, &msg);
    msg = blake3_permute(msg);
    state = blake3_round(state, &msg);
    msg = blake3_permute(msg);
    state = blake3_round(state, &msg);
    msg = blake3_permute(msg);
    state = blake3_round(state, &msg);
    msg = blake3_permute(msg);
    state = blake3_round(state, &msg);

    [
        state[0] ^ state[8],
        state[1] ^ state[9],
        state[2] ^ state[10],
        state[3] ^ state[11],
        state[4] ^ state[12],
        state[5] ^ state[13],
        state[6] ^ state[14],
        state[7] ^ state[15],
        state[8] ^ chaining_value[0],
        state[9] ^ chaining_value[1],
        state[10] ^ chaining_value[2],
        state[11] ^ chaining_value[3],
        state[12] ^ chaining_value[4],
        state[13] ^ chaining_value[5],
        state[14] ^ chaining_value[6],
        state[15] ^ chaining_value[7],
    ]
}

/// Executes one BLAKE3 round (4 column quarter-rounds followed by 4 diagonal quarter-rounds).
#[must_use]
const fn blake3_round(state: [u32; 16], msg: &[u32; 16]) -> [u32; 16] {
    let [
        mut s0,
        mut s1,
        mut s2,
        mut s3,
        mut s4,
        mut s5,
        mut s6,
        mut s7,
        mut s8,
        mut s9,
        mut s10,
        mut s11,
        mut s12,
        mut s13,
        mut s14,
        mut s15,
    ] = state;

    // Column step.
    blake3_g(&mut s0, &mut s4, &mut s8, &mut s12, msg[0], msg[1]);
    blake3_g(&mut s1, &mut s5, &mut s9, &mut s13, msg[2], msg[3]);
    blake3_g(&mut s2, &mut s6, &mut s10, &mut s14, msg[4], msg[5]);
    blake3_g(&mut s3, &mut s7, &mut s11, &mut s15, msg[6], msg[7]);

    // Diagonal step.
    blake3_g(&mut s0, &mut s5, &mut s10, &mut s15, msg[8], msg[9]);
    blake3_g(&mut s1, &mut s6, &mut s11, &mut s12, msg[10], msg[11]);
    blake3_g(&mut s2, &mut s7, &mut s8, &mut s13, msg[12], msg[13]);
    blake3_g(&mut s3, &mut s4, &mut s9, &mut s14, msg[14], msg[15]);

    [
        s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15,
    ]
}

/// BLAKE3 quarter-round mixing function `G`.
const fn blake3_g(va: &mut u32, vb: &mut u32, vc: &mut u32, vd: &mut u32, mx: u32, my: u32) {
    *va = va.wrapping_add(*vb).wrapping_add(mx);
    *vd = (*vd ^ *va).rotate_right(16_u32);
    *vc = vc.wrapping_add(*vd);
    *vb = (*vb ^ *vc).rotate_right(12_u32);
    *va = va.wrapping_add(*vb).wrapping_add(my);
    *vd = (*vd ^ *va).rotate_right(8_u32);
    *vc = vc.wrapping_add(*vd);
    *vb = (*vb ^ *vc).rotate_right(7_u32);
}

/// Applies the fixed BLAKE3 message-word permutation between rounds.
#[must_use]
const fn blake3_permute(msg: [u32; 16]) -> [u32; 16] {
    [
        msg[2], msg[6], msg[3], msg[10], msg[7], msg[0], msg[4], msg[13], msg[1], msg[11], msg[12],
        msg[5], msg[9], msg[14], msg[15], msg[8],
    ]
}

/// Extracts the first 8 words from a 16-word BLAKE3 compression output.
#[must_use]
const fn blake3_first_8_words(state: [u32; 16]) -> [u32; 8] {
    [
        state[0], state[1], state[2], state[3], state[4], state[5], state[6], state[7],
    ]
}

/// Decodes a 64-byte BLAKE3 message block into 16 little-endian `u32` words.
#[must_use]
#[expect(
    clippy::little_endian_bytes,
    reason = "BLAKE3 specification defines little-endian 32-bit message words"
)]
fn blake3_words_from_le_bytes(block: &[u8; BLAKE3_BLOCK_LEN]) -> [u32; 16] {
    let mut words = [0_u32; 16];
    let mut rest = block.as_slice();
    for slot in &mut words {
        if let Some((chunk, tail)) = rest.split_first_chunk::<4>() {
            *slot = u32::from_le_bytes(*chunk);
            rest = tail;
        }
    }
    words
}

/// Encodes 8 `u32` words into a 32-byte little-endian BLAKE3 digest.
#[must_use]
#[expect(
    clippy::little_endian_bytes,
    reason = "BLAKE3 specification defines little-endian digest output bytes"
)]
fn blake3_words_to_le_bytes(words: [u32; 8]) -> [u8; 32] {
    let mut out = [0_u8; 32];
    for (dst_chunk, word) in out.as_chunks_mut::<4_usize>().0.iter_mut().zip(words) {
        *dst_chunk = word.to_le_bytes();
    }
    out
}

/// Computes a deterministic 64-bit FNV-1a hash over `bytes` (for repo key and shard routing).
#[must_use]
fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut hash = FNV_OFFSET_BASIS;
    for &byte in bytes {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(FNV_PRIME);
    }
    hash
}

/// Computes a 64-bit shard integrity checksum derived from the leading 8 bytes of BLAKE3.
#[must_use]
#[expect(
    clippy::little_endian_bytes,
    reason = "binary cache shard checksum is explicitly little-endian"
)]
fn shard_checksum(bytes: &[u8]) -> u64 {
    let digest = blake3_hash(bytes);
    let prefix = [
        digest[0], digest[1], digest[2], digest[3], digest[4], digest[5], digest[6], digest[7],
    ];
    u64::from_le_bytes(prefix)
}

// ---------------------------------------------------------------------------
// Custom compact binary encoder / decoder for ExtractedFile
// ---------------------------------------------------------------------------

/// Serializes an [`ExtractedFile`] into a compact binary payload with 100% field-for-field
/// fidelity.
#[must_use]
pub fn encode_extracted_file(file: &ExtractedFile) -> Vec<u8> {
    let mut buf = Vec::with_capacity(2048_usize);
    let ExtractedFile {
        rel_path,
        language_id: _language_id,
        is_test,
        hir,
        os_tags,
        import_resolutions,
        import_candidates,
        member_candidates,
        mod_candidates,
        module,
        subtyping,
        flags,
    } = file;

    write_str(&mut buf, rel_path);
    write_bool(&mut buf, *is_test);
    encode_hir_file(&mut buf, hir);
    write_vec_string(&mut buf, os_tags);
    write_vec_opt_string(&mut buf, import_resolutions);
    write_vec_vec_string(&mut buf, import_candidates);
    write_vec_vec_string(&mut buf, member_candidates);
    write_vec_vec_string(&mut buf, mod_candidates);
    write_opt_string(&mut buf, module.as_deref());
    write_subtyping(&mut buf, *subtyping);
    write_file_flags(&mut buf, *flags);
    buf
}

/// Deserializes an [`ExtractedFile`] from a binary payload produced by
/// [`encode_extracted_file`], attaching the static `language_id` resolved from the registry.
///
/// Returns `None` if `bytes` is truncated, malformed, or has trailing garbage.
#[must_use]
pub fn decode_extracted_file(bytes: &[u8], language_id: &'static str) -> Option<ExtractedFile> {
    let mut reader = Reader::new(bytes);
    let rel_path = reader.read_string()?;
    let is_test = reader.read_bool()?;
    let hir = decode_hir_file(&mut reader)?;
    let os_tags = read_vec_string(&mut reader)?;
    let import_resolutions = read_vec_opt_string(&mut reader)?;
    let import_candidates = read_vec_vec_string(&mut reader)?;
    let member_candidates = read_vec_vec_string(&mut reader)?;
    let mod_candidates = read_vec_vec_string(&mut reader)?;
    let module = read_opt_string(&mut reader)?;
    let subtyping = read_subtyping(&mut reader)?;
    let flags = read_file_flags(&mut reader)?;
    if reader.remaining() != 0_usize {
        return None;
    }
    Some(ExtractedFile {
        rel_path,
        language_id,
        is_test,
        hir,
        os_tags,
        import_resolutions,
        import_candidates,
        member_candidates,
        mod_candidates,
        module,
        subtyping,
        flags,
    })
}

/// Encodes a [`HirFile`] into `buf`.
fn encode_hir_file(buf: &mut Vec<u8>, hir: &HirFile) {
    let HirFile {
        package,
        imports,
        types,
        callables,
        bindings,
        calls,
        generated,
        implementations,
        trait_impls,
        unconstrained_blanket_traits,
        stdlib_blanket_traits,
        is_module,
        mod_decls,
        default_export_members,
    } = hir;

    write_opt_string(buf, package.as_deref());
    write_vec(buf, imports, encode_import);
    write_vec(buf, types, encode_type_decl);
    write_vec(buf, callables, encode_callable);
    write_vec(buf, bindings, encode_binding);
    write_vec(buf, calls, encode_call_site);
    write_vec(buf, generated, encode_generated_name);
    write_vec(buf, implementations, encode_implements_evidence);
    write_vec(buf, trait_impls, encode_trait_impl);
    write_vec_string(buf, unconstrained_blanket_traits);
    write_vec(buf, stdlib_blanket_traits, |out, pair| {
        write_str(out, &pair.0);
        write_str(out, &pair.1);
    });
    write_bool(buf, *is_module);
    write_vec(buf, mod_decls, encode_mod_decl);
    write_vec(buf, default_export_members, encode_export_member);
}

/// Decodes a [`HirFile`] from `reader`.
fn decode_hir_file(reader: &mut Reader<'_>) -> Option<HirFile> {
    let package = read_opt_string(reader)?;
    let imports = read_vec(reader, decode_import)?;
    let types = read_vec(reader, decode_type_decl)?;
    let callables = read_vec(reader, decode_callable)?;
    let bindings = read_vec(reader, decode_binding)?;
    let calls = read_vec(reader, decode_call_site)?;
    let generated = read_vec(reader, decode_generated_name)?;
    let implementations = read_vec(reader, decode_implements_evidence)?;
    let trait_impls = read_vec(reader, decode_trait_impl)?;
    let unconstrained_blanket_traits = read_vec_string(reader)?;
    let stdlib_blanket_traits = read_vec(reader, |inp| {
        let bound = inp.read_string()?;
        let trait_name = inp.read_string()?;
        Some((bound, trait_name))
    })?;
    let is_module = reader.read_bool()?;
    let mod_decls = read_vec(reader, decode_mod_decl)?;
    let default_export_members = read_vec(reader, decode_export_member)?;

    Some(HirFile {
        package,
        imports,
        types,
        callables,
        bindings,
        calls,
        generated,
        implementations,
        trait_impls,
        unconstrained_blanket_traits,
        stdlib_blanket_traits,
        is_module,
        mod_decls,
        default_export_members,
    })
}

/// Encodes an [`Import`].
fn encode_import(buf: &mut Vec<u8>, import: &Import) {
    let Import {
        path,
        symbol,
        alias,
        is_glob,
        is_private,
        span,
    } = import;
    write_str(buf, path);
    write_opt_string(buf, symbol.as_deref());
    write_opt_string(buf, alias.as_deref());
    let flags = u8::from(*is_glob) | (u8::from(*is_private) << 1_u32);
    buf.push(flags);
    encode_span(buf, *span);
}

/// Decodes an [`Import`].
fn decode_import(reader: &mut Reader<'_>) -> Option<Import> {
    let path = reader.read_string()?;
    let symbol = read_opt_string(reader)?;
    let alias = read_opt_string(reader)?;
    let flags = reader.read_u8()?;
    if (flags & !0x03_u8) != 0_u8 {
        return None;
    }
    let is_glob = (flags & 0x01_u8) != 0_u8;
    let is_private = (flags & 0x02_u8) != 0_u8;
    let span = decode_span(reader)?;
    Some(Import {
        path,
        symbol,
        alias,
        is_glob,
        is_private,
        span,
    })
}

/// Encodes a [`TypeDecl`].
fn encode_type_decl(buf: &mut Vec<u8>, decl: &TypeDecl) {
    let TypeDecl {
        name,
        kind,
        type_params,
        fields,
        methods,
        method_sigs,
        alias_target,
        span,
        display_name,
        namespace,
    } = decl;
    write_str(buf, name);
    let kind_tag = match kind {
        TypeKind::Struct => 0_u8,
        TypeKind::Class => 1_u8,
        TypeKind::Interface => 2_u8,
        TypeKind::Enum => 3_u8,
        TypeKind::Alias => 4_u8,
    };
    buf.push(kind_tag);
    write_vec_string(buf, type_params);
    write_vec(buf, fields, encode_field);
    write_vec_string(buf, methods);
    write_vec(buf, method_sigs, encode_method_sig);
    write_opt_string(buf, alias_target.as_deref());
    encode_span(buf, *span);
    write_opt_string(buf, display_name.as_deref());
    write_opt_string(buf, namespace.as_deref());
}

/// Decodes a [`TypeDecl`].
fn decode_type_decl(reader: &mut Reader<'_>) -> Option<TypeDecl> {
    let name = reader.read_string()?;
    let kind = match reader.read_u8()? {
        0_u8 => TypeKind::Struct,
        1_u8 => TypeKind::Class,
        2_u8 => TypeKind::Interface,
        3_u8 => TypeKind::Enum,
        4_u8 => TypeKind::Alias,
        _other => return None,
    };
    let type_params = read_vec_string(reader)?;
    let fields = read_vec(reader, decode_field)?;
    let methods = read_vec_string(reader)?;
    let method_sigs = read_vec(reader, decode_method_sig)?;
    let alias_target = read_opt_string(reader)?;
    let span = decode_span(reader)?;
    let display_name = read_opt_string(reader)?;
    let namespace = read_opt_string(reader)?;
    Some(TypeDecl {
        name,
        kind,
        type_params,
        fields,
        methods,
        method_sigs,
        alias_target,
        span,
        display_name,
        namespace,
    })
}

/// Encodes a [`Field`].
fn encode_field(buf: &mut Vec<u8>, field: &Field) {
    let Field {
        name,
        type_name,
        span,
        value,
    } = field;
    write_opt_string(buf, name.as_deref());
    write_str(buf, type_name);
    encode_span(buf, *span);
    match value {
        None => buf.push(0_u8),
        Some(source) => {
            buf.push(1_u8);
            encode_binding_source(buf, source);
        }
    }
}

/// Decodes a [`Field`].
fn decode_field(reader: &mut Reader<'_>) -> Option<Field> {
    let name = read_opt_string(reader)?;
    let type_name = reader.read_string()?;
    let span = decode_span(reader)?;
    let value = match reader.read_u8()? {
        0_u8 => None,
        1_u8 => Some(decode_binding_source(reader, 0_usize)?),
        _other => return None,
    };
    Some(Field {
        name,
        type_name,
        span,
        value,
    })
}

/// Encodes a [`MethodSig`].
fn encode_method_sig(buf: &mut Vec<u8>, sig: &MethodSig) {
    let MethodSig {
        name,
        param_types,
        return_types,
    } = sig;
    write_str(buf, name);
    write_vec_string(buf, param_types);
    write_vec_string(buf, return_types);
}

/// Decodes a [`MethodSig`].
fn decode_method_sig(reader: &mut Reader<'_>) -> Option<MethodSig> {
    let name = reader.read_string()?;
    let param_types = read_vec_string(reader)?;
    let return_types = read_vec_string(reader)?;
    Some(MethodSig {
        name,
        param_types,
        return_types,
    })
}

/// Encodes a [`Param`].
fn encode_param(buf: &mut Vec<u8>, param: &Param) {
    let Param {
        name,
        type_name,
        bounds,
    } = param;
    write_opt_string(buf, name.as_deref());
    write_str(buf, type_name);
    write_vec_string(buf, bounds);
}

/// Decodes a [`Param`].
fn decode_param(reader: &mut Reader<'_>) -> Option<Param> {
    let name = read_opt_string(reader)?;
    let type_name = reader.read_string()?;
    let bounds = read_vec_string(reader)?;
    Some(Param {
        name,
        type_name,
        bounds,
    })
}

/// Encodes a [`ReturnedValue`].
fn encode_returned_value(buf: &mut Vec<u8>, ret: &ReturnedValue) {
    let ReturnedValue {
        qualifier,
        name,
        return_index,
        span,
    } = ret;
    write_opt_string(buf, qualifier.as_deref());
    write_opt_string(buf, name.as_deref());
    write_opt_u32(buf, *return_index);
    encode_span(buf, *span);
}

/// Decodes a [`ReturnedValue`].
fn decode_returned_value(reader: &mut Reader<'_>) -> Option<ReturnedValue> {
    let qualifier = read_opt_string(reader)?;
    let name = read_opt_string(reader)?;
    let return_index = read_opt_u32(reader)?;
    let span = decode_span(reader)?;
    Some(ReturnedValue {
        qualifier,
        name,
        return_index,
        span,
    })
}

/// Encodes a [`Callable`].
fn encode_callable(buf: &mut Vec<u8>, callable: &Callable) {
    let Callable {
        name,
        kind,
        owner_type,
        type_params,
        params,
        return_types,
        is_test,
        is_property,
        is_static,
        consumes_self,
        visibility,
        is_variadic,
        optional_params,
        param_labels,
        is_final,
        is_virtual,
        has_body,
        is_overload_signature,
        implements,
        returned_values,
        span,
    } = callable;

    write_str(buf, name);
    let kind_bits = match kind {
        CallableKind::Function => 0_u8,
        CallableKind::Method => 1_u8,
        CallableKind::Constructor => 2_u8,
        CallableKind::Macro => 3_u8,
    };
    let vis_bits = match visibility {
        Visibility::Unknown => 0_u8,
        Visibility::File => 1_u8,
        Visibility::Module => 2_u8,
        Visibility::Public => 3_u8,
    };
    let virtual_bits = match is_virtual {
        None => 0_u8,
        Some(false) => 1_u8,
        Some(true) => 2_u8,
    };
    buf.push(kind_bits | (vis_bits << 2_u32) | (virtual_bits << 4_u32));

    let bool_flags = u8::from(*is_test)
        | (u8::from(*is_property) << 1_u32)
        | (u8::from(*is_static) << 2_u32)
        | (u8::from(*consumes_self) << 3_u32)
        | (u8::from(*is_variadic) << 4_u32)
        | (u8::from(*is_final) << 5_u32)
        | (u8::from(*has_body) << 6_u32)
        | (u8::from(*is_overload_signature) << 7_u32);
    buf.push(bool_flags);

    write_opt_string(buf, owner_type.as_deref());
    write_vec_string(buf, type_params);
    write_vec(buf, params, encode_param);
    write_vec_string(buf, return_types);
    write_var_u32(buf, *optional_params);
    match param_labels {
        None => buf.push(0_u8),
        Some(labels) => {
            buf.push(1_u8);
            write_vec_opt_string(buf, labels);
        }
    }
    write_opt_string(buf, implements.as_deref());
    write_vec(buf, returned_values, encode_returned_value);
    encode_span(buf, *span);
}

/// Decodes a [`Callable`].
fn decode_callable(reader: &mut Reader<'_>) -> Option<Callable> {
    let name = reader.read_string()?;
    let meta_byte = reader.read_u8()?;
    if (meta_byte & 0xc0_u8) != 0_u8 {
        return None;
    }
    let kind = match meta_byte & 0x03_u8 {
        0_u8 => CallableKind::Function,
        1_u8 => CallableKind::Method,
        2_u8 => CallableKind::Constructor,
        3_u8 => CallableKind::Macro,
        _other => return None,
    };
    let visibility = match (meta_byte >> 2_u32) & 0x03_u8 {
        0_u8 => Visibility::Unknown,
        1_u8 => Visibility::File,
        2_u8 => Visibility::Module,
        3_u8 => Visibility::Public,
        _other => return None,
    };
    let is_virtual = match (meta_byte >> 4_u32) & 0x03_u8 {
        0_u8 => None,
        1_u8 => Some(false),
        2_u8 => Some(true),
        _other => return None,
    };

    let bool_flags = reader.read_u8()?;
    let is_test = (bool_flags & 0x01_u8) != 0_u8;
    let is_property = (bool_flags & 0x02_u8) != 0_u8;
    let is_static = (bool_flags & 0x04_u8) != 0_u8;
    let consumes_self = (bool_flags & 0x08_u8) != 0_u8;
    let is_variadic = (bool_flags & 0x10_u8) != 0_u8;
    let is_final = (bool_flags & 0x20_u8) != 0_u8;
    let has_body = (bool_flags & 0x40_u8) != 0_u8;
    let is_overload_signature = (bool_flags & 0x80_u8) != 0_u8;

    let owner_type = read_opt_string(reader)?;
    let type_params = read_vec_string(reader)?;
    let params = read_vec(reader, decode_param)?;
    let return_types = read_vec_string(reader)?;
    let optional_params = reader.read_var_u32()?;
    let param_labels = match reader.read_u8()? {
        0_u8 => None,
        1_u8 => Some(read_vec_opt_string(reader)?),
        _other => return None,
    };
    let implements = read_opt_string(reader)?;
    let returned_values = read_vec(reader, decode_returned_value)?;
    let span = decode_span(reader)?;

    Some(Callable {
        name,
        kind,
        owner_type,
        type_params,
        params,
        return_types,
        is_test,
        is_property,
        is_static,
        consumes_self,
        visibility,
        is_variadic,
        optional_params,
        param_labels,
        is_final,
        is_virtual,
        has_body,
        is_overload_signature,
        implements,
        returned_values,
        span,
    })
}

/// Encodes a [`BindingSource`].
fn encode_binding_source(buf: &mut Vec<u8>, source: &BindingSource) {
    match source {
        BindingSource::ExplicitType { type_name } => {
            buf.push(0_u8);
            write_str(buf, type_name);
        }
        BindingSource::CallReturn { expr, return_index } => {
            buf.push(1_u8);
            write_str(buf, expr);
            write_var_u32(buf, *return_index);
        }
        BindingSource::FieldAccess { expr } => {
            buf.push(2_u8);
            write_str(buf, expr);
        }
        BindingSource::CollectionElem { collection } => {
            buf.push(3_u8);
            write_str(buf, collection);
        }
        BindingSource::CollectionKey { collection } => {
            buf.push(4_u8);
            write_str(buf, collection);
        }
        BindingSource::Alias { target } => {
            buf.push(5_u8);
            write_str(buf, target);
        }
        BindingSource::Merged { targets } => {
            buf.push(6_u8);
            write_vec_string(buf, targets);
        }
        BindingSource::FunctionValue { target } => {
            buf.push(7_u8);
            write_str(buf, target);
        }
        BindingSource::OrFallback { declared, fallback } => {
            buf.push(8_u8);
            write_opt_string(buf, declared.as_deref());
            encode_binding_source(buf, fallback);
        }
        BindingSource::LambdaParam {
            call,
            arg_index,
            param_index,
            declared,
        } => {
            buf.push(9_u8);
            encode_opt_span(buf, *call);
            write_var_u32(buf, *arg_index);
            write_var_u32(buf, *param_index);
            write_opt_string(buf, declared.as_deref());
        }
    }
}

/// Decodes a [`BindingSource`] with bounded recursion depth.
fn decode_binding_source(reader: &mut Reader<'_>, depth: usize) -> Option<BindingSource> {
    if depth >= MAX_BINDING_DEPTH {
        return None;
    }
    match reader.read_u8()? {
        0_u8 => Some(BindingSource::ExplicitType {
            type_name: reader.read_string()?,
        }),
        1_u8 => Some(BindingSource::CallReturn {
            expr: reader.read_string()?,
            return_index: reader.read_var_u32()?,
        }),
        2_u8 => Some(BindingSource::FieldAccess {
            expr: reader.read_string()?,
        }),
        3_u8 => Some(BindingSource::CollectionElem {
            collection: reader.read_string()?,
        }),
        4_u8 => Some(BindingSource::CollectionKey {
            collection: reader.read_string()?,
        }),
        5_u8 => Some(BindingSource::Alias {
            target: reader.read_string()?,
        }),
        6_u8 => Some(BindingSource::Merged {
            targets: read_vec_string(reader)?,
        }),
        7_u8 => Some(BindingSource::FunctionValue {
            target: reader.read_string()?,
        }),
        8_u8 => {
            let declared = read_opt_string(reader)?;
            let next_depth = depth.checked_add(1_usize)?;
            let fallback = Box::new(decode_binding_source(reader, next_depth)?);
            Some(BindingSource::OrFallback { declared, fallback })
        }
        9_u8 => Some(BindingSource::LambdaParam {
            call: decode_opt_span(reader)?,
            arg_index: reader.read_var_u32()?,
            param_index: reader.read_var_u32()?,
            declared: read_opt_string(reader)?,
        }),
        _other => None,
    }
}

/// Encodes a [`Binding`].
fn encode_binding(buf: &mut Vec<u8>, binding: &Binding) {
    let Binding {
        name,
        source,
        enclosing_callable,
        scope_span,
        span,
        possible,
        exclusive_with,
        bounds,
    } = binding;
    write_str(buf, name);
    encode_binding_source(buf, source);
    write_opt_usize(buf, *enclosing_callable);
    encode_span(buf, *scope_span);
    encode_span(buf, *span);
    encode_opt_possible_reason(buf, *possible);
    write_vec(buf, exclusive_with, |out, item| encode_span(out, *item));
    write_vec_string(buf, bounds);
}

/// Decodes a [`Binding`].
fn decode_binding(reader: &mut Reader<'_>) -> Option<Binding> {
    let name = reader.read_string()?;
    let source = decode_binding_source(reader, 0_usize)?;
    let enclosing_callable = read_opt_usize(reader)?;
    let scope_span = decode_span(reader)?;
    let span = decode_span(reader)?;
    let possible = decode_opt_possible_reason(reader)?;
    let exclusive_with = read_vec(reader, decode_span)?;
    let bounds = read_vec_string(reader)?;
    Some(Binding {
        name,
        source,
        enclosing_callable,
        scope_span,
        span,
        possible,
        exclusive_with,
        bounds,
    })
}

/// Encodes a [`CallSite`].
fn encode_call_site(buf: &mut Vec<u8>, call: &CallSite) {
    let CallSite {
        qualifier,
        callee,
        type_args,
        callback_args,
        enclosing_callable,
        is_property_access,
        arg_count,
        qualifier_is_path,
        arg_labels,
        arg_types,
        non_virtual,
        outer_receivers,
        macro_invocation,
        constructs_this_class,
        function_reference,
        contextual_arg,
        span,
    } = call;

    write_opt_string(buf, qualifier.as_deref());
    write_str(buf, callee);
    write_vec_string(buf, type_args);
    write_vec_string(buf, callback_args);
    write_opt_usize(buf, *enclosing_callable);

    let bool_flags = u8::from(*is_property_access)
        | (u8::from(*qualifier_is_path) << 1_u32)
        | (u8::from(*non_virtual) << 2_u32)
        | (u8::from(*macro_invocation) << 3_u32)
        | (u8::from(*constructs_this_class) << 4_u32)
        | (u8::from(*function_reference) << 5_u32);
    buf.push(bool_flags);

    write_opt_u32(buf, *arg_count);
    match arg_labels {
        None => buf.push(0_u8),
        Some(labels) => {
            buf.push(1_u8);
            write_vec_opt_string(buf, labels);
        }
    }
    write_vec_opt_string(buf, arg_types);
    write_vec_string(buf, outer_receivers);
    match contextual_arg {
        None => buf.push(0_u8),
        Some(ctx) => {
            let ContextualArg {
                call_span,
                arg_index,
                unwrap_element,
            } = ctx;
            buf.push(1_u8);
            encode_span(buf, *call_span);
            write_var_u32(buf, *arg_index);
            write_bool(buf, *unwrap_element);
        }
    }
    encode_span(buf, *span);
}

/// Decodes a [`CallSite`].
fn decode_call_site(reader: &mut Reader<'_>) -> Option<CallSite> {
    let qualifier = read_opt_string(reader)?;
    let callee = reader.read_string()?;
    let type_args = read_vec_string(reader)?;
    let callback_args = read_vec_string(reader)?;
    let enclosing_callable = read_opt_usize(reader)?;

    let bool_flags = reader.read_u8()?;
    if (bool_flags & !0x3f_u8) != 0_u8 {
        return None;
    }
    let is_property_access = (bool_flags & 0x01_u8) != 0_u8;
    let qualifier_is_path = (bool_flags & 0x02_u8) != 0_u8;
    let non_virtual = (bool_flags & 0x04_u8) != 0_u8;
    let macro_invocation = (bool_flags & 0x08_u8) != 0_u8;
    let constructs_this_class = (bool_flags & 0x10_u8) != 0_u8;
    let function_reference = (bool_flags & 0x20_u8) != 0_u8;

    let arg_count = read_opt_u32(reader)?;
    let arg_labels = match reader.read_u8()? {
        0_u8 => None,
        1_u8 => Some(read_vec_opt_string(reader)?),
        _other => return None,
    };
    let arg_types = read_vec_opt_string(reader)?;
    let outer_receivers = read_vec_string(reader)?;
    let contextual_arg = match reader.read_u8()? {
        0_u8 => None,
        1_u8 => {
            let call_span = decode_span(reader)?;
            let arg_index = reader.read_var_u32()?;
            let unwrap_element = reader.read_bool()?;
            Some(ContextualArg {
                call_span,
                arg_index,
                unwrap_element,
            })
        }
        _other => return None,
    };
    let span = decode_span(reader)?;

    Some(CallSite {
        qualifier,
        callee,
        type_args,
        callback_args,
        enclosing_callable,
        is_property_access,
        arg_count,
        qualifier_is_path,
        arg_labels,
        arg_types,
        non_virtual,
        outer_receivers,
        macro_invocation,
        constructs_this_class,
        function_reference,
        contextual_arg,
        span,
    })
}

/// Encodes a [`GeneratedName`].
fn encode_generated_name(buf: &mut Vec<u8>, gen_name: &GeneratedName) {
    let GeneratedName {
        language,
        module,
        name,
        declared,
        rpcs,
    } = gen_name;
    write_str(buf, language);
    write_opt_string(buf, module.as_deref());
    write_str(buf, name);
    write_str(buf, declared);
    write_vec(buf, rpcs, |out, pair| {
        write_str(out, &pair.0);
        write_str(out, &pair.1);
    });
}

/// Decodes a [`GeneratedName`].
fn decode_generated_name(reader: &mut Reader<'_>) -> Option<GeneratedName> {
    let language = reader.read_string()?;
    let module = read_opt_string(reader)?;
    let name = reader.read_string()?;
    let declared = reader.read_string()?;
    let rpcs = read_vec(reader, |inp| {
        let method = inp.read_string()?;
        let rpc = inp.read_string()?;
        Some((method, rpc))
    })?;
    Some(GeneratedName {
        language,
        module,
        name,
        declared,
        rpcs,
    })
}

/// Encodes an [`ImplementsEvidence`].
fn encode_implements_evidence(buf: &mut Vec<u8>, evidence: &ImplementsEvidence) {
    let ImplementsEvidence {
        type_name,
        interface,
    } = evidence;
    write_str(buf, type_name);
    write_str(buf, interface);
}

/// Decodes an [`ImplementsEvidence`].
fn decode_implements_evidence(reader: &mut Reader<'_>) -> Option<ImplementsEvidence> {
    let type_name = reader.read_string()?;
    let interface = reader.read_string()?;
    Some(ImplementsEvidence {
        type_name,
        interface,
    })
}

/// Encodes a [`TraitImpl`].
fn encode_trait_impl(buf: &mut Vec<u8>, trait_impl: &TraitImpl) {
    let TraitImpl {
        owner,
        supertype,
        span,
    } = trait_impl;
    write_str(buf, owner);
    write_str(buf, supertype);
    encode_span(buf, *span);
}

/// Decodes a [`TraitImpl`].
fn decode_trait_impl(reader: &mut Reader<'_>) -> Option<TraitImpl> {
    let owner = reader.read_string()?;
    let supertype = reader.read_string()?;
    let span = decode_span(reader)?;
    Some(TraitImpl {
        owner,
        supertype,
        span,
    })
}

/// Encodes a [`ModDecl`].
fn encode_mod_decl(buf: &mut Vec<u8>, decl: &ModDecl) {
    let ModDecl {
        name,
        inline,
        macro_use,
        span,
    } = decl;
    write_str(buf, name);
    let flags = u8::from(*inline) | (u8::from(*macro_use) << 1_u32);
    buf.push(flags);
    encode_span(buf, *span);
}

/// Decodes a [`ModDecl`].
fn decode_mod_decl(reader: &mut Reader<'_>) -> Option<ModDecl> {
    let name = reader.read_string()?;
    let flags = reader.read_u8()?;
    if (flags & !0x03_u8) != 0_u8 {
        return None;
    }
    let inline = (flags & 0x01_u8) != 0_u8;
    let macro_use = (flags & 0x02_u8) != 0_u8;
    let span = decode_span(reader)?;
    Some(ModDecl {
        name,
        inline,
        macro_use,
        span,
    })
}

/// Encodes an [`ExportMember`].
fn encode_export_member(buf: &mut Vec<u8>, member: &ExportMember) {
    let ExportMember { key, value } = member;
    write_opt_string(buf, key.as_deref());
    write_opt_string(buf, value.as_deref());
}

/// Decodes an [`ExportMember`].
fn decode_export_member(reader: &mut Reader<'_>) -> Option<ExportMember> {
    let key = read_opt_string(reader)?;
    let value = read_opt_string(reader)?;
    Some(ExportMember { key, value })
}

/// Encodes a [`Subtyping`] tag.
fn write_subtyping(buf: &mut Vec<u8>, subtyping: Subtyping) {
    let tag = match subtyping {
        Subtyping::Structural => 0_u8,
        Subtyping::StructuralIdentical => 1_u8,
        Subtyping::Nominal => 2_u8,
    };
    buf.push(tag);
}

/// Decodes a [`Subtyping`] tag.
fn read_subtyping(reader: &mut Reader<'_>) -> Option<Subtyping> {
    match reader.read_u8()? {
        0_u8 => Some(Subtyping::Structural),
        1_u8 => Some(Subtyping::StructuralIdentical),
        2_u8 => Some(Subtyping::Nominal),
        _other => None,
    }
}

/// Encodes [`FileFlags`] as a single packed byte.
fn write_file_flags(buf: &mut Vec<u8>, flags: FileFlags) {
    let FileFlags {
        nested_simple_names,
        dir_visible,
        overloading,
        locals_type_earlier_uses,
    } = flags;
    let byte = u8::from(nested_simple_names)
        | (u8::from(dir_visible) << 1_u32)
        | (u8::from(overloading) << 2_u32)
        | (u8::from(locals_type_earlier_uses) << 3_u32);
    buf.push(byte);
}

/// Decodes [`FileFlags`] from a packed byte.
fn read_file_flags(reader: &mut Reader<'_>) -> Option<FileFlags> {
    let byte = reader.read_u8()?;
    if (byte & !0x0f_u8) != 0_u8 {
        return None;
    }
    Some(FileFlags {
        nested_simple_names: (byte & 0x01_u8) != 0_u8,
        dir_visible: (byte & 0x02_u8) != 0_u8,
        overloading: (byte & 0x04_u8) != 0_u8,
        locals_type_earlier_uses: (byte & 0x08_u8) != 0_u8,
    })
}

/// Encodes an optional [`PossibleReason`] as a single tag byte.
fn encode_opt_possible_reason(buf: &mut Vec<u8>, reason: Option<PossibleReason>) {
    let tag = match reason {
        None => 0_u8,
        Some(PossibleReason::AmbiguousOverload) => 1_u8,
        Some(PossibleReason::DispatchNoEvidence) => 2_u8,
        Some(PossibleReason::FallbackNameMatch) => 3_u8,
        Some(PossibleReason::UnresolvedInclude) => 4_u8,
        Some(PossibleReason::AlternativeDefinition) => 5_u8,
        Some(PossibleReason::ReassignableBinding) => 6_u8,
        Some(PossibleReason::DecoratorWrapped) => 7_u8,
        Some(PossibleReason::ExternalShadowing) => 8_u8,
        Some(PossibleReason::UnionMember) => 9_u8,
    };
    buf.push(tag);
}

/// Decodes an optional [`PossibleReason`] from a tag byte.
#[expect(
    clippy::option_option,
    reason = "outer Option signals decode failure, inner Option is decoded optional field"
)]
fn decode_opt_possible_reason(reader: &mut Reader<'_>) -> Option<Option<PossibleReason>> {
    match reader.read_u8()? {
        0_u8 => Some(None),
        1_u8 => Some(Some(PossibleReason::AmbiguousOverload)),
        2_u8 => Some(Some(PossibleReason::DispatchNoEvidence)),
        3_u8 => Some(Some(PossibleReason::FallbackNameMatch)),
        4_u8 => Some(Some(PossibleReason::UnresolvedInclude)),
        5_u8 => Some(Some(PossibleReason::AlternativeDefinition)),
        6_u8 => Some(Some(PossibleReason::ReassignableBinding)),
        7_u8 => Some(Some(PossibleReason::DecoratorWrapped)),
        8_u8 => Some(Some(PossibleReason::ExternalShadowing)),
        9_u8 => Some(Some(PossibleReason::UnionMember)),
        _other => None,
    }
}

/// Encodes a [`Span`] as four varint `u32` values.
fn encode_span(buf: &mut Vec<u8>, span: Span) {
    let Span {
        start_line,
        end_line,
        start_byte,
        end_byte,
    } = span;
    write_var_u32(buf, start_line);
    write_var_u32(buf, end_line);
    write_var_u32(buf, start_byte);
    write_var_u32(buf, end_byte);
}

/// Decodes a [`Span`] from four varint `u32` values.
fn decode_span(reader: &mut Reader<'_>) -> Option<Span> {
    let start_line = reader.read_var_u32()?;
    let end_line = reader.read_var_u32()?;
    let start_byte = reader.read_var_u32()?;
    let end_byte = reader.read_var_u32()?;
    Some(Span::new(start_line, end_line, start_byte, end_byte))
}

/// Encodes an optional [`Span`].
fn encode_opt_span(buf: &mut Vec<u8>, span: Option<Span>) {
    match span {
        None => buf.push(0_u8),
        Some(val) => {
            buf.push(1_u8);
            encode_span(buf, val);
        }
    }
}

/// Decodes an optional [`Span`].
#[expect(
    clippy::option_option,
    reason = "outer Option signals decode failure, inner Option is decoded optional field"
)]
fn decode_opt_span(reader: &mut Reader<'_>) -> Option<Option<Span>> {
    match reader.read_u8()? {
        0_u8 => Some(None),
        1_u8 => Some(Some(decode_span(reader)?)),
        _other => None,
    }
}

// ---------------------------------------------------------------------------
// Low-level binary primitives
// ---------------------------------------------------------------------------

/// Zero-copy cursor over a byte slice for bounds-checked decoding.
struct Reader<'buf> {
    /// Underlying byte slice.
    bytes: &'buf [u8],
    /// Current read cursor offset.
    pos: usize,
}

impl<'buf> Reader<'buf> {
    /// Creates a new [`Reader`] positioned at byte 0.
    #[must_use]
    const fn new(bytes: &'buf [u8]) -> Self {
        Self {
            bytes,
            pos: 0_usize,
        }
    }

    /// Returns the number of unread bytes remaining.
    #[must_use]
    const fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.pos)
    }

    /// Advances the cursor by `len` bytes and returns the borrowed slice, or `None` on EOF.
    fn take(&mut self, len: usize) -> Option<&'buf [u8]> {
        let end = self.pos.checked_add(len)?;
        let slice = self.bytes.get(self.pos..end)?;
        self.pos = end;
        Some(slice)
    }

    /// Reads one byte.
    fn read_u8(&mut self) -> Option<u8> {
        let slice = self.take(1_usize)?;
        slice.first().copied()
    }

    /// Reads a boolean (`0` = `false`, `1` = `true`).
    fn read_bool(&mut self) -> Option<bool> {
        match self.read_u8()? {
            0_u8 => Some(false),
            1_u8 => Some(true),
            _other => None,
        }
    }

    /// Reads a fixed little-endian `u64`.
    #[expect(
        clippy::little_endian_bytes,
        reason = "binary cache format is explicitly little-endian"
    )]
    fn read_u64_le(&mut self) -> Option<u64> {
        let slice = self.take(8_usize)?;
        let arr: [u8; 8] = slice.try_into().ok()?;
        Some(u64::from_le_bytes(arr))
    }

    /// Reads an unsigned LEB128-encoded `u32`.
    fn read_var_u32(&mut self) -> Option<u32> {
        let mut result = 0_u32;
        let mut shift = 0_u32;
        for _step in 0_usize..5_usize {
            let byte = self.read_u8()?;
            let low = u32::from(byte & 0x7f_u8);
            if shift == 28_u32 && low > 0x0f_u32 {
                return None;
            }
            result |= low << shift;
            if (byte & 0x80_u8) == 0_u8 {
                return Some(result);
            }
            shift = shift.checked_add(7_u32)?;
        }
        None
    }

    /// Reads an unsigned LEB128-encoded `u64`.
    fn read_var_u64(&mut self) -> Option<u64> {
        let mut result = 0_u64;
        let mut shift = 0_u32;
        for _step in 0_usize..10_usize {
            let byte = self.read_u8()?;
            let low = u64::from(byte & 0x7f_u8);
            if shift == 63_u32 && low > 1_u64 {
                return None;
            }
            result |= low << shift;
            if (byte & 0x80_u8) == 0_u8 {
                return Some(result);
            }
            shift = shift.checked_add(7_u32)?;
        }
        None
    }

    /// Reads an unsigned LEB128-encoded `usize`.
    fn read_var_usize(&mut self) -> Option<usize> {
        usize::try_from(self.read_var_u64()?).ok()
    }

    /// Reads a length-prefixed UTF-8 `String`.
    fn read_string(&mut self) -> Option<String> {
        let len = self.read_var_usize()?;
        let raw = self.take(len)?;
        str::from_utf8(raw).ok().map(str::to_owned)
    }
}

/// Appends a boolean (`0` or `1`).
fn write_bool(buf: &mut Vec<u8>, val: bool) {
    buf.push(u8::from(val));
}

/// Appends a fixed little-endian `u32`.
#[expect(
    clippy::little_endian_bytes,
    reason = "binary cache format is explicitly little-endian"
)]
fn write_u32_le(buf: &mut Vec<u8>, val: u32) {
    buf.extend_from_slice(&val.to_le_bytes());
}

/// Appends a fixed little-endian `u64`.
#[expect(
    clippy::little_endian_bytes,
    reason = "binary cache format is explicitly little-endian"
)]
fn write_u64_le(buf: &mut Vec<u8>, val: u64) {
    buf.extend_from_slice(&val.to_le_bytes());
}

/// Appends an unsigned LEB128-encoded `u32`.
fn write_var_u32(buf: &mut Vec<u8>, mut val: u32) {
    while val >= 0x80_u32 {
        let low = u8::try_from(val & 0x7f_u32).unwrap_or(0_u8);
        buf.push(low | 0x80_u8);
        val >>= 7_u32;
    }
    buf.push(u8::try_from(val).unwrap_or(0_u8));
}

/// Appends an unsigned LEB128-encoded `u64`.
fn write_var_u64(buf: &mut Vec<u8>, mut val: u64) {
    while val >= 0x80_u64 {
        let low = u8::try_from(val & 0x7f_u64).unwrap_or(0_u8);
        buf.push(low | 0x80_u8);
        val >>= 7_u32;
    }
    buf.push(u8::try_from(val).unwrap_or(0_u8));
}

/// Appends an unsigned LEB128-encoded `usize`.
fn write_var_usize(buf: &mut Vec<u8>, val: usize) {
    let wide = u64::try_from(val).unwrap_or(u64::MAX);
    write_var_u64(buf, wide);
}

/// Appends a length-prefixed UTF-8 string.
fn write_str(buf: &mut Vec<u8>, text: &str) {
    write_var_usize(buf, text.len());
    buf.extend_from_slice(text.as_bytes());
}

/// Appends an optional UTF-8 string.
fn write_opt_string(buf: &mut Vec<u8>, text: Option<&str>) {
    match text {
        None => buf.push(0_u8),
        Some(val) => {
            buf.push(1_u8);
            write_str(buf, val);
        }
    }
}

/// Reads an optional UTF-8 string.
#[expect(
    clippy::option_option,
    reason = "outer Option signals decode failure, inner Option is decoded optional field"
)]
fn read_opt_string(reader: &mut Reader<'_>) -> Option<Option<String>> {
    match reader.read_u8()? {
        0_u8 => Some(None),
        1_u8 => Some(Some(reader.read_string()?)),
        _other => None,
    }
}

/// Appends an optional `u32`.
fn write_opt_u32(buf: &mut Vec<u8>, val: Option<u32>) {
    match val {
        None => buf.push(0_u8),
        Some(num) => {
            buf.push(1_u8);
            write_var_u32(buf, num);
        }
    }
}

/// Reads an optional `u32`.
#[expect(
    clippy::option_option,
    reason = "outer Option signals decode failure, inner Option is decoded optional field"
)]
fn read_opt_u32(reader: &mut Reader<'_>) -> Option<Option<u32>> {
    match reader.read_u8()? {
        0_u8 => Some(None),
        1_u8 => Some(Some(reader.read_var_u32()?)),
        _other => None,
    }
}

/// Appends an optional `usize`.
fn write_opt_usize(buf: &mut Vec<u8>, val: Option<usize>) {
    match val {
        None => buf.push(0_u8),
        Some(num) => {
            buf.push(1_u8);
            write_var_usize(buf, num);
        }
    }
}

/// Reads an optional `usize`.
#[expect(
    clippy::option_option,
    reason = "outer Option signals decode failure, inner Option is decoded optional field"
)]
fn read_opt_usize(reader: &mut Reader<'_>) -> Option<Option<usize>> {
    match reader.read_u8()? {
        0_u8 => Some(None),
        1_u8 => Some(Some(reader.read_var_usize()?)),
        _other => None,
    }
}

/// Appends a length-prefixed slice using `encode_item`.
fn write_vec<T, F>(buf: &mut Vec<u8>, items: &[T], mut encode_item: F)
where
    F: FnMut(&mut Vec<u8>, &T),
{
    write_var_usize(buf, items.len());
    for item in items {
        encode_item(buf, item);
    }
}

/// Reads a length-prefixed `Vec<T>` using `decode_item`, bounding preallocation against corruption.
fn read_vec<'buf, T, F>(reader: &mut Reader<'buf>, mut decode_item: F) -> Option<Vec<T>>
where
    F: FnMut(&mut Reader<'buf>) -> Option<T>,
{
    let len = reader.read_var_usize()?;
    let cap = len.min(reader.remaining()).min(MAX_PREALLOC_ITEMS);
    let mut out = Vec::with_capacity(cap);
    for _idx in 0_usize..len {
        out.push(decode_item(reader)?);
    }
    Some(out)
}

/// Appends a `Vec<String>`.
fn write_vec_string(buf: &mut Vec<u8>, items: &[String]) {
    write_vec(buf, items, |out, text| write_str(out, text));
}

/// Reads a `Vec<String>`.
fn read_vec_string(reader: &mut Reader<'_>) -> Option<Vec<String>> {
    read_vec(reader, Reader::read_string)
}

/// Appends a `Vec<Option<String>>`.
fn write_vec_opt_string(buf: &mut Vec<u8>, items: &[Option<String>]) {
    write_vec(buf, items, |out, item| {
        write_opt_string(out, item.as_deref());
    });
}

/// Reads a `Vec<Option<String>>`.
fn read_vec_opt_string(reader: &mut Reader<'_>) -> Option<Vec<Option<String>>> {
    read_vec(reader, read_opt_string)
}

/// Appends a `Vec<Vec<String>>`.
fn write_vec_vec_string(buf: &mut Vec<u8>, items: &[Vec<String>]) {
    write_vec(buf, items, |out, list| write_vec_string(out, list));
}

/// Reads a `Vec<Vec<String>>`.
fn read_vec_vec_string(reader: &mut Reader<'_>) -> Option<Vec<Vec<String>>> {
    read_vec(reader, read_vec_string)
}

// ---------------------------------------------------------------------------
// Fast change detection & sharded resolved-graph / symbol-table cache
// ---------------------------------------------------------------------------

/// Encodes `returned_values` into `buf` for `.uhdm` symtab shard extra-bytes payloads.
pub(crate) fn encode_returned_values_bytes(buf: &mut Vec<u8>, values: &[ReturnedValue]) {
    write_vec(buf, values, encode_returned_value);
}

/// Decodes `returned_values` from an exact `.uhdm` symtab shard extra-bytes slice.
pub(crate) fn decode_returned_values_bytes(bytes: &[u8]) -> Option<Vec<ReturnedValue>> {
    let mut reader = Reader::new(bytes);
    let out = read_vec(&mut reader, decode_returned_value)?;
    (reader.remaining() == 0_usize).then_some(out)
}

/// Encodes one [`BindingSource`] into `buf` for `.uhdm` symtab shard extra-bytes payloads.
pub(crate) fn encode_binding_source_bytes(buf: &mut Vec<u8>, source: &BindingSource) {
    encode_binding_source(buf, source);
}

/// Decodes one [`BindingSource`] from an exact `.uhdm` symtab shard extra-bytes slice.
pub(crate) fn decode_binding_source_bytes(bytes: &[u8]) -> Option<BindingSource> {
    let mut reader = Reader::new(bytes);
    let out = decode_binding_source(&mut reader, 0_usize)?;
    (reader.remaining() == 0_usize).then_some(out)
}

/// Schema version for the manifest, resolved-graph, and symbol-table cache files.
const GRAPH_CACHE_VERSION: u32 = 6_u32;

/// Magic header for `manifest.uhdc`.
const MANIFEST_MAGIC: [u8; 4] = *b"UHDM";

/// Magic header for `scc_core.uhdg`.
const SCC_CORE_MAGIC: [u8; 4] = *b"UHSC";

/// Magic header for `types_dag.uhdg`.
const TYPES_DAG_MAGIC: [u8; 4] = *b"UHTD";

/// Maximum number of changed files eligible for incremental body-only resolution before falling
/// back to a full rebuild from the Phase-2 parse cache.
pub(crate) const MAX_INCREMENTAL_FILES: usize = 256_usize;

/// Safety window (seconds) for coarse filesystem mtimes on non-git change detection.
const RACY_MTIME_WINDOW_SECS: u64 = 2_u64;

/// Directory names skipped during fast change-detection walks (matches `discover::files`).
const CHANGE_IGNORED_DIRS: &[&str] = &[
    ".git",
    ".hg",
    ".svn",
    ".zig-cache",
    "node_modules",
    "target",
    "vendor",
    "zig-out",
    "zig-pkg",
];

/// Cached metadata for a single indexed source file in `manifest.uhdc`.
#[derive(Debug, Clone)]
pub(crate) struct ManifestFile {
    /// Slash-normalized relative path (in sorted `FileId` order).
    pub rel_path: String,
    /// Language adapter identifier.
    pub language_id: String,
    /// Whether the file is classified as a test file.
    pub is_test: bool,
    /// File byte size when cached.
    pub size: u64,
    /// Modification time seconds since Unix epoch (signed for pre-1970 safety).
    pub mtime_secs: i64,
    /// Modification time sub-second nanoseconds.
    pub mtime_nanos: u32,
    /// 256-bit BLAKE3 content digest of the source file.
    pub blake3: [u8; 32],
    /// 64-bit fingerprint of the file's non-body / exported surface.
    pub export_hash: u64,
    /// 64-bit fingerprint of type & field declaration spans (for `companion_types_dag`).
    pub type_span_hash: u64,
}

/// Top-level workspace manifest persisted at `<repo_dir>/manifest.uhdc`.
#[derive(Debug, Clone)]
pub(crate) struct CacheManifest {
    /// Whether tests were included when this cache was built.
    pub include_tests: bool,
    /// Unix timestamp (seconds) when the cache was written (for racy-mtime guard).
    pub written_unix_secs: u64,
    /// `git rev-parse HEAD` commit SHA if the workspace is a git repository.
    pub git_head: Option<String>,
    /// Tracked paths that were dirty relative to `git_head` when this cache was saved.
    /// Always re-checked on the next run so reverting a previously dirty file is never missed.
    pub git_dirty_paths: Vec<String>,
    /// Parsed workspace manifest metadata (`go.mod`, `Cargo.toml`, `MODULE.bazel`).
    pub meta: WorkspaceMeta,
    /// Sorted `(rel_path, blake3)` of every manifest file discovered under the workspace.
    pub manifest_files: Vec<(String, [u8; 32])>,
    /// Sorted relative paths of discovered source files skipped during extraction (oversized,
    /// non-UTF-8, binary/ANSI, or parse failure).
    pub skipped_files: Vec<String>,
    /// Indexed source files in exact sorted `rel_path` (`FileId`) order.
    pub files: Vec<ManifestFile>,
}

/// A single modified source file whose raw bytes were read and verified to differ from cache.
pub(crate) struct ChangedFileInput {
    /// Existing `FileId` index in `CacheManifest::files`.
    pub file_idx: usize,
    /// Raw UTF-8 source bytes.
    pub bytes: Vec<u8>,
    /// Updated file size.
    pub size: u64,
    /// Updated modification time seconds.
    pub mtime_secs: i64,
    /// Updated modification time nanoseconds.
    pub mtime_nanos: u32,
    /// Fresh 256-bit BLAKE3 content digest.
    pub blake3: [u8; 32],
}

/// Result of comparing the working tree against `manifest.uhdc`.
pub(crate) enum ChangeDetection {
    /// Exact same file set and manifests, with `changed` modified source files (may be empty!).
    SameTopology {
        /// Loaded manifest (to be updated and re-saved if `changed` is non-empty).
        manifest: Box<CacheManifest>,
        /// Genuinely modified files whose BLAKE3 content hash changed.
        changed: Vec<ChangedFileInput>,
    },
    /// No valid manifest, `include_tests` mismatch, manifests changed, or files added/deleted.
    FullRebuildNeeded,
}

/// Returns the current Unix timestamp in seconds.
fn now_unix_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0_u64, |dur| dur.as_secs())
}

/// Extracts `(size, mtime_secs, mtime_nanos)` from filesystem metadata.
fn file_stat_stamp(path: &Path) -> Option<(u64, i64, u32)> {
    let meta = fs::metadata(path).ok()?;
    let size = meta.len();
    let (secs, nanos) = meta.modified().map_or((0_i64, 0_u32), |time| {
        match time.duration_since(UNIX_EPOCH) {
            Ok(dur) => (
                i64::try_from(dur.as_secs()).unwrap_or(i64::MAX),
                dur.subsec_nanos(),
            ),
            Err(err) => {
                let dur = err.duration();
                let secs = i64::try_from(dur.as_secs()).unwrap_or(i64::MAX);
                (secs.saturating_neg(), dur.subsec_nanos())
            }
        }
    });
    Some((size, secs, nanos))
}

/// Queries `git -C <root> rev-parse HEAD`, returning `None` if not a git repo or HEAD is unborn.
pub(crate) fn query_git_head(root: &Path) -> Option<String> {
    let out = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["rev-parse", "--verify", "--quiet", "HEAD"])
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let text = str::from_utf8(&out.stdout).ok()?.trim();
    (!text.is_empty()).then(|| text.to_owned())
}

/// Queries `git -C <root> status --porcelain=v1 -uno -z --no-renames` and returns all modified,
/// staged, or deleted tracked paths (slash-normalized relative to `root`).
///
/// Returns `None` if `git` fails or `root` is not the git top-level directory (so paths match
/// repo-relative paths directly).
fn query_git_dirty_tracked(root: &Path) -> Option<FxHashSet<String>> {
    // Verify `root` is the git worktree top-level so porcelain paths match `rel_path` directly.
    let prefix_out = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["rev-parse", "--show-prefix"])
        .output()
        .ok()?;
    if !prefix_out.status.success() {
        return None;
    }
    let prefix = str::from_utf8(&prefix_out.stdout).ok()?.trim();
    if !prefix.is_empty() {
        return None;
    }

    let out = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["status", "--porcelain=v1", "-uno", "-z", "--no-renames"])
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let mut dirty = FxHashSet::default();
    for entry in out.stdout.split(|&byte| byte == 0_u8) {
        if entry.len() <= 3_usize {
            continue;
        }
        // Porcelain v1 `-z` format: `XY <path>`.
        let Some(path_bytes) = entry.get(3_usize..) else {
            continue;
        };
        if let Ok(path_str) = str::from_utf8(path_bytes) {
            let _: bool = dirty.insert(path_str.to_owned());
        }
    }
    Some(dirty)
}

/// Returns `true` if `name` is an ignored directory during workspace traversal.
///
/// A `"target"` directory nested under a `src/` source tree (e.g. Rust `src/target/` for
/// `mod target;`) is a source module rather than a Cargo/Maven build output directory.
fn is_change_ignored_dir(name: &str, parent_rel_dir: &str) -> bool {
    if name == "target" && parent_rel_dir.split('/').any(|seg| seg == "src") {
        return false;
    }
    CHANGE_IGNORED_DIRS.contains(&name) || name.starts_with("bazel-")
}

/// Shared state for parallel directory walk during fast change detection.
struct FastWalkQueue {
    /// Directories `(abs_path, rel_dir_prefix)` waiting to be scanned.
    dirs: Vec<(PathBuf, String)>,
    /// Active worker count.
    active: usize,
}

/// Per-worker results from the fast zero-stat directory walk (used with git fast path).
#[derive(Default)]
struct FastWalkBatch {
    /// Whether any added/untracked supported source file was seen.
    has_added: bool,
    /// Discovered manifest file relative paths (`MODULE.bazel` at root, `Cargo.toml`, `go.mod`).
    manifests: Vec<String>,
}

/// Runs a parallel zero-stat directory walk over `root` to verify that every supported source file
/// matches `manifest_index` (or `skipped_set`), marking seen entries in `seen_manifest` and
/// collecting manifest paths.
#[expect(
    clippy::too_many_lines,
    reason = "parallel work-stealing directory walk with zero per-file allocations"
)]
fn walk_check_topology_no_stat(
    root: &Path,
    registry: &Registry,
    include_tests: bool,
    manifest: &CacheManifest,
    manifest_index: &FxHashMap<&str, usize>,
    skipped_set: &FxHashSet<&str>,
) -> io::Result<(bool, Vec<String>)> {
    let seen: Vec<AtomicBool> = iter::repeat_with(|| AtomicBool::new(false))
        .take(manifest.files.len())
        .collect();
    let mut initial_dirs: Vec<(PathBuf, String)> = Vec::new();
    let mut root_batch = FastWalkBatch::default();
    let mut rel_buf = String::with_capacity(256_usize);

    scan_dir_no_stat(
        root,
        "",
        true,
        registry,
        include_tests,
        manifest,
        manifest_index,
        skipped_set,
        &seen,
        &mut rel_buf,
        &mut root_batch,
        &mut initial_dirs,
    )?;

    let workers = thread::available_parallelism().map_or(1_usize, NonZeroUsize::get);
    if workers > 1_usize
        && initial_dirs.len() == 1_usize
        && let Some((only_path, only_rel)) = initial_dirs.pop()
    {
        drop(scan_dir_no_stat(
            &only_path,
            &only_rel,
            false,
            registry,
            include_tests,
            manifest,
            manifest_index,
            skipped_set,
            &seen,
            &mut rel_buf,
            &mut root_batch,
            &mut initial_dirs,
        ));
    }

    let mut has_added = root_batch.has_added;
    let mut manifests = root_batch.manifests;

    if !initial_dirs.is_empty() {
        let queue = Mutex::new(FastWalkQueue {
            dirs: initial_dirs,
            active: 0_usize,
        });
        let condvar = Condvar::new();
        let seen_ref = &seen;
        let batches: Vec<FastWalkBatch> = thread::scope(|scope| {
            let handles: Vec<_> = iter::repeat_with(|| {
                scope.spawn(|| {
                    let mut local = FastWalkBatch::default();
                    let mut local_dirs: Vec<(PathBuf, String)> = Vec::new();
                    let mut local_rel_buf = String::with_capacity(256_usize);
                    let mut current: Option<(PathBuf, String)> = None;
                    let mut is_active = false;
                    loop {
                        if let Some((dir_path, rel_prefix)) = current.take() {
                            drop(scan_dir_no_stat(
                                &dir_path,
                                &rel_prefix,
                                false,
                                registry,
                                include_tests,
                                manifest,
                                manifest_index,
                                skipped_set,
                                seen_ref,
                                &mut local_rel_buf,
                                &mut local,
                                &mut local_dirs,
                            ));
                            if local_dirs.len() == 1_usize {
                                current = local_dirs.pop();
                                continue;
                            }
                            if let Some(next_dir) = local_dirs.pop() {
                                current = Some(next_dir);
                                let mut state =
                                    queue.lock().unwrap_or_else(PoisonError::into_inner);
                                state.dirs.append(&mut local_dirs);
                                drop(state);
                                condvar.notify_all();
                                continue;
                            }
                        }
                        let mut state = queue.lock().unwrap_or_else(PoisonError::into_inner);
                        if is_active {
                            state.active = state.active.saturating_sub(1_usize);
                        }
                        loop {
                            if let Some(next_dir) = state.dirs.pop() {
                                state.active = state.active.saturating_add(1_usize);
                                is_active = true;
                                drop(state);
                                current = Some(next_dir);
                                break;
                            }
                            if state.active == 0_usize {
                                drop(state);
                                condvar.notify_all();
                                return local;
                            }
                            state = condvar.wait(state).unwrap_or_else(PoisonError::into_inner);
                        }
                    }
                })
            })
            .take(workers)
            .collect();
            handles
                .into_iter()
                .map(|handle| {
                    handle
                        .join()
                        .unwrap_or_else(|payload| panic::resume_unwind(payload))
                })
                .collect()
        });
        for batch in batches {
            has_added |= batch.has_added;
            manifests.extend(batch.manifests);
        }
    }

    let all_seen = seen.iter().all(|flag| flag.load(Ordering::Relaxed));
    let topology_same = !has_added && all_seen;
    manifests.sort_unstable();
    Ok((topology_same, manifests))
}

/// Scans one directory without `stat(2)` on regular files and with zero per-file `String`
/// allocations, checking discovered paths against `manifest_index`.
#[expect(
    clippy::too_many_arguments,
    reason = "internal directory-scan helper avoiding per-directory wrapper allocation"
)]
fn scan_dir_no_stat(
    dir: &Path,
    rel_prefix: &str,
    is_root: bool,
    registry: &Registry,
    include_tests: bool,
    manifest: &CacheManifest,
    manifest_index: &FxHashMap<&str, usize>,
    skipped_set: &FxHashSet<&str>,
    seen: &[AtomicBool],
    rel_buf: &mut String,
    out: &mut FastWalkBatch,
    subdirs: &mut Vec<(PathBuf, String)>,
) -> io::Result<()> {
    rel_buf.clear();
    rel_buf.push_str(rel_prefix);
    let base_len = rel_buf.len();

    for entry_res in fs::read_dir(dir)? {
        let Ok(entry) = entry_res else {
            continue;
        };
        let Ok(file_type) = entry.file_type() else {
            continue;
        };
        let name = entry.file_name();
        let name_str = name.to_string_lossy();

        if file_type.is_symlink() {
            let path = entry.path();
            let Ok(meta) = fs::metadata(&path) else {
                continue;
            };
            if !meta.is_file() {
                continue;
            }
        } else if file_type.is_dir() {
            if !is_change_ignored_dir(&name_str, rel_buf.get(..base_len).unwrap_or("")) {
                rel_buf.truncate(base_len);
                rel_buf.push_str(&name_str);
                rel_buf.push('/');
                subdirs.push((entry.path(), rel_buf.clone()));
            }
            continue;
        } else {
            // Regular file: no `stat(2)` needed.
        }

        if (name_str == "MODULE.bazel" && is_root)
            || name_str == "Cargo.toml"
            || name_str == "go.mod"
        {
            rel_buf.truncate(base_len);
            rel_buf.push_str(&name_str);
            out.manifests.push(rel_buf.clone());
            continue;
        }

        rel_buf.truncate(base_len);
        rel_buf.push_str(&name_str);
        let rel_path_obj = Path::new(rel_buf.as_str());
        let Some(adapter) = registry.adapter_for(rel_path_obj) else {
            continue;
        };
        let is_test = adapter.is_test_path(rel_path_obj);
        if is_test && !include_tests {
            continue;
        }

        if let Some(&idx) = manifest_index.get(rel_buf.as_str())
            && let Some(entry_meta) = manifest.files.get(idx)
            && entry_meta.language_id == adapter.id()
            && entry_meta.is_test == is_test
        {
            if let Some(flag) = seen.get(idx) {
                flag.store(true, Ordering::Relaxed);
            }
        } else if !skipped_set.contains(rel_buf.as_str()) {
            out.has_added = true;
        } else {
            // Previously skipped file (oversized, non-UTF-8, binary/ANSI, or parse error).
        }
    }
    Ok(())
}

/// Checks whether the workspace's manifest files (`MODULE.bazel`, `Cargo.toml`, `go.mod`) match
/// the cached manifest list and content hashes.
fn manifests_unchanged(
    root: &Path,
    cached_manifests: &[(String, [u8; 32])],
    discovered_manifests: &[String],
    git_dirty: Option<&FxHashSet<String>>,
    max_code_file_bytes: u64,
) -> bool {
    if cached_manifests.len() != discovered_manifests.len() {
        return false;
    }
    let mut read_buf = Vec::new();
    for ((cached_path, cached_hash), disc_path) in cached_manifests.iter().zip(discovered_manifests)
    {
        if cached_path != disc_path {
            return false;
        }
        if let Some(dirty) = git_dirty
            && !dirty.contains(disc_path.as_str())
        {
            continue;
        }
        let abs = root.join(disc_path);
        let Some(raw) = read_file_into(&abs, max_code_file_bytes, &mut read_buf) else {
            return false;
        };
        if blake3_hash(raw) != *cached_hash {
            return false;
        }
    }
    true
}

/// Detects changes in `root` relative to the cached `manifest.uhdc`.
///
/// Uses a parallel git fast path (`git status -uno -z` overlapped with a zero-stat parallel
/// directory walk) when `HEAD` matches, falling back to a parallel `(size, mtime)` + racy-mtime
/// BLAKE3 walk for non-git directories or when `HEAD` changed.
#[expect(
    clippy::too_many_lines,
    reason = "orchestrates git fast-path and non-git fallback change detection"
)]
pub(crate) fn detect_changes(
    root: &Path,
    registry: &Registry,
    include_tests: bool,
    max_code_file_bytes: u64,
    is_binary_or_ansi: fn(&str) -> bool,
    config: &ParseCacheConfig,
) -> io::Result<ChangeDetection> {
    if !root.is_dir() {
        return Err(io::Error::new(
            io::ErrorKind::NotFound,
            format!("not a directory: '{}'", root.display()),
        ));
    }
    let repo_dir = repo_cache_dir(&config.dir, root);
    let Some(mut manifest) = load_manifest(&repo_dir) else {
        return Ok(ChangeDetection::FullRebuildNeeded);
    };
    if manifest.include_tests != include_tests {
        return Ok(ChangeDetection::FullRebuildNeeded);
    }

    let current_head = query_git_head(root);
    if current_head.is_some() && current_head == manifest.git_head {
        let mut manifest_index: FxHashMap<&str, usize> =
            FxHashMap::with_capacity_and_hasher(manifest.files.len(), FxBuildHasher::default());
        for (idx, file) in manifest.files.iter().enumerate() {
            let _: Option<usize> = manifest_index.insert(file.rel_path.as_str(), idx);
        }
        let mut skipped_set: FxHashSet<&str> = FxHashSet::default();
        for skipped in &manifest.skipped_files {
            let _: bool = skipped_set.insert(skipped.as_str());
        }

        // Git fast path: run `git status -uno -z` in parallel with zero-stat topology walk.
        let (git_dirty_opt, walk_res) = thread::scope(|scope| {
            let h_git = scope.spawn(|| query_git_dirty_tracked(root));
            let walk = walk_check_topology_no_stat(
                root,
                registry,
                include_tests,
                &manifest,
                &manifest_index,
                &skipped_set,
            );
            let dirty = h_git
                .join()
                .unwrap_or_else(|payload| panic::resume_unwind(payload));
            (dirty, walk)
        });

        if let Some(git_dirty) = git_dirty_opt {
            let (topology_same, disc_manifests) = walk_res?;
            // If any previously skipped file was modified in git, trigger full rebuild in case it
            // is now parseable/UTF-8/under size limit.
            let skipped_touched = git_dirty
                .iter()
                .any(|path| skipped_set.contains(path.as_str()));
            if !topology_same
                || skipped_touched
                || !manifests_unchanged(
                    root,
                    &manifest.manifest_files,
                    &disc_manifests,
                    Some(&git_dirty),
                    max_code_file_bytes,
                )
            {
                return Ok(ChangeDetection::FullRebuildNeeded);
            }

            // Collect candidate dirty source files: union of currently dirty tracked files and
            // files that were dirty when the cache was written (so reverts to HEAD are caught!).
            let mut candidate_indices: Vec<usize> = Vec::new();
            for dirty_path in git_dirty
                .iter()
                .map(String::as_str)
                .chain(manifest.git_dirty_paths.iter().map(String::as_str))
            {
                if let Some(&idx) = manifest_index.get(dirty_path) {
                    candidate_indices.push(idx);
                }
            }
            candidate_indices.sort_unstable();
            candidate_indices.dedup();
            drop(skipped_set);
            drop(manifest_index);

            let mut updated_git_dirty: Vec<String> = git_dirty.into_iter().collect();
            updated_git_dirty.sort_unstable();
            manifest.git_dirty_paths = updated_git_dirty;

            let mut changed = Vec::new();
            let mut read_buf = vec![0_u8; READ_BUF_INITIAL_BYTES];
            for file_idx in candidate_indices {
                let Some(entry) = manifest.files.get(file_idx) else {
                    return Ok(ChangeDetection::FullRebuildNeeded);
                };
                let abs = root.join(&entry.rel_path);
                let Some((size, mtime_secs, mtime_nanos)) = file_stat_stamp(&abs) else {
                    return Ok(ChangeDetection::FullRebuildNeeded);
                };
                let Some(raw) = read_file_into(&abs, max_code_file_bytes, &mut read_buf) else {
                    return Ok(ChangeDetection::FullRebuildNeeded);
                };
                let digest = blake3_hash(raw);
                if digest == entry.blake3 {
                    continue;
                }
                let Ok(source) = str::from_utf8(raw) else {
                    return Ok(ChangeDetection::FullRebuildNeeded);
                };
                if is_binary_or_ansi(source) {
                    return Ok(ChangeDetection::FullRebuildNeeded);
                }
                changed.push(ChangedFileInput {
                    file_idx,
                    bytes: raw.to_vec(),
                    size,
                    mtime_secs,
                    mtime_nanos,
                    blake3: digest,
                });
            }
            return Ok(ChangeDetection::SameTopology {
                manifest: Box::new(manifest),
                changed,
            });
        }
    }

    // Non-git or HEAD-changed fallback: parallel stat walk + racy-mtime BLAKE3 verification.
    detect_changes_stat_walk(
        root,
        registry,
        include_tests,
        max_code_file_bytes,
        is_binary_or_ansi,
        manifest,
    )
}

/// Non-git / HEAD-changed change detection using parallel `(size, mtime)` comparison with
/// BLAKE3 verification on any mismatch or within the 2-second racy-mtime window.
#[expect(
    clippy::too_many_lines,
    reason = "parallel stat + racy-mtime BLAKE3 verification across all workspace files"
)]
fn detect_changes_stat_walk(
    root: &Path,
    registry: &Registry,
    include_tests: bool,
    max_code_file_bytes: u64,
    is_binary_or_ansi: fn(&str) -> bool,
    manifest: CacheManifest,
) -> io::Result<ChangeDetection> {
    let discovered = discover::files(root, registry, include_tests)?;
    if discovered.meta != manifest.meta {
        return Ok(ChangeDetection::FullRebuildNeeded);
    }

    let mut manifest_index: FxHashMap<&str, usize> =
        FxHashMap::with_capacity_and_hasher(manifest.files.len(), FxBuildHasher::default());
    for (idx, file) in manifest.files.iter().enumerate() {
        let _: Option<usize> = manifest_index.insert(file.rel_path.as_str(), idx);
    }
    let mut skipped_set: FxHashSet<&str> = FxHashSet::default();
    for skipped in &manifest.skipped_files {
        let _: bool = skipped_set.insert(skipped.as_str());
    }

    // Verify exact file-set topology (ignoring previously skipped files).
    let mut seen = vec![false; manifest.files.len()];
    let mut candidates: Vec<(usize, PathBuf)> = Vec::new();
    for file in &discovered.files {
        if file.size > max_code_file_bytes || skipped_set.contains(file.rel_path.as_str()) {
            continue;
        }
        let Some(&idx) = manifest_index.get(file.rel_path.as_str()) else {
            return Ok(ChangeDetection::FullRebuildNeeded);
        };
        let Some(entry) = manifest.files.get(idx) else {
            return Ok(ChangeDetection::FullRebuildNeeded);
        };
        if entry.language_id != file.language_id || entry.is_test != file.is_test {
            return Ok(ChangeDetection::FullRebuildNeeded);
        }
        if let Some(slot) = seen.get_mut(idx) {
            *slot = true;
        }
        candidates.push((idx, file.abs_path.clone()));
    }
    if !seen.iter().all(|&flag| flag) {
        return Ok(ChangeDetection::FullRebuildNeeded);
    }

    let written_secs = manifest.written_unix_secs;
    let next = AtomicUsize::new(0_usize);
    let workers = thread::available_parallelism()
        .map_or(1_usize, NonZeroUsize::get)
        .min(candidates.len().max(1_usize));
    let invalid = AtomicBool::new(false);

    let mut changed: Vec<ChangedFileInput> = thread::scope(|scope| {
        let cand_ref = &candidates;
        let files_ref = &manifest.files;
        let invalid_ref = &invalid;
        let handles: Vec<_> = iter::repeat_with(|| {
            scope.spawn(|| {
                let mut local = Vec::new();
                let mut read_buf = vec![0_u8; READ_BUF_INITIAL_BYTES];
                loop {
                    let pos = next.fetch_add(1_usize, Ordering::Relaxed);
                    let Some((file_idx, abs_path)) = cand_ref.get(pos) else {
                        break;
                    };
                    let Some(entry) = files_ref.get(*file_idx) else {
                        invalid_ref.store(true, Ordering::Relaxed);
                        break;
                    };
                    let Some((size, mtime_secs, mtime_nanos)) = file_stat_stamp(abs_path) else {
                        invalid_ref.store(true, Ordering::Relaxed);
                        break;
                    };
                    let mtime_u64 = u64::try_from(mtime_secs).unwrap_or(0_u64);
                    let is_racy = mtime_u64.saturating_add(RACY_MTIME_WINDOW_SECS) >= written_secs;
                    if !is_racy
                        && size == entry.size
                        && mtime_secs == entry.mtime_secs
                        && mtime_nanos == entry.mtime_nanos
                    {
                        continue;
                    }
                    let Some(raw) = read_file_into(abs_path, max_code_file_bytes, &mut read_buf)
                    else {
                        invalid_ref.store(true, Ordering::Relaxed);
                        break;
                    };
                    let digest = blake3_hash(raw);
                    if digest == entry.blake3 {
                        continue;
                    }
                    let Ok(source) = str::from_utf8(raw) else {
                        invalid_ref.store(true, Ordering::Relaxed);
                        break;
                    };
                    if is_binary_or_ansi(source) {
                        invalid_ref.store(true, Ordering::Relaxed);
                        break;
                    }
                    local.push(ChangedFileInput {
                        file_idx: *file_idx,
                        bytes: raw.to_vec(),
                        size,
                        mtime_secs,
                        mtime_nanos,
                        blake3: digest,
                    });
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
    });

    if invalid.load(Ordering::Relaxed) {
        return Ok(ChangeDetection::FullRebuildNeeded);
    }
    changed.sort_unstable_by_key(|item| item.file_idx);
    Ok(ChangeDetection::SameTopology {
        manifest: Box::new(manifest),
        changed,
    })
}

// ---------------------------------------------------------------------------
// Export-surface and type-span fingerprinting
// ---------------------------------------------------------------------------

/// Computes `(export_hash, type_span_hash)` for an [`ExtractedFile`].
///
/// `export_hash` covers every non-body declaration, import, type, callable signature, global
/// binding, trait impl, and file flag (excluding local bindings, call sites, and declaration
/// spans). `type_span_hash` covers type & field line spans used by `companion_types_dag`.
#[must_use]
#[expect(
    clippy::too_many_lines,
    reason = "hashes every non-body field of ExtractedFile and HirFile for exact change detection"
)]
pub(crate) fn compute_file_fingerprints(file: &ExtractedFile) -> (u64, u64) {
    let mut buf = Vec::with_capacity(512_usize);
    write_str(&mut buf, &file.rel_path);
    write_str(&mut buf, file.language_id);
    write_bool(&mut buf, file.is_test);
    write_vec_string(&mut buf, &file.os_tags);
    write_vec_opt_string(&mut buf, &file.import_resolutions);
    write_vec_vec_string(&mut buf, &file.import_candidates);
    write_vec_vec_string(&mut buf, &file.member_candidates);
    write_vec_vec_string(&mut buf, &file.mod_candidates);
    write_opt_string(&mut buf, file.module.as_deref());
    write_subtyping(&mut buf, file.subtyping);
    write_file_flags(&mut buf, file.flags);

    let hir = &file.hir;
    write_opt_string(&mut buf, hir.package.as_deref());
    write_bool(&mut buf, hir.is_module);
    write_vec(&mut buf, &hir.default_export_members, encode_export_member);
    write_vec(&mut buf, &hir.imports, |out, imp| {
        write_str(out, &imp.path);
        write_opt_string(out, imp.symbol.as_deref());
        write_opt_string(out, imp.alias.as_deref());
        write_bool(out, imp.is_glob);
        write_bool(out, imp.is_private);
    });
    write_vec(&mut buf, &hir.types, |out, decl| {
        write_str(out, &decl.name);
        let kind_tag = match decl.kind {
            TypeKind::Struct => 0_u8,
            TypeKind::Class => 1_u8,
            TypeKind::Interface => 2_u8,
            TypeKind::Enum => 3_u8,
            TypeKind::Alias => 4_u8,
        };
        out.push(kind_tag);
        write_vec_string(out, &decl.type_params);
        write_vec(out, &decl.fields, |fout, field| {
            write_opt_string(fout, field.name.as_deref());
            write_str(fout, &field.type_name);
            match &field.value {
                None => fout.push(0_u8),
                Some(src) => {
                    fout.push(1_u8);
                    encode_binding_source(fout, src);
                }
            }
        });
        write_vec_string(out, &decl.methods);
        write_vec(out, &decl.method_sigs, encode_method_sig);
        write_opt_string(out, decl.alias_target.as_deref());
        write_opt_string(out, decl.display_name.as_deref());
        write_opt_string(out, decl.namespace.as_deref());
    });
    write_vec(&mut buf, &hir.callables, |out, callable| {
        write_str(out, &callable.name);
        let kind_tag = match callable.kind {
            CallableKind::Function => 0_u8,
            CallableKind::Method => 1_u8,
            CallableKind::Constructor => 2_u8,
            CallableKind::Macro => 3_u8,
        };
        let vis_tag = match callable.visibility {
            Visibility::Unknown => 0_u8,
            Visibility::File => 1_u8,
            Visibility::Module => 2_u8,
            Visibility::Public => 3_u8,
        };
        let virt_tag = match callable.is_virtual {
            None => 0_u8,
            Some(false) => 1_u8,
            Some(true) => 2_u8,
        };
        out.push(kind_tag | (vis_tag << 2_u32) | (virt_tag << 4_u32));
        let flags = u8::from(callable.is_test)
            | (u8::from(callable.is_property) << 1_u32)
            | (u8::from(callable.is_static) << 2_u32)
            | (u8::from(callable.consumes_self) << 3_u32)
            | (u8::from(callable.is_variadic) << 4_u32)
            | (u8::from(callable.is_final) << 5_u32)
            | (u8::from(callable.has_body) << 6_u32)
            | (u8::from(callable.is_overload_signature) << 7_u32);
        out.push(flags);
        write_opt_string(out, callable.owner_type.as_deref());
        write_vec_string(out, &callable.type_params);
        write_vec(out, &callable.params, encode_param);
        write_vec_string(out, &callable.return_types);
        write_var_u32(out, callable.optional_params);
        match &callable.param_labels {
            None => out.push(0_u8),
            Some(labels) => {
                out.push(1_u8);
                write_vec_opt_string(out, labels);
            }
        }
        write_opt_string(out, callable.implements.as_deref());
        write_vec(out, &callable.returned_values, encode_returned_value);
    });
    // Include only global bindings (`enclosing_callable.is_none()`), excluding spans.
    let global_count = hir
        .bindings
        .iter()
        .filter(|binding| binding.enclosing_callable.is_none())
        .count();
    write_var_usize(&mut buf, global_count);
    for binding in &hir.bindings {
        if binding.enclosing_callable.is_some() {
            continue;
        }
        write_str(&mut buf, &binding.name);
        encode_binding_source(&mut buf, &binding.source);
        encode_opt_possible_reason(&mut buf, binding.possible);
        write_vec_string(&mut buf, &binding.bounds);
    }
    write_vec(&mut buf, &hir.generated, encode_generated_name);
    write_vec(&mut buf, &hir.implementations, encode_implements_evidence);
    write_vec(&mut buf, &hir.trait_impls, |out, ti| {
        write_str(out, &ti.owner);
        write_str(out, &ti.supertype);
    });
    write_vec_string(&mut buf, &hir.unconstrained_blanket_traits);
    write_vec(&mut buf, &hir.stdlib_blanket_traits, |out, pair| {
        write_str(out, &pair.0);
        write_str(out, &pair.1);
    });
    write_vec(&mut buf, &hir.mod_decls, |out, decl| {
        write_str(out, &decl.name);
        write_bool(out, decl.inline);
        write_bool(out, decl.macro_use);
    });
    let export_hash = shard_checksum(&buf);

    buf.clear();
    write_var_usize(&mut buf, hir.types.len());
    for decl in &hir.types {
        write_var_u32(&mut buf, decl.span.start_line);
        write_var_u32(&mut buf, decl.span.end_line);
        write_var_usize(&mut buf, decl.fields.len());
        for field in &decl.fields {
            if field.value.is_none() {
                write_var_u32(&mut buf, field.span.start_line);
            }
        }
    }
    let type_span_hash = shard_checksum(&buf);
    (export_hash, type_span_hash)
}

// ---------------------------------------------------------------------------
// Manifest serialization & deserialization
// ---------------------------------------------------------------------------

/// Path to `<repo_dir>/manifest.uhdc`.
fn manifest_file_path(repo_dir: &Path) -> PathBuf {
    repo_dir.join("manifest.uhdc")
}

/// Fast 64-bit word-at-a-time integrity checksum for internal resolved-graph cache blobs
/// (detects truncation or corruption at memory-bandwidth speed; source file content hashing still
/// uses spec-exact BLAKE3-256).
#[must_use]
#[expect(
    clippy::little_endian_bytes,
    reason = "binary cache integrity checksum reads little-endian 64-bit words"
)]
fn fast_blob_checksum(bytes: &[u8]) -> u64 {
    const K1: u64 = 0x517c_c1b7_2722_0a95_u64;
    const K2: u64 = 0x9e37_79b9_7f4a_7c15_u64;
    let mut acc1 = u64::try_from(bytes.len()).unwrap_or(0_u64).wrapping_mul(K1);
    let mut acc2 = K2;
    let (chunks, rem) = bytes.as_chunks::<8_usize>();
    for chunk in chunks {
        let word = u64::from_le_bytes(*chunk);
        acc1 = (acc1 ^ word).rotate_left(27_u32).wrapping_mul(K1);
        acc2 = acc2.wrapping_add(word).rotate_left(31_u32).wrapping_mul(K2);
    }
    if !rem.is_empty() {
        let mut tail = [0_u8; 8];
        if let Some(dst) = tail.get_mut(..rem.len()) {
            dst.copy_from_slice(rem);
        }
        let word = u64::from_le_bytes(tail);
        acc1 = (acc1 ^ word).rotate_left(27_u32).wrapping_mul(K1);
        acc2 = acc2.wrapping_add(word).rotate_left(31_u32).wrapping_mul(K2);
    }
    let mixed = acc1 ^ acc2.rotate_left(17_u32);
    mixed ^ (mixed >> 33_u32)
}

/// Writes a versioned, checksummed blob atomically to `target_path`.
fn save_checked_blob(repo_dir: &Path, file_name: &str, magic: [u8; 4], body: &[u8]) {
    if fs::create_dir_all(repo_dir).is_err() {
        return;
    }
    let mut out = Vec::with_capacity(body.len().saturating_add(16_usize));
    out.extend_from_slice(&magic);
    write_u32_le(&mut out, GRAPH_CACHE_VERSION);
    out.extend_from_slice(body);
    let checksum = fast_blob_checksum(&out);
    write_u64_le(&mut out, checksum);
    let pid = process::id();
    let target = repo_dir.join(file_name);
    let tmp = repo_dir.join(format!("{file_name}.tmp.{pid}"));
    if write_atomic(&tmp, &target, &out).is_err() {
        drop(fs::remove_file(&tmp));
    }
}

/// Reads and verifies a versioned, checksummed blob, returning its raw payload slice.
#[expect(
    clippy::little_endian_bytes,
    reason = "binary cache header and checksum are explicitly little-endian"
)]
fn load_checked_blob(path: &Path, expected_magic: [u8; 4]) -> Option<Vec<u8>> {
    let bytes = fs::read(path).ok()?;
    let min_len = 16_usize;
    if bytes.len() < min_len {
        return None;
    }
    let body_end = bytes.len().checked_sub(8_usize)?;
    let full_body = bytes.get(..body_end)?;
    let trailer: [u8; 8] = bytes.get(body_end..)?.try_into().ok()?;
    if fast_blob_checksum(full_body) != u64::from_le_bytes(trailer) {
        return None;
    }
    if full_body.get(..4_usize) != Some(&expected_magic) {
        return None;
    }
    let ver_bytes: [u8; 4] = full_body.get(4_usize..8_usize)?.try_into().ok()?;
    if u32::from_le_bytes(ver_bytes) != GRAPH_CACHE_VERSION {
        return None;
    }
    Some(full_body.get(8_usize..)?.to_vec())
}

/// Encodes [`WorkspaceMeta`] into `buf`.
fn encode_workspace_meta(buf: &mut Vec<u8>, meta: &WorkspaceMeta) {
    write_vec_string(buf, &meta.go_modules);
    write_opt_string(buf, meta.bazel_module_name.as_deref());
    write_var_usize(buf, meta.packages.len());
    for (key, val) in &meta.packages {
        write_str(buf, key);
        write_str(buf, val);
    }
    write_var_usize(buf, meta.package_lib_paths.len());
    for (key, val) in &meta.package_lib_paths {
        write_str(buf, key);
        write_str(buf, val);
    }
    write_var_usize(buf, meta.package_aliases.len());
    for ((dir, alias), target) in &meta.package_aliases {
        write_str(buf, dir);
        write_str(buf, alias);
        write_str(buf, target);
    }
}

/// Decodes [`WorkspaceMeta`] from `reader`.
fn decode_workspace_meta(reader: &mut Reader<'_>) -> Option<WorkspaceMeta> {
    let go_modules = read_vec_string(reader)?;
    let bazel_module_name = read_opt_string(reader)?;
    let pkg_len = reader.read_var_usize()?;
    let mut packages = BTreeMap::new();
    for _ in 0_usize..pkg_len {
        let key = reader.read_string()?;
        let val = reader.read_string()?;
        drop(packages.insert(key, val));
    }
    let lib_len = reader.read_var_usize()?;
    let mut package_lib_paths = BTreeMap::new();
    for _ in 0_usize..lib_len {
        let key = reader.read_string()?;
        let val = reader.read_string()?;
        drop(package_lib_paths.insert(key, val));
    }
    let alias_len = reader.read_var_usize()?;
    let mut package_aliases = BTreeMap::new();
    for _ in 0_usize..alias_len {
        let dir = reader.read_string()?;
        let alias = reader.read_string()?;
        let target = reader.read_string()?;
        drop(package_aliases.insert((dir, alias), target));
    }
    Some(WorkspaceMeta {
        go_modules,
        bazel_module_name,
        packages,
        package_lib_paths,
        package_aliases,
    })
}

/// Saves `manifest` atomically to `<repo_dir>/manifest.uhdc`.
pub(crate) fn save_manifest(repo_dir: &Path, manifest: &CacheManifest) {
    let mut buf = Vec::with_capacity(manifest.files.len().saturating_mul(96_usize));
    write_bool(&mut buf, manifest.include_tests);
    write_u64_le(&mut buf, manifest.written_unix_secs);
    write_opt_string(&mut buf, manifest.git_head.as_deref());
    write_vec_string(&mut buf, &manifest.git_dirty_paths);
    encode_workspace_meta(&mut buf, &manifest.meta);
    write_var_usize(&mut buf, manifest.manifest_files.len());
    for (path, digest) in &manifest.manifest_files {
        write_str(&mut buf, path);
        buf.extend_from_slice(digest);
    }
    write_vec_string(&mut buf, &manifest.skipped_files);
    write_var_usize(&mut buf, manifest.files.len());
    for file in &manifest.files {
        write_str(&mut buf, &file.rel_path);
        write_str(&mut buf, &file.language_id);
        write_bool(&mut buf, file.is_test);
        write_var_u64(&mut buf, file.size);
        write_u64_le(&mut buf, file.mtime_secs.cast_unsigned());
        write_var_u32(&mut buf, file.mtime_nanos);
        buf.extend_from_slice(&file.blake3);
        write_u64_le(&mut buf, file.export_hash);
        write_u64_le(&mut buf, file.type_span_hash);
    }
    save_checked_blob(repo_dir, "manifest.uhdc", MANIFEST_MAGIC, &buf);
}

/// Loads and verifies `<repo_dir>/manifest.uhdc`.
fn load_manifest(repo_dir: &Path) -> Option<CacheManifest> {
    let body = load_checked_blob(&manifest_file_path(repo_dir), MANIFEST_MAGIC)?;
    let mut reader = Reader::new(&body);
    let include_tests = reader.read_bool()?;
    let written_unix_secs = reader.read_u64_le()?;
    let git_head = read_opt_string(&mut reader)?;
    let git_dirty_paths = read_vec_string(&mut reader)?;
    let meta = decode_workspace_meta(&mut reader)?;
    let mf_len = reader.read_var_usize()?;
    let mut manifest_files = Vec::with_capacity(mf_len.min(MAX_PREALLOC_ITEMS));
    for _ in 0_usize..mf_len {
        let path = reader.read_string()?;
        let digest: [u8; 32] = reader.take(32_usize)?.try_into().ok()?;
        manifest_files.push((path, digest));
    }
    let skipped_files = read_vec_string(&mut reader)?;
    let file_len = reader.read_var_usize()?;
    let mut files = Vec::with_capacity(file_len.min(0x0001_0000_usize));
    for _ in 0_usize..file_len {
        let rel_path = reader.read_string()?;
        let language_id = reader.read_string()?;
        let is_test = reader.read_bool()?;
        let size = reader.read_var_u64()?;
        let mtime_secs = reader.read_u64_le()?.cast_signed();
        let mtime_nanos = reader.read_var_u32()?;
        let blake3: [u8; 32] = reader.take(32_usize)?.try_into().ok()?;
        let export_hash = reader.read_u64_le()?;
        let type_span_hash = reader.read_u64_le()?;
        files.push(ManifestFile {
            rel_path,
            language_id,
            is_test,
            size,
            mtime_secs,
            mtime_nanos,
            blake3,
            export_hash,
            type_span_hash,
        });
    }
    if reader.remaining() != 0_usize {
        return None;
    }
    Some(CacheManifest {
        include_tests,
        written_unix_secs,
        git_head,
        git_dirty_paths,
        meta,
        manifest_files,
        skipped_files,
        files,
    })
}

/// Builds a fresh [`CacheManifest`] from freshly extracted files, reusing `precomputed_stamps`
/// (from parse-cache extraction) when provided to avoid re-statting and re-hashing every file.
#[expect(
    clippy::too_many_lines,
    reason = "collects manifest paths, hashes them, and computes per-file fingerprints in parallel"
)]
pub(crate) fn build_cache_manifest(
    root: &Path,
    extracted: &[ExtractedFile],
    precomputed_stamps: Option<&[ExtractedFileStamp]>,
    skipped_files: Vec<String>,
    meta: &WorkspaceMeta,
    include_tests: bool,
    max_code_file_bytes: u64,
) -> CacheManifest {
    let git_head = query_git_head(root);
    let mut git_dirty_paths: Vec<String> = if git_head.is_some() {
        query_git_dirty_tracked(root).map_or_else(Vec::new, |set| set.into_iter().collect())
    } else {
        Vec::new()
    };
    git_dirty_paths.sort_unstable();
    let written_unix_secs = now_unix_secs();

    // Collect manifest files (`MODULE.bazel`, `Cargo.toml`, `go.mod`) with BLAKE3 hashes.
    let mut manifest_paths: Vec<String> = Vec::new();
    if root.join("MODULE.bazel").is_file() {
        manifest_paths.push("MODULE.bazel".to_owned());
    }
    for dir in meta.packages.values() {
        let path = if dir.is_empty() {
            "Cargo.toml".to_owned()
        } else {
            format!("{dir}/Cargo.toml")
        };
        if root.join(&path).is_file() {
            manifest_paths.push(path);
        }
    }
    for (dir, _) in meta.package_aliases.keys() {
        let path = if dir.is_empty() {
            "Cargo.toml".to_owned()
        } else {
            format!("{dir}/Cargo.toml")
        };
        if root.join(&path).is_file() {
            manifest_paths.push(path);
        }
    }
    if root.join("go.mod").is_file() {
        manifest_paths.push("go.mod".to_owned());
    }
    manifest_paths.sort_unstable();
    manifest_paths.dedup();
    let mut manifest_files = Vec::with_capacity(manifest_paths.len());
    let mut read_buf = Vec::new();
    for rel in manifest_paths {
        let abs = root.join(&rel);
        if let Some(raw) = read_file_into(&abs, max_code_file_bytes, &mut read_buf) {
            manifest_files.push((rel, blake3_hash(raw)));
        }
    }

    // Compute per-file `(size, mtime, blake3, export_hash, type_span_hash)` in parallel.
    let stamps_slice = precomputed_stamps.filter(|stamps| stamps.len() == extracted.len());
    let workers = thread::available_parallelism()
        .map_or(1_usize, NonZeroUsize::get)
        .min(extracted.len().max(1_usize));
    let chunk_size = extracted.len().div_ceil(workers).max(1_usize);
    let files: Vec<ManifestFile> = thread::scope(|scope| {
        #[expect(
            clippy::needless_collect,
            reason = "spawn all manifest worker threads before joining any"
        )]
        let handles: Vec<_> = extracted
            .chunks(chunk_size)
            .enumerate()
            .map(|(chunk_idx, chunk)| {
                let start = chunk_idx.saturating_mul(chunk_size);
                let stamp_chunk =
                    stamps_slice.and_then(|all| all.get(start..start.saturating_add(chunk.len())));
                scope.spawn(move || {
                    let mut out = Vec::with_capacity(chunk.len());
                    let mut local_buf = if stamp_chunk.is_some() {
                        Vec::new()
                    } else {
                        vec![0_u8; READ_BUF_INITIAL_BYTES]
                    };
                    for (offset, file) in chunk.iter().enumerate() {
                        let (size, mtime_secs, mtime_nanos, blake3) = stamp_chunk
                            .and_then(|stamps| stamps.get(offset))
                            .map_or_else(
                                || {
                                    let abs = root.join(&file.rel_path);
                                    let (sz, ms, mn) =
                                        file_stat_stamp(&abs).unwrap_or((0_u64, 0_i64, 0_u32));
                                    let digest =
                                        read_file_into(&abs, max_code_file_bytes, &mut local_buf)
                                            .map_or([0_u8; 32], blake3_hash);
                                    (sz, ms, mn, digest)
                                },
                                |stamp| {
                                    (
                                        stamp.size,
                                        stamp.mtime_secs,
                                        stamp.mtime_nanos,
                                        stamp.blake3,
                                    )
                                },
                            );
                        let (export_hash, type_span_hash) = compute_file_fingerprints(file);
                        out.push(ManifestFile {
                            rel_path: file.rel_path.clone(),
                            language_id: file.language_id.to_owned(),
                            is_test: file.is_test,
                            size,
                            mtime_secs,
                            mtime_nanos,
                            blake3,
                            export_hash,
                            type_span_hash,
                        });
                    }
                    out
                })
            })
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

    CacheManifest {
        include_tests,
        written_unix_secs,
        git_head,
        git_dirty_paths,
        meta: meta.clone(),
        manifest_files,
        skipped_files,
        files,
    }
}

// ---------------------------------------------------------------------------
// Compact string-table helper for graph & DAG binary encoding
// ---------------------------------------------------------------------------

/// Deduplicating string table for compact binary serialization.
struct StringTableEncoder {
    /// Map from string value to dense `u32` index.
    map: FxHashMap<String, u32>,
    /// Strings in assigned index order.
    strings: Vec<String>,
}

impl StringTableEncoder {
    /// Creates an empty [`StringTableEncoder`].
    fn new() -> Self {
        Self {
            map: FxHashMap::default(),
            strings: Vec::new(),
        }
    }

    /// Interns `text` and returns its dense `u32` ID.
    fn intern(&mut self, text: &str) -> u32 {
        if let Some(&id) = self.map.get(text) {
            return id;
        }
        let id = u32::try_from(self.strings.len()).unwrap_or(u32::MAX);
        self.strings.push(text.to_owned());
        let _: Option<u32> = self.map.insert(text.to_owned(), id);
        id
    }

    /// Writes the string table header into `buf`.
    fn write_to(&self, buf: &mut Vec<u8>) {
        write_var_usize(buf, self.strings.len());
        for text in &self.strings {
            write_str(buf, text);
        }
    }
}

/// Reads a string table produced by [`StringTableEncoder::write_to`].
fn read_string_table(reader: &mut Reader<'_>) -> Option<Vec<String>> {
    let count = reader.read_var_usize()?;
    let mut out = Vec::with_capacity(count.min(0x0001_0000_usize));
    for _ in 0_usize..count {
        out.push(reader.read_string()?);
    }
    Some(out)
}

/// Encodes [`DispatchKind`] as a 4-bit tag (`0..=9`).
const fn dispatch_to_tag(kind: DispatchKind) -> u8 {
    match kind {
        DispatchKind::Direct => 0_u8,
        DispatchKind::DynamicDispatch => 1_u8,
        DispatchKind::NonVirtual => 2_u8,
        DispatchKind::Override => 3_u8,
        DispatchKind::Bridge => 4_u8,
        DispatchKind::StructField => 5_u8,
        DispatchKind::Embeds => 6_u8,
        DispatchKind::Implements => 7_u8,
        DispatchKind::TypeAlias => 8_u8,
        DispatchKind::Generated => 9_u8,
        DispatchKind::FunctionRef => 10_u8,
    }
}

/// Decodes [`DispatchKind`] from a 4-bit tag.
const fn tag_to_dispatch(tag: u8) -> Option<DispatchKind> {
    match tag {
        0_u8 => Some(DispatchKind::Direct),
        1_u8 => Some(DispatchKind::DynamicDispatch),
        2_u8 => Some(DispatchKind::NonVirtual),
        3_u8 => Some(DispatchKind::Override),
        4_u8 => Some(DispatchKind::Bridge),
        5_u8 => Some(DispatchKind::StructField),
        6_u8 => Some(DispatchKind::Embeds),
        7_u8 => Some(DispatchKind::Implements),
        8_u8 => Some(DispatchKind::TypeAlias),
        9_u8 => Some(DispatchKind::Generated),
        10_u8 => Some(DispatchKind::FunctionRef),
        _ => None,
    }
}

/// Encodes [`ExternalKind`] as a 2-bit tag.
const fn external_kind_to_tag(kind: ExternalKind) -> u8 {
    match kind {
        ExternalKind::Stdlib => 0_u8,
        ExternalKind::Dependency => 1_u8,
        ExternalKind::Interface => 2_u8,
        ExternalKind::Generated => 3_u8,
    }
}

/// Decodes [`ExternalKind`] from a 2-bit tag.
const fn tag_to_external_kind(tag: u8) -> Option<ExternalKind> {
    match tag {
        0_u8 => Some(ExternalKind::Stdlib),
        1_u8 => Some(ExternalKind::Dependency),
        2_u8 => Some(ExternalKind::Interface),
        3_u8 => Some(ExternalKind::Generated),
        _ => None,
    }
}

/// Encodes `Option<PossibleReason>` as a 4-bit tag (`0..=9`).
const fn possible_to_tag(reason: Option<PossibleReason>) -> u8 {
    match reason {
        None => 0_u8,
        Some(PossibleReason::AmbiguousOverload) => 1_u8,
        Some(PossibleReason::DispatchNoEvidence) => 2_u8,
        Some(PossibleReason::FallbackNameMatch) => 3_u8,
        Some(PossibleReason::UnresolvedInclude) => 4_u8,
        Some(PossibleReason::AlternativeDefinition) => 5_u8,
        Some(PossibleReason::ReassignableBinding) => 6_u8,
        Some(PossibleReason::DecoratorWrapped) => 7_u8,
        Some(PossibleReason::ExternalShadowing) => 8_u8,
        Some(PossibleReason::UnionMember) => 9_u8,
    }
}

/// Decodes `Option<PossibleReason>` from a 4-bit tag.
#[expect(
    clippy::option_option,
    reason = "outer Option signals decode failure, inner Option is decoded optional reason"
)]
const fn tag_to_possible(tag: u8) -> Option<Option<PossibleReason>> {
    match tag {
        0_u8 => Some(None),
        1_u8 => Some(Some(PossibleReason::AmbiguousOverload)),
        2_u8 => Some(Some(PossibleReason::DispatchNoEvidence)),
        3_u8 => Some(Some(PossibleReason::FallbackNameMatch)),
        4_u8 => Some(Some(PossibleReason::UnresolvedInclude)),
        5_u8 => Some(Some(PossibleReason::AlternativeDefinition)),
        6_u8 => Some(Some(PossibleReason::ReassignableBinding)),
        7_u8 => Some(Some(PossibleReason::DecoratorWrapped)),
        8_u8 => Some(Some(PossibleReason::ExternalShadowing)),
        9_u8 => Some(Some(PossibleReason::UnionMember)),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Compact SCC-core encoding (`scc_core.uhdg` for 0-changed fast path)
// ---------------------------------------------------------------------------

/// Saves minimal `Workspace` data needed by `scc::with_condensed_dag` to `scc_core.uhdg`,
/// stripping the repeated `<rel_path>::` prefix from callable qualified names.
fn save_scc_core(repo_dir: &Path, index: &Workspace) {
    let mut buf = Vec::with_capacity(
        index
            .files
            .len()
            .saturating_mul(48_usize)
            .saturating_add(index.callables.len().saturating_mul(24_usize)),
    );
    write_var_usize(&mut buf, index.files.len());
    for file in &index.files {
        write_str(&mut buf, &file.rel_path);
    }
    write_var_usize(&mut buf, index.callables.len());
    for callable in &index.callables {
        write_var_u32(&mut buf, callable.file_id.0);
        write_str(&mut buf, &callable.name);
        let rel_path = index
            .files
            .get(callable.file_id.idx())
            .map_or("", |file| file.rel_path.as_str());
        let stripped = callable
            .qualified_name
            .strip_prefix(rel_path)
            .and_then(|rest| rest.strip_prefix("::"));
        let has_prefix = stripped.is_some();
        let qname_tail = stripped.unwrap_or(&callable.qualified_name);
        write_str(&mut buf, qname_tail);
        write_opt_string(&mut buf, callable.owner_type.as_deref());
        write_var_u32(&mut buf, callable.span.start_line);
        write_var_u32(&mut buf, callable.span.end_line);
        let flags = u8::from(callable.is_test)
            | (u8::from(callable.has_body) << 1_u32)
            | (u8::from(callable.is_declaration) << 2_u32)
            | (u8::from(has_prefix) << 3_u32);
        buf.push(flags);
    }
    let display_types: Vec<&IndexedType> = index
        .types
        .iter()
        .filter(|decl| decl.display_name.is_some())
        .collect();
    write_var_usize(&mut buf, display_types.len());
    for decl in display_types {
        write_var_u32(&mut buf, decl.file_id.0);
        write_str(&mut buf, &decl.name);
        write_opt_string(&mut buf, decl.display_name.as_deref());
    }
    save_checked_blob(repo_dir, "scc_core.uhdg", SCC_CORE_MAGIC, &buf);
}

/// Loads minimal `Workspace` for `scc::with_condensed_dag` from `scc_core.uhdg`.
#[expect(
    clippy::too_many_lines,
    reason = "decodes files, callables, and display-name types for minimal SCC Workspace"
)]
fn load_scc_core(repo_dir: &Path) -> Option<Workspace> {
    let body = load_checked_blob(&repo_dir.join("scc_core.uhdg"), SCC_CORE_MAGIC)?;
    let mut reader = Reader::new(&body);
    let file_len = reader.read_var_usize()?;
    let mut files = Vec::with_capacity(file_len.min(0x0001_0000_usize));
    for idx in 0_usize..file_len {
        let rel_path = reader.read_string()?;
        files.push(IndexedFile {
            id: FileId(u32::try_from(idx).unwrap_or(u32::MAX)),
            rel_path,
            dir_path: String::new(),
            language_id: "",
            is_test: false,
            package: None,
            imports: Vec::new(),
            os_tags: Vec::new(),
            import_resolutions: Vec::new(),
            import_candidates: Vec::new(),
            member_candidates: Vec::new(),
            module: String::new(),
            nested_simple_names: false,
            subtyping: Subtyping::Structural,
            dir_visible: false,
            overloading: false,
            locals_type_earlier_uses: false,
            is_module: false,
            mod_decls: Vec::new(),
            mod_files: Vec::new(),
            mod_candidates: Vec::new(),
            import_by_name: FxHashMap::default(),
            default_export_members: Vec::new(),
        });
    }

    let callable_len = reader.read_var_usize()?;
    let mut callables = Vec::with_capacity(callable_len.min(0x0004_0000_usize));
    for idx in 0_usize..callable_len {
        let file_id = FileId(reader.read_var_u32()?);
        let name = reader.read_string()?;
        let qname_tail = reader.read_string()?;
        let owner_type = read_opt_string(&mut reader)?;
        let start_line = reader.read_var_u32()?;
        let end_line = reader.read_var_u32()?;
        let flags = reader.read_u8()?;
        if (flags & !0x0f_u8) != 0_u8 {
            return None;
        }
        let qualified_name = if (flags & 0x08_u8) != 0_u8 {
            let rel_path = files
                .get(file_id.idx())
                .map_or("", |indexed| indexed.rel_path.as_str());
            let mut full = String::with_capacity(
                rel_path
                    .len()
                    .saturating_add(2_usize)
                    .saturating_add(qname_tail.len()),
            );
            full.push_str(rel_path);
            full.push_str("::");
            full.push_str(&qname_tail);
            full
        } else {
            qname_tail
        };
        callables.push(IndexedCallable {
            id: CallableId(u32::try_from(idx).unwrap_or(u32::MAX)),
            file_id,
            name,
            qualified_name,
            kind: CallableKind::Function,
            owner_type,
            type_params: Vec::new(),
            param_types: Vec::new(),
            return_types: Vec::new(),
            is_test: (flags & 0x01_u8) != 0_u8,
            is_property: false,
            is_static: false,
            consumes_self: false,
            visibility: Visibility::Unknown,
            is_variadic: false,
            optional_params: 0_u32,
            param_labels: None,
            is_final: false,
            is_virtual: None,
            has_body: (flags & 0x02_u8) != 0_u8,
            is_declaration: (flags & 0x04_u8) != 0_u8,
            implements: None,
            returned_values: Vec::new(),
            span: Span::new(start_line, end_line, 0_u32, 0_u32),
            owner_short_range: (0_u32, 0_u32),
        });
    }

    let display_len = reader.read_var_usize()?;
    let mut types = Vec::with_capacity(display_len.min(MAX_PREALLOC_ITEMS));
    for idx in 0_usize..display_len {
        let file_id = FileId(reader.read_var_u32()?);
        let name = reader.read_string()?;
        let display_name = read_opt_string(&mut reader)?;
        types.push(IndexedType {
            id: TypeId(u32::try_from(idx).unwrap_or(u32::MAX)),
            file_id,
            name,
            qualified_name: String::new(),
            kind: TypeKind::Struct,
            type_params: Vec::new(),
            fields: Vec::new(),
            methods: Vec::new(),
            method_sigs: Vec::new(),
            alias_target: None,
            is_test: false,
            span: Span::new(0_u32, 0_u32, 0_u32, 0_u32),
            display_name,
            namespace: None,
        });
    }

    if reader.remaining() != 0_usize {
        return None;
    }
    Some(Workspace::from_minimal_scc(files, callables, types))
}

// ---------------------------------------------------------------------------
// Sharded resolved-graph partitioning & splicing (`res_00..NN.uhdm` + `res_overrides.uhdm`)
// ---------------------------------------------------------------------------

/// One sharded slice of `ResolutionOutput` covering a contiguous `FileId` range.
#[derive(Default, Clone)]
pub(crate) struct ResolutionShard {
    /// Non-override edges whose `from` callable belongs to this shard's `FileId` range.
    pub edges: Vec<ResolvedEdge>,
    /// External hits whose `from` callable belongs to this shard's `FileId` range.
    pub externals: Vec<ExternalHit>,
    /// Unresolved calls whose file belongs to this shard's `FileId` range.
    pub unresolved: Vec<UnresolvedCall>,
}

/// Returns `true` when `edge` is a global proto-generated service edge (stored alongside
/// override edges in `res_overrides.uhdm` so body-only edits can refresh its line in O(1)).
fn is_proto_generated_service_edge(index: &Workspace, edge: &ResolvedEdge) -> bool {
    if edge.dispatch != DispatchKind::Generated || index.generated_rpcs.is_empty() {
        return false;
    }
    index
        .callables
        .get(edge.from.idx())
        .and_then(|callable| index.files.get(callable.file_id.idx()))
        .is_some_and(|file| file.language_id == "proto")
}

/// Partitions a full [`ResolutionOutput`] into `num_shards` per-file shards plus override and
/// proto-generated service edges.
fn partition_resolution(
    index: &Workspace,
    resolution: &ResolutionOutput,
    num_shards: usize,
) -> (Vec<ResolutionShard>, Vec<ResolvedEdge>, Vec<ResolvedEdge>) {
    let file_count = index.files.len();
    let shard_count = num_shards.max(1_usize);
    let mut shards: Vec<ResolutionShard> = vec![ResolutionShard::default(); shard_count];
    let mut overrides = Vec::new();
    let mut proto_generated = Vec::new();

    for edge in &resolution.edges {
        if edge.dispatch == DispatchKind::Override {
            overrides.push(edge.clone());
            continue;
        }
        if is_proto_generated_service_edge(index, edge) {
            proto_generated.push(edge.clone());
            continue;
        }
        let file_idx = index
            .callables
            .get(edge.from.idx())
            .map_or(0_usize, |callable| callable.file_id.idx());
        let s_idx = mmap_cache::shard_for_file(file_idx, file_count, shard_count);
        if let Some(shard) = shards.get_mut(s_idx) {
            shard.edges.push(edge.clone());
        }
    }
    for hit in &resolution.externals {
        let file_idx = index
            .callables
            .get(hit.from.idx())
            .map_or(0_usize, |callable| callable.file_id.idx());
        let s_idx = mmap_cache::shard_for_file(file_idx, file_count, shard_count);
        if let Some(shard) = shards.get_mut(s_idx) {
            shard.externals.push(hit.clone());
        }
    }
    for call in &resolution.unresolved {
        let file_idx = index
            .files_by_path
            .get(call.file.as_str())
            .map_or(0_usize, |fid| fid.idx());
        let s_idx = mmap_cache::shard_for_file(file_idx, file_count, shard_count);
        if let Some(shard) = shards.get_mut(s_idx) {
            shard.unresolved.push(call.clone());
        }
    }
    (shards, overrides, proto_generated)
}

/// Splices fresh `partial_res` (from `calls::resolve_calls_only` on a body-patched workspace)
/// into `mmap`-ed `shards`, decoding ONLY dirty shards and leaving all clean shards zero-copy
/// `mmap`-backed. Returns `(slots, dirty_shards)`.
pub(crate) fn splice_resolution_into_shards(
    index: &Workspace,
    shards: Vec<MmapResShard>,
    dirty_files: &FxHashSet<FileId>,
    partial_res: ResolutionOutput,
) -> (Vec<ResShardSlot>, Vec<bool>) {
    let file_count = index.files.len();
    let num_shards = shards.len().max(1_usize);
    let mut dirty_shards = vec![false; num_shards];
    let mut dirty_paths: FxHashSet<&str> = FxHashSet::default();
    #[expect(
        clippy::iter_over_hash_type,
        reason = "only setting boolean shard flags and populating a path lookup set"
    )]
    for &fid in dirty_files {
        let s_idx = mmap_cache::shard_for_file(fid.idx(), file_count, num_shards);
        if let Some(flag) = dirty_shards.get_mut(s_idx) {
            *flag = true;
        }
        if let Some(file) = index.files.get(fid.idx()) {
            let _: bool = dirty_paths.insert(file.rel_path.as_str());
        }
    }

    // Partition fresh partial results by shard.
    let mut fresh_shards: Vec<ResolutionShard> = vec![ResolutionShard::default(); num_shards];
    for edge in partial_res.edges {
        if edge.dispatch == DispatchKind::Override || is_proto_generated_service_edge(index, &edge)
        {
            continue;
        }
        let file_idx = index
            .callables
            .get(edge.from.idx())
            .map_or(0_usize, |callable| callable.file_id.idx());
        let s_idx = mmap_cache::shard_for_file(file_idx, file_count, num_shards);
        if let Some(bucket) = fresh_shards.get_mut(s_idx) {
            bucket.edges.push(edge);
        }
    }
    for hit in partial_res.externals {
        let file_idx = index
            .callables
            .get(hit.from.idx())
            .map_or(0_usize, |callable| callable.file_id.idx());
        let s_idx = mmap_cache::shard_for_file(file_idx, file_count, num_shards);
        if let Some(bucket) = fresh_shards.get_mut(s_idx) {
            bucket.externals.push(hit);
        }
    }
    for call in partial_res.unresolved {
        let file_idx = index
            .files_by_path
            .get(call.file.as_str())
            .map_or(0_usize, |fid| fid.idx());
        let s_idx = mmap_cache::shard_for_file(file_idx, file_count, num_shards);
        if let Some(bucket) = fresh_shards.get_mut(s_idx) {
            bucket.unresolved.push(call);
        }
    }

    // Splice ONLY dirty shards in exact `FileId` order; keep all clean shards zero-copy `mmap`-ed!
    let mut slots = Vec::with_capacity(num_shards);
    for (s_idx, (mapped, fresh)) in shards.into_iter().zip(fresh_shards).enumerate() {
        if !dirty_shards.get(s_idx).copied().unwrap_or(false) {
            slots.push(ResShardSlot::Mapped(mapped));
            continue;
        }
        let mut shard = mapped.decode_to_shard();
        shard.edges = merge_by_file_order(
            mem::take(&mut shard.edges),
            fresh.edges,
            |edge| {
                index
                    .callables
                    .get(edge.from.idx())
                    .map_or(FileId(0), |callable| callable.file_id)
            },
            dirty_files,
        );
        shard.externals = merge_by_file_order(
            mem::take(&mut shard.externals),
            fresh.externals,
            |hit| {
                index
                    .callables
                    .get(hit.from.idx())
                    .map_or(FileId(0), |callable| callable.file_id)
            },
            dirty_files,
        );
        shard
            .unresolved
            .retain(|call| !dirty_paths.contains(call.file.as_str()));
        shard.unresolved.extend(fresh.unresolved);
        slots.push(ResShardSlot::Owned(shard));
    }

    (slots, dirty_shards)
}

/// Merges `old` (dropping items belonging to `dirty_files`) and `fresh` in ascending `FileId`
/// order, preserving exact intra-file item order.
fn merge_by_file_order<T, F>(
    old: Vec<T>,
    fresh: Vec<T>,
    file_of: F,
    dirty_files: &FxHashSet<FileId>,
) -> Vec<T>
where
    F: Fn(&T) -> FileId,
{
    let mut out = Vec::with_capacity(old.len().saturating_add(fresh.len()));
    let mut old_iter = old
        .into_iter()
        .filter(|item| !dirty_files.contains(&file_of(item)))
        .peekable();
    let mut fresh_iter = fresh.into_iter().peekable();
    loop {
        match (old_iter.peek(), fresh_iter.peek()) {
            (Some(old_item), Some(fresh_item)) => {
                if file_of(old_item) <= file_of(fresh_item) {
                    if let Some(item) = old_iter.next() {
                        out.push(item);
                    }
                } else if let Some(item) = fresh_iter.next() {
                    out.push(item);
                } else {
                    break;
                }
            }
            (Some(_), None) => {
                out.extend(old_iter);
                break;
            }
            (None, Some(_)) => {
                out.extend(fresh_iter);
                break;
            }
            (None, None) => break,
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Compact `types_dag.uhdg` encoding for `companion_types_dag`
// ---------------------------------------------------------------------------

/// Encodes a [`Dag`] (used for `companion_types_dag`) with a deduplicated string table.
fn encode_dag(dag: &Dag) -> Vec<u8> {
    let mut st = StringTableEncoder::new();
    let mut body = Vec::with_capacity(
        dag.nodes
            .len()
            .saturating_mul(24_usize)
            .saturating_add(dag.edges.len().saturating_mul(16_usize)),
    );
    write_var_usize(&mut body, dag.nodes.len());
    for node in &dag.nodes {
        let id = st.intern(&node.id);
        let name = st.intern(&node.name);
        let qname = st.intern(&node.qualified_name);
        let file = st.intern(&node.file);
        write_var_u32(&mut body, id);
        let kind_tag = match node.kind {
            DagNodeKind::Callable => 0_u8,
            DagNodeKind::RecursiveGroup => 1_u8,
            DagNodeKind::Declaration => 2_u8,
        };
        let flags =
            kind_tag | (u8::from(node.is_test) << 2_u32) | (u8::from(node.changed) << 3_u32);
        body.push(flags);
        write_var_u32(&mut body, name);
        write_var_u32(&mut body, qname);
        write_var_u32(&mut body, file);
        write_var_u32(&mut body, node.start_line);
        write_var_u32(&mut body, node.end_line);
        write_var_u32(&mut body, node.topo_layer);
        write_var_usize(&mut body, node.members.len());
        for member in &node.members {
            let m_sym = st.intern(member);
            write_var_u32(&mut body, m_sym);
        }
    }
    encode_dag_edge_list(&mut body, &mut st, &dag.edges);
    write_var_usize(&mut body, dag.external_boundaries.len());
    for boundary in &dag.external_boundaries {
        let id = st.intern(&boundary.id);
        let origin = st.intern(&boundary.origin);
        let target = st.intern(&boundary.target);
        write_var_u32(&mut body, id);
        body.push(external_kind_to_tag(boundary.kind));
        write_var_u32(&mut body, origin);
        write_var_u32(&mut body, target);
        write_var_u32(&mut body, boundary.topo_layer);
    }
    encode_dag_edge_list(&mut body, &mut st, &dag.intra_scc_edges);
    write_var_usize(&mut body, dag.unresolved_internal.len());
    for call in &dag.unresolved_internal {
        let file = st.intern(&call.file);
        let expr = st.intern(&call.expression);
        let reason = st.intern(&call.reason);
        write_var_u32(&mut body, file);
        write_var_u32(&mut body, call.line);
        write_var_u32(&mut body, expr);
        write_var_u32(&mut body, reason);
    }
    write_var_usize(&mut body, dag.stats.files_indexed);
    write_var_usize(&mut body, dag.stats.callables);
    write_var_usize(&mut body, dag.stats.edges);
    write_var_usize(&mut body, dag.stats.unresolved);

    let mut out = Vec::with_capacity(
        body.len()
            .saturating_add(st.strings.len().saturating_mul(24_usize)),
    );
    st.write_to(&mut out);
    out.extend_from_slice(&body);
    out
}

/// Encodes a slice of [`DagEdge`]s using string table `st`.
fn encode_dag_edge_list(buf: &mut Vec<u8>, st: &mut StringTableEncoder, edges: &[DagEdge]) {
    write_var_usize(buf, edges.len());
    for edge in edges {
        let from = st.intern(&edge.from);
        let to = st.intern(&edge.to);
        write_var_u32(buf, from);
        write_var_u32(buf, to);
        buf.push(dispatch_to_tag(edge.dispatch) | (possible_to_tag(edge.reason) << 4_u32));
        let opt_flags = u8::from(!edge.confidence.is_certain())
            | (u8::from(edge.from_member.is_some()) << 1_u32)
            | (u8::from(edge.to_member.is_some()) << 2_u32);
        buf.push(opt_flags);
        write_var_usize(buf, edge.call_lines.len());
        for &line in &edge.call_lines {
            write_var_u32(buf, line);
        }
        if let Some(member) = edge.from_member.as_deref() {
            let sym = st.intern(member);
            write_var_u32(buf, sym);
        }
        if let Some(member) = edge.to_member.as_deref() {
            let sym = st.intern(member);
            write_var_u32(buf, sym);
        }
    }
}

/// Decodes a slice of [`DagEdge`]s using string table `strings`.
fn decode_dag_edge_list(reader: &mut Reader<'_>, strings: &[String]) -> Option<Vec<DagEdge>> {
    let len = reader.read_var_usize()?;
    let mut out = Vec::with_capacity(len.min(0x0004_0000_usize));
    for _ in 0_usize..len {
        let from = strings
            .get(usize::try_from(reader.read_var_u32()?).ok()?)?
            .clone();
        let to = strings
            .get(usize::try_from(reader.read_var_u32()?).ok()?)?
            .clone();
        let packed = reader.read_u8()?;
        let dispatch = tag_to_dispatch(packed & 0x0f_u8)?;
        let reason = tag_to_possible(packed >> 4_u32)?;
        let opt_flags = reader.read_u8()?;
        let confidence = if (opt_flags & 0x01_u8) != 0_u8 {
            Confidence::Possible
        } else {
            Confidence::Certain
        };
        let lines_len = reader.read_var_usize()?;
        let mut call_lines = Vec::with_capacity(lines_len.min(64_usize));
        for _ in 0_usize..lines_len {
            call_lines.push(reader.read_var_u32()?);
        }
        let from_member = if (opt_flags & 0x02_u8) != 0_u8 {
            Some(
                strings
                    .get(usize::try_from(reader.read_var_u32()?).ok()?)?
                    .clone(),
            )
        } else {
            None
        };
        let to_member = if (opt_flags & 0x04_u8) != 0_u8 {
            Some(
                strings
                    .get(usize::try_from(reader.read_var_u32()?).ok()?)?
                    .clone(),
            )
        } else {
            None
        };
        out.push(DagEdge {
            from,
            to,
            dispatch,
            call_lines,
            confidence,
            reason,
            from_member,
            to_member,
        });
    }
    Some(out)
}

/// Decodes a [`Dag`] produced by [`encode_dag`].
#[expect(
    clippy::too_many_lines,
    clippy::cognitive_complexity,
    reason = "sequentially decodes all Dag sections (nodes, edges, boundaries, intra-SCC, unresolved, stats)"
)]
fn decode_dag(bytes: &[u8]) -> Option<Dag> {
    let mut reader = Reader::new(bytes);
    let strings = read_string_table(&mut reader)?;

    let nodes_len = reader.read_var_usize()?;
    let mut nodes = Vec::with_capacity(nodes_len.min(0x0004_0000_usize));
    for _ in 0_usize..nodes_len {
        let id = strings
            .get(usize::try_from(reader.read_var_u32()?).ok()?)?
            .clone();
        let flags = reader.read_u8()?;
        let kind = match flags & 0x03_u8 {
            0_u8 => DagNodeKind::Callable,
            1_u8 => DagNodeKind::RecursiveGroup,
            2_u8 => DagNodeKind::Declaration,
            _ => return None,
        };
        let is_test = (flags & 0x04_u8) != 0_u8;
        let changed = (flags & 0x08_u8) != 0_u8;
        let name = strings
            .get(usize::try_from(reader.read_var_u32()?).ok()?)?
            .clone();
        let qualified_name = strings
            .get(usize::try_from(reader.read_var_u32()?).ok()?)?
            .clone();
        let file = strings
            .get(usize::try_from(reader.read_var_u32()?).ok()?)?
            .clone();
        let start_line = reader.read_var_u32()?;
        let end_line = reader.read_var_u32()?;
        let topo_layer = reader.read_var_u32()?;
        let m_len = reader.read_var_usize()?;
        let mut members = Vec::with_capacity(m_len.min(64_usize));
        for _ in 0_usize..m_len {
            members.push(
                strings
                    .get(usize::try_from(reader.read_var_u32()?).ok()?)?
                    .clone(),
            );
        }
        nodes.push(DagNode {
            id,
            kind,
            name,
            qualified_name,
            file,
            start_line,
            end_line,
            topo_layer,
            is_test,
            changed,
            members,
        });
    }
    let edges = decode_dag_edge_list(&mut reader, &strings)?;
    let ext_len = reader.read_var_usize()?;
    let mut external_boundaries = Vec::with_capacity(ext_len.min(0x0001_0000_usize));
    for _ in 0_usize..ext_len {
        let id = strings
            .get(usize::try_from(reader.read_var_u32()?).ok()?)?
            .clone();
        let kind = tag_to_external_kind(reader.read_u8()?)?;
        let origin = strings
            .get(usize::try_from(reader.read_var_u32()?).ok()?)?
            .clone();
        let target = strings
            .get(usize::try_from(reader.read_var_u32()?).ok()?)?
            .clone();
        let topo_layer = reader.read_var_u32()?;
        external_boundaries.push(ExternalBoundary {
            id,
            kind,
            origin,
            target,
            topo_layer,
        });
    }
    let intra_scc_edges = decode_dag_edge_list(&mut reader, &strings)?;
    let unres_len = reader.read_var_usize()?;
    let mut unresolved_internal = Vec::with_capacity(unres_len.min(0x0001_0000_usize));
    for _ in 0_usize..unres_len {
        let file = strings
            .get(usize::try_from(reader.read_var_u32()?).ok()?)?
            .clone();
        let line = reader.read_var_u32()?;
        let expression = strings
            .get(usize::try_from(reader.read_var_u32()?).ok()?)?
            .clone();
        let reason = strings
            .get(usize::try_from(reader.read_var_u32()?).ok()?)?
            .clone();
        unresolved_internal.push(UnresolvedCall {
            file,
            line,
            expression,
            reason,
        });
    }
    let stats = DagStats {
        files_indexed: reader.read_var_usize()?,
        callables: reader.read_var_usize()?,
        edges: reader.read_var_usize()?,
        unresolved: reader.read_var_usize()?,
    };
    if reader.remaining() != 0_usize {
        return None;
    }
    Some(Dag {
        nodes,
        edges,
        external_boundaries,
        intra_scc_edges,
        unresolved_internal,
        stats,
        companion_types_dag: None,
    })
}

/// Saves `types_dag` to `<repo_dir>/types_dag.uhdg`.
pub(crate) fn save_types_dag(repo_dir: &Path, types_dag: &Dag) {
    let encoded = encode_dag(types_dag);
    save_checked_blob(repo_dir, "types_dag.uhdg", TYPES_DAG_MAGIC, &encoded);
}

/// Saves `types_dag` and updated `manifest` for a `--layer types` incremental run.
pub(crate) fn save_types_only_incremental(
    config: &ParseCacheConfig,
    root: &Path,
    manifest: &CacheManifest,
    types_dag: &Dag,
) {
    let repo_dir = repo_cache_dir(&config.dir, root);
    if fs::create_dir_all(&repo_dir).is_err() {
        return;
    }
    thread::scope(|scope| {
        let repo_ref = &repo_dir;
        let _h_m = scope.spawn(move || save_manifest(repo_ref, manifest));
        let _h_t = scope.spawn(move || save_types_dag(repo_ref, types_dag));
    });
}

/// Returns the current Unix timestamp in seconds for updating `CacheManifest::written_unix_secs`.
pub(crate) fn current_unix_secs() -> u64 {
    now_unix_secs()
}

/// Loads `types_dag` from `<repo_dir>/types_dag.uhdg`.
pub(crate) fn load_types_dag(repo_dir: &Path) -> Option<Dag> {
    let body = load_checked_blob(&repo_dir.join("types_dag.uhdg"), TYPES_DAG_MAGIC)?;
    decode_dag(&body)
}

// ---------------------------------------------------------------------------
// Sharded symbol-table global tables encoding (`symtab_tables.uhdm` payload)
// ---------------------------------------------------------------------------

/// Encodes one [`IndexedBinding`] (global bindings only).
fn encode_indexed_binding(buf: &mut Vec<u8>, binding: &IndexedBinding) {
    write_var_u32(buf, binding.file_id.0);
    write_str(buf, &binding.name);
    encode_binding_source(buf, &binding.source);
    encode_span(buf, binding.scope_span);
    encode_span(buf, binding.span);
    encode_opt_possible_reason(buf, binding.possible);
    match binding.extra.as_deref() {
        None => buf.push(0_u8),
        Some(extra) => {
            buf.push(1_u8);
            write_vec(buf, &extra.exclusive_with, |out, span| {
                encode_span(out, *span);
            });
            write_vec_string(buf, &extra.bounds);
        }
    }
}

/// Decodes one [`IndexedBinding`] (assigning dense `idx`).
fn decode_indexed_binding(reader: &mut Reader<'_>, idx: usize) -> Option<IndexedBinding> {
    let file_id = FileId(reader.read_var_u32()?);
    let name = reader.read_string()?;
    let source = decode_binding_source(reader, 0_usize)?;
    let scope_span = decode_span(reader)?;
    let span = decode_span(reader)?;
    let possible = decode_opt_possible_reason(reader)?;
    let extra = match reader.read_u8()? {
        0_u8 => None,
        1_u8 => {
            let exclusive_with = read_vec(reader, decode_span)?;
            let bounds = read_vec_string(reader)?;
            Some(Box::new(IndexedBindingExtra {
                exclusive_with,
                bounds,
            }))
        }
        _ => return None,
    };
    Some(IndexedBinding {
        idx: u32::try_from(idx).unwrap_or(u32::MAX),
        file_id,
        enclosing_callable: None,
        name,
        source,
        scope_span,
        span,
        possible,
        extra,
    })
}

/// Encodes one global-binding [`IndexedCall`] (`enclosing_callable.is_none()`).
fn encode_indexed_call(buf: &mut Vec<u8>, call: &IndexedCall) {
    write_var_u32(buf, call.file_id.0);
    write_opt_string(buf, call.qualifier.as_deref());
    write_str(buf, &call.callee);
    let flags = u8::from(call.is_property_access)
        | (u8::from(call.qualifier_is_path) << 1_u32)
        | (u8::from(call.non_virtual) << 2_u32)
        | (u8::from(call.constructs_this_class) << 3_u32)
        | (u8::from(call.function_reference) << 4_u32);
    buf.push(flags);
    write_opt_u32(buf, call.arg_count);
    encode_span(buf, call.span);
    match call.extra.as_deref() {
        None => buf.push(0_u8),
        Some(extra) => {
            buf.push(1_u8);
            write_vec_string(buf, &extra.type_args);
            write_vec_string(buf, &extra.callback_args);
            match &extra.arg_labels {
                None => buf.push(0_u8),
                Some(labels) => {
                    buf.push(1_u8);
                    write_vec_opt_string(buf, labels);
                }
            }
            write_vec_opt_string(buf, &extra.arg_types);
            write_vec_string(buf, &extra.outer_receivers);
            match &extra.contextual_arg {
                None => buf.push(0_u8),
                Some(ctx) => {
                    buf.push(1_u8);
                    encode_span(buf, ctx.call_span);
                    write_var_u32(buf, ctx.arg_index);
                    write_bool(buf, ctx.unwrap_element);
                }
            }
        }
    }
}

/// Decodes one global-binding [`IndexedCall`].
fn decode_indexed_call(reader: &mut Reader<'_>) -> Option<IndexedCall> {
    let file_id = FileId(reader.read_var_u32()?);
    let qualifier = read_opt_string(reader)?;
    let callee = reader.read_string()?;
    let flags = reader.read_u8()?;
    let arg_count = read_opt_u32(reader)?;
    let span = decode_span(reader)?;
    let extra = match reader.read_u8()? {
        0_u8 => None,
        1_u8 => {
            let type_args = read_vec_string(reader)?;
            let callback_args = read_vec_string(reader)?;
            let arg_labels = match reader.read_u8()? {
                0_u8 => None,
                1_u8 => Some(read_vec_opt_string(reader)?),
                _ => return None,
            };
            let arg_types = read_vec_opt_string(reader)?;
            let outer_receivers = read_vec_string(reader)?;
            let contextual_arg = match reader.read_u8()? {
                0_u8 => None,
                1_u8 => {
                    let call_span = decode_span(reader)?;
                    let arg_index = reader.read_var_u32()?;
                    let unwrap_element = reader.read_bool()?;
                    Some(ContextualArg {
                        call_span,
                        arg_index,
                        unwrap_element,
                    })
                }
                _ => return None,
            };
            Some(Box::new(IndexedCallExtra {
                type_args,
                callback_args,
                arg_labels,
                arg_types,
                outer_receivers,
                contextual_arg,
            }))
        }
        _ => return None,
    };
    Some(IndexedCall {
        file_id,
        enclosing_callable: None,
        qualifier,
        callee,
        is_property_access: (flags & 0x01_u8) != 0_u8,
        arg_count,
        qualifier_is_path: (flags & 0x02_u8) != 0_u8,
        non_virtual: (flags & 0x04_u8) != 0_u8,
        constructs_this_class: (flags & 0x08_u8) != 0_u8,
        function_reference: (flags & 0x10_u8) != 0_u8,
        span,
        extra,
    })
}

/// Encodes the global tables payload for `symtab_tables.uhdm` (global bindings/calls and
/// precomputed workspace maps; the `StringInterner` is stored as flat POD sections).
#[expect(
    clippy::too_many_lines,
    clippy::cognitive_complexity,
    clippy::iter_over_hash_type,
    reason = "serializes all precomputed Workspace resolution maps into one binary blob"
)]
fn encode_symtab_tables(index: &Workspace) -> Vec<u8> {
    let mut buf = Vec::with_capacity(1024_usize * 1024_usize);
    encode_workspace_meta(&mut buf, &index.meta);

    // Global bindings only (`enclosing_callable.is_none()`).
    let globals: Vec<&IndexedBinding> = index
        .bindings
        .iter()
        .filter(|binding| binding.enclosing_callable.is_none())
        .collect();
    write_var_usize(&mut buf, globals.len());
    for binding in globals {
        encode_indexed_binding(&mut buf, binding);
    }

    // Global-binding initializer calls only (`enclosing_callable.is_none()`).
    let global_calls: Vec<&IndexedCall> = index
        .calls
        .iter()
        .filter(|call| call.enclosing_callable.is_none())
        .collect();
    write_var_usize(&mut buf, global_calls.len());
    for call in global_calls {
        encode_indexed_call(&mut buf, call);
    }

    // Precomputed resolution tables.
    write_var_usize(&mut buf, index.type_methods.len());
    for (&(tid, sym), cids) in &index.type_methods {
        write_var_u32(&mut buf, tid.0);
        write_var_u32(&mut buf, sym.0);
        write_var_usize(&mut buf, cids.len());
        for &cid in cids {
            write_var_u32(&mut buf, cid.0);
        }
    }

    write_var_usize(&mut buf, index.methods_of_type.len());
    for syms in &index.methods_of_type {
        write_var_usize(&mut buf, syms.len());
        for &sym in syms {
            write_var_u32(&mut buf, sym.0);
        }
    }

    write_var_usize(&mut buf, index.interface_impl_ids.len());
    for (&iface, impls) in &index.interface_impl_ids {
        write_var_u32(&mut buf, iface.0);
        write_var_usize(&mut buf, impls.len());
        for &tid in impls {
            write_var_u32(&mut buf, tid.0);
        }
    }

    write_var_usize(&mut buf, index.possible_impls.len());
    for (&(iface, impl_id), &reason) in &index.possible_impls {
        write_var_u32(&mut buf, iface.0);
        write_var_u32(&mut buf, impl_id.0);
        buf.push(possible_to_tag(Some(reason)));
    }

    write_var_usize(&mut buf, index.structural_method_owners.len());
    for (name, tids) in &index.structural_method_owners {
        write_str(&mut buf, name);
        write_var_usize(&mut buf, tids.len());
        for &tid in tids {
            write_var_u32(&mut buf, tid.0);
        }
    }

    write_var_usize(&mut buf, index.foreign_impls.len());
    for ((tid, name), cids) in &index.foreign_impls {
        write_var_u32(&mut buf, tid.0);
        write_str(&mut buf, name);
        write_var_usize(&mut buf, cids.len());
        for &cid in cids {
            write_var_u32(&mut buf, cid.0);
        }
    }

    write_var_usize(&mut buf, index.unconstrained_blanket_traits.len());
    for &tid in &index.unconstrained_blanket_traits {
        write_var_u32(&mut buf, tid.0);
    }

    write_var_usize(&mut buf, index.stdlib_blanket_traits.len());
    for (bound, tids) in &index.stdlib_blanket_traits {
        write_str(&mut buf, bound);
        write_var_usize(&mut buf, tids.len());
        for &tid in tids {
            write_var_u32(&mut buf, tid.0);
        }
    }

    write_var_usize(&mut buf, index.subtypes.len());
    for (&base, subs) in &index.subtypes {
        write_var_u32(&mut buf, base.0);
        write_var_usize(&mut buf, subs.len());
        for &sub in subs {
            write_var_u32(&mut buf, sub.0);
        }
    }

    write_var_usize(&mut buf, index.type_bases.len());
    for bases in &index.type_bases {
        write_var_usize(&mut buf, bases.len());
        for entry in bases {
            match entry {
                TypeBaseEntry::Workspace(tids) => {
                    buf.push(0_u8);
                    write_var_usize(&mut buf, tids.len());
                    for &tid in tids {
                        write_var_u32(&mut buf, tid.0);
                    }
                }
                TypeBaseEntry::ExternalEmbed {
                    import_path,
                    type_name,
                } => {
                    buf.push(1_u8);
                    write_str(&mut buf, import_path);
                    write_str(&mut buf, type_name);
                }
            }
        }
    }

    write_var_usize(&mut buf, index.source_roots.len());
    for root in &index.source_roots {
        write_str(&mut buf, root);
    }

    write_var_usize(&mut buf, index.generated_types.len());
    for ((lang, module, name), tids) in &index.generated_types {
        write_str(&mut buf, lang);
        write_opt_string(&mut buf, module.as_deref());
        write_str(&mut buf, name);
        write_var_usize(&mut buf, tids.len());
        for &tid in tids {
            write_var_u32(&mut buf, tid.0);
        }
    }
    write_var_usize(&mut buf, index.generated_languages.len());
    for lang in &index.generated_languages {
        write_str(&mut buf, lang);
    }
    write_var_usize(&mut buf, index.generated_rpcs.len());
    for ((tid, lang, method), cids) in &index.generated_rpcs {
        write_var_u32(&mut buf, tid.0);
        write_str(&mut buf, lang);
        write_str(&mut buf, method);
        write_var_usize(&mut buf, cids.len());
        for &cid in cids {
            write_var_u32(&mut buf, cid.0);
        }
    }

    write_var_usize(&mut buf, index.dispatch_evidence.len());
    for &(iface, impl_id) in &index.dispatch_evidence {
        write_var_u32(&mut buf, iface.0);
        write_var_u32(&mut buf, impl_id.0);
    }

    write_var_usize(&mut buf, index.mod_parents.len());
    for parents in &index.mod_parents {
        write_var_usize(&mut buf, parents.len());
        for &(fid, idx) in parents {
            write_var_u32(&mut buf, fid.0);
            write_var_usize(&mut buf, idx);
        }
    }

    write_var_usize(&mut buf, index.workspace_trait_methods.len());
    for &sym in &index.workspace_trait_methods {
        write_var_u32(&mut buf, sym.0);
    }
    write_var_usize(&mut buf, index.external_extension_methods.len());
    for &sym in &index.external_extension_methods {
        write_var_u32(&mut buf, sym.0);
    }
    write_bool(&mut buf, index.has_generic_types);
    write_var_usize(&mut buf, index.constrained_type_param_names.len());
    for name in &index.constrained_type_param_names {
        write_str(&mut buf, name);
    }
    write_var_usize(&mut buf, index.default_method_names.len());
    for &sym in &index.default_method_names {
        write_var_u32(&mut buf, sym.0);
    }
    write_var_usize(&mut buf, index.impl_default_interfaces.len());
    for ifaces in &index.impl_default_interfaces {
        write_var_usize(&mut buf, ifaces.len());
        for &tid in ifaces {
            write_var_u32(&mut buf, tid.0);
        }
    }
    write_bool(&mut buf, index.has_slash_types());
    buf
}

/// Decodes the `symtab_tables.uhdm` tables blob and combines with the flat [`StringInterner`]
/// and sharded `(files, callables, types)` into [`CachedSymtabParts`].
#[expect(
    clippy::too_many_lines,
    clippy::cognitive_complexity,
    clippy::similar_names,
    reason = "deserializes all precomputed Workspace resolution maps from one binary blob"
)]
fn decode_symtab_tables(
    bytes: &[u8],
    interner: StringInterner,
    files: Vec<IndexedFile>,
    callables: Vec<IndexedCallable>,
    types: Vec<IndexedType>,
) -> Option<CachedSymtabParts> {
    let mut reader = Reader::new(bytes);
    let meta = decode_workspace_meta(&mut reader)?;

    let bindings_len = reader.read_var_usize()?;
    let mut bindings = Vec::with_capacity(bindings_len.min(0x0001_0000_usize));
    for idx in 0_usize..bindings_len {
        bindings.push(decode_indexed_binding(&mut reader, idx)?);
    }

    let calls_len = reader.read_var_usize()?;
    let mut calls = Vec::with_capacity(calls_len.min(0x0001_0000_usize));
    for _ in 0_usize..calls_len {
        calls.push(decode_indexed_call(&mut reader)?);
    }

    let tm_len = reader.read_var_usize()?;
    let mut type_methods = FxHashMap::with_capacity_and_hasher(
        tm_len.min(0x0004_0000_usize),
        FxBuildHasher::default(),
    );
    for _ in 0_usize..tm_len {
        let tid = TypeId(reader.read_var_u32()?);
        let sym = SymId(reader.read_var_u32()?);
        let n = reader.read_var_usize()?;
        let mut cids = Vec::with_capacity(n.min(64_usize));
        for _ in 0_usize..n {
            cids.push(CallableId(reader.read_var_u32()?));
        }
        drop(type_methods.insert((tid, sym), cids));
    }

    let mot_len = reader.read_var_usize()?;
    let mut methods_of_type = Vec::with_capacity(mot_len.min(0x0004_0000_usize));
    for _ in 0_usize..mot_len {
        let n = reader.read_var_usize()?;
        let mut syms = Vec::with_capacity(n.min(64_usize));
        for _ in 0_usize..n {
            syms.push(SymId(reader.read_var_u32()?));
        }
        methods_of_type.push(syms);
    }

    let ii_len = reader.read_var_usize()?;
    let mut interface_impl_ids = FxHashMap::with_capacity_and_hasher(
        ii_len.min(0x0001_0000_usize),
        FxBuildHasher::default(),
    );
    for _ in 0_usize..ii_len {
        let iface = TypeId(reader.read_var_u32()?);
        let n = reader.read_var_usize()?;
        let mut impls = Vec::with_capacity(n.min(256_usize));
        for _ in 0_usize..n {
            impls.push(TypeId(reader.read_var_u32()?));
        }
        drop(interface_impl_ids.insert(iface, impls));
    }

    let pi_len = reader.read_var_usize()?;
    let mut possible_impls = FxHashMap::with_capacity_and_hasher(
        pi_len.min(0x0001_0000_usize),
        FxBuildHasher::default(),
    );
    for _ in 0_usize..pi_len {
        let iface = TypeId(reader.read_var_u32()?);
        let impl_id = TypeId(reader.read_var_u32()?);
        let reason = tag_to_possible(reader.read_u8()?)??;
        let _: Option<PossibleReason> = possible_impls.insert((iface, impl_id), reason);
    }

    let smo_len = reader.read_var_usize()?;
    let mut structural_method_owners = FxHashMap::with_capacity_and_hasher(
        smo_len.min(MAX_PREALLOC_ITEMS),
        FxBuildHasher::default(),
    );
    for _ in 0_usize..smo_len {
        let name = reader.read_string()?;
        let n = reader.read_var_usize()?;
        let mut tids = Vec::with_capacity(n.min(256_usize));
        for _ in 0_usize..n {
            tids.push(TypeId(reader.read_var_u32()?));
        }
        drop(structural_method_owners.insert(name, tids));
    }

    let fi_len = reader.read_var_usize()?;
    let mut foreign_impls = FxHashMap::with_capacity_and_hasher(
        fi_len.min(MAX_PREALLOC_ITEMS),
        FxBuildHasher::default(),
    );
    for _ in 0_usize..fi_len {
        let tid = TypeId(reader.read_var_u32()?);
        let name = reader.read_string()?;
        let n = reader.read_var_usize()?;
        let mut cids = Vec::with_capacity(n.min(64_usize));
        for _ in 0_usize..n {
            cids.push(CallableId(reader.read_var_u32()?));
        }
        drop(foreign_impls.insert((tid, name), cids));
    }

    let ubt_len = reader.read_var_usize()?;
    let mut unconstrained_blanket_traits = FxHashSet::default();
    for _ in 0_usize..ubt_len {
        let _: bool = unconstrained_blanket_traits.insert(TypeId(reader.read_var_u32()?));
    }

    let sbt_len = reader.read_var_usize()?;
    let mut stdlib_blanket_traits = FxHashMap::default();
    for _ in 0_usize..sbt_len {
        let bound = reader.read_string()?;
        let n = reader.read_var_usize()?;
        let mut tids = Vec::with_capacity(n.min(64_usize));
        for _ in 0_usize..n {
            tids.push(TypeId(reader.read_var_u32()?));
        }
        drop(stdlib_blanket_traits.insert(bound, tids));
    }

    let sub_len = reader.read_var_usize()?;
    let mut subtypes = FxHashMap::with_capacity_and_hasher(
        sub_len.min(0x0001_0000_usize),
        FxBuildHasher::default(),
    );
    for _ in 0_usize..sub_len {
        let base = TypeId(reader.read_var_u32()?);
        let n = reader.read_var_usize()?;
        let mut subs = Vec::with_capacity(n.min(256_usize));
        for _ in 0_usize..n {
            subs.push(TypeId(reader.read_var_u32()?));
        }
        drop(subtypes.insert(base, subs));
    }

    let tb_len = reader.read_var_usize()?;
    let mut type_bases = Vec::with_capacity(tb_len.min(0x0004_0000_usize));
    for _ in 0_usize..tb_len {
        let n = reader.read_var_usize()?;
        let mut bases = Vec::with_capacity(n.min(16_usize));
        for _ in 0_usize..n {
            match reader.read_u8()? {
                0_u8 => {
                    let count = reader.read_var_usize()?;
                    let mut tids = Vec::with_capacity(count.min(16_usize));
                    for _ in 0_usize..count {
                        tids.push(TypeId(reader.read_var_u32()?));
                    }
                    bases.push(TypeBaseEntry::Workspace(tids));
                }
                1_u8 => {
                    let import_path = reader.read_string()?;
                    let type_name = reader.read_string()?;
                    bases.push(TypeBaseEntry::ExternalEmbed {
                        import_path,
                        type_name,
                    });
                }
                _ => return None,
            }
        }
        type_bases.push(bases);
    }

    let sr_len = reader.read_var_usize()?;
    let mut source_roots = BTreeSet::new();
    for _ in 0_usize..sr_len {
        let _: bool = source_roots.insert(reader.read_string()?);
    }

    let gt_len = reader.read_var_usize()?;
    let mut generated_types = FxHashMap::default();
    for _ in 0_usize..gt_len {
        let lang = reader.read_string()?;
        let module = read_opt_string(&mut reader)?;
        let name = reader.read_string()?;
        let n = reader.read_var_usize()?;
        let mut tids = Vec::with_capacity(n.min(16_usize));
        for _ in 0_usize..n {
            tids.push(TypeId(reader.read_var_u32()?));
        }
        drop(generated_types.insert((lang, module, name), tids));
    }
    let gl_len = reader.read_var_usize()?;
    let mut generated_languages = FxHashSet::default();
    for _ in 0_usize..gl_len {
        let _: bool = generated_languages.insert(reader.read_string()?);
    }
    let gr_len = reader.read_var_usize()?;
    let mut generated_rpcs = FxHashMap::default();
    for _ in 0_usize..gr_len {
        let tid = TypeId(reader.read_var_u32()?);
        let lang = reader.read_string()?;
        let method = reader.read_string()?;
        let n = reader.read_var_usize()?;
        let mut cids = Vec::with_capacity(n.min(16_usize));
        for _ in 0_usize..n {
            cids.push(CallableId(reader.read_var_u32()?));
        }
        drop(generated_rpcs.insert((tid, lang, method), cids));
    }

    let de_len = reader.read_var_usize()?;
    let mut dispatch_evidence = FxHashSet::default();
    for _ in 0_usize..de_len {
        let iface = TypeId(reader.read_var_u32()?);
        let impl_id = TypeId(reader.read_var_u32()?);
        let _: bool = dispatch_evidence.insert((iface, impl_id));
    }

    let mp_len = reader.read_var_usize()?;
    let mut mod_parents = Vec::with_capacity(mp_len.min(0x0001_0000_usize));
    for _ in 0_usize..mp_len {
        let n = reader.read_var_usize()?;
        let mut parents = Vec::with_capacity(n.min(8_usize));
        for _ in 0_usize..n {
            let fid = FileId(reader.read_var_u32()?);
            let idx = reader.read_var_usize()?;
            parents.push((fid, idx));
        }
        mod_parents.push(parents);
    }

    let wtm_len = reader.read_var_usize()?;
    let mut workspace_trait_methods = FxHashSet::default();
    for _ in 0_usize..wtm_len {
        let _: bool = workspace_trait_methods.insert(SymId(reader.read_var_u32()?));
    }
    let eem_len = reader.read_var_usize()?;
    let mut external_extension_methods = FxHashSet::default();
    for _ in 0_usize..eem_len {
        let _: bool = external_extension_methods.insert(SymId(reader.read_var_u32()?));
    }
    let has_generic_types = reader.read_bool()?;
    let ctp_len = reader.read_var_usize()?;
    let mut constrained_type_param_names = FxHashSet::default();
    for _ in 0_usize..ctp_len {
        let _: bool = constrained_type_param_names.insert(reader.read_string()?);
    }
    let dmn_len = reader.read_var_usize()?;
    let mut default_method_names = FxHashSet::default();
    for _ in 0_usize..dmn_len {
        let _: bool = default_method_names.insert(SymId(reader.read_var_u32()?));
    }
    let idi_len = reader.read_var_usize()?;
    let mut impl_default_interfaces = Vec::with_capacity(idi_len.min(0x0004_0000_usize));
    for _ in 0_usize..idi_len {
        let n = reader.read_var_usize()?;
        let mut ifaces = Vec::with_capacity(n.min(16_usize));
        for _ in 0_usize..n {
            ifaces.push(TypeId(reader.read_var_u32()?));
        }
        impl_default_interfaces.push(ifaces);
    }
    let has_slash_types = reader.read_bool()?;
    if reader.remaining() != 0_usize {
        return None;
    }

    Some(CachedSymtabParts {
        files,
        callables,
        types,
        bindings,
        calls,
        meta,
        interner,
        type_methods,
        methods_of_type,
        interface_impl_ids,
        possible_impls,
        structural_method_owners,
        foreign_impls,
        unconstrained_blanket_traits,
        stdlib_blanket_traits,
        subtypes,
        type_bases,
        source_roots,
        generated_types,
        generated_languages,
        generated_rpcs,
        dispatch_evidence,
        mod_parents,
        workspace_trait_methods,
        external_extension_methods,
        has_generic_types,
        constrained_type_param_names,
        default_method_names,
        impl_default_interfaces,
        has_slash_types,
    })
}

// ---------------------------------------------------------------------------
// High-level Resolved Graph + Symbol Table Cache Save / Load APIs
// ---------------------------------------------------------------------------

/// Removes stale `.uhdm` shards at indices `>= num_shards` and any legacy `.uhdg` shard files.
fn cleanup_stale_graph_shards(repo_dir: &Path, num_shards: usize) {
    for idx in num_shards..MAX_GRAPH_SHARDS {
        drop(fs::remove_file(mmap_cache::symtab_shard_path(
            repo_dir, idx,
        )));
        drop(fs::remove_file(mmap_cache::res_shard_path(repo_dir, idx)));
    }
    for idx in 0_usize..8_usize {
        drop(fs::remove_file(
            repo_dir.join(format!("symtab_{idx:02}.uhdg")),
        ));
        drop(fs::remove_file(repo_dir.join(format!("res_{idx:02}.uhdg"))));
    }
    drop(fs::remove_file(repo_dir.join("symtab_tables.uhdg")));
    drop(fs::remove_file(repo_dir.join("res_overrides.uhdg")));
}

/// Saves the complete sharded `.uhdm` resolved-graph and symbol-table cache in parallel after a
/// full build, auto-scaling shard count to ~16-32 MiB per shard.
pub(crate) fn save_full_resolved_cache(
    config: &ParseCacheConfig,
    root: &Path,
    manifest: &CacheManifest,
    index: &Workspace,
    resolution: Option<&ResolutionOutput>,
    types_dag: Option<&Dag>,
) {
    let repo_dir = repo_cache_dir(&config.dir, root);
    if fs::create_dir_all(&repo_dir).is_err() {
        return;
    }
    let file_count = index.files.len();
    let num_shards = mmap_cache::compute_num_shards(index);
    let res_parts = resolution.map(|res| partition_resolution(index, res, num_shards));

    thread::scope(|scope| {
        let repo_ref = &repo_dir;
        let _h_manifest = scope.spawn(move || save_manifest(repo_ref, manifest));
        let _h_scc = scope.spawn(move || save_scc_core(repo_ref, index));
        let _h_cleanup = scope.spawn(move || cleanup_stale_graph_shards(repo_ref, num_shards));
        let _h_tables = scope.spawn(move || {
            let encoded = encode_symtab_tables(index);
            drop(mmap_cache::save_symtab_tables_mmap(
                &mmap_cache::symtab_tables_path(repo_ref),
                num_shards,
                file_count,
                &index.interner,
                &encoded,
            ));
        });
        if let Some(td) = types_dag {
            let _h_td = scope.spawn(move || save_types_dag(repo_ref, td));
        }
        for s_idx in 0_usize..num_shards {
            let range = mmap_cache::shard_file_range(s_idx, file_count, num_shards);
            let _h_sym = scope.spawn(move || {
                drop(mmap_cache::save_symtab_shard_mmap(
                    &mmap_cache::symtab_shard_path(repo_ref, s_idx),
                    index,
                    s_idx,
                    num_shards,
                    range,
                ));
            });
        }
        if let Some((res_shards, overrides, proto_generated)) = &res_parts {
            let _h_over = scope.spawn(move || {
                drop(mmap_cache::save_res_overrides_mmap(
                    &mmap_cache::res_overrides_path(repo_ref),
                    num_shards,
                    file_count,
                    overrides,
                    proto_generated,
                ));
            });
            for (s_idx, shard) in res_shards.iter().enumerate() {
                let range = mmap_cache::shard_file_range(s_idx, file_count, num_shards);
                let _h_res = scope.spawn(move || {
                    drop(mmap_cache::save_res_shard_mmap(
                        &mmap_cache::res_shard_path(repo_ref, s_idx),
                        s_idx,
                        num_shards,
                        range,
                        shard,
                    ));
                });
            }
        }
    });
}

/// Saves ONLY the dirty `.uhdm` shards and updated metadata after a body-only incremental run.
#[expect(
    clippy::too_many_arguments,
    reason = "incremental dirty-shard saver receives manifest, workspace, dirty shards, and optional types_dag"
)]
pub(crate) fn save_incremental_resolved_cache(
    config: &ParseCacheConfig,
    root: &Path,
    manifest: &CacheManifest,
    index: &Workspace,
    num_shards: usize,
    dirty_res_shards: &[(usize, ResolutionShard)],
    updated_overrides: Option<(&[ResolvedEdge], &[ResolvedEdge])>,
    dirty_shards: &[bool],
    types_dag: Option<&Dag>,
) {
    let repo_dir = repo_cache_dir(&config.dir, root);
    if fs::create_dir_all(&repo_dir).is_err() {
        return;
    }
    let file_count = index.files.len();
    thread::scope(|scope| {
        let repo_ref = &repo_dir;
        let _h_manifest = scope.spawn(move || save_manifest(repo_ref, manifest));
        let _h_scc = scope.spawn(move || save_scc_core(repo_ref, index));
        if let Some((overrides, proto_generated)) = updated_overrides {
            let _h_over = scope.spawn(move || {
                drop(mmap_cache::save_res_overrides_mmap(
                    &mmap_cache::res_overrides_path(repo_ref),
                    num_shards,
                    file_count,
                    overrides,
                    proto_generated,
                ));
            });
        }
        if let Some(td) = types_dag {
            let _h_td = scope.spawn(move || save_types_dag(repo_ref, td));
        }
        for s_idx in 0_usize..num_shards {
            if !dirty_shards.get(s_idx).copied().unwrap_or(false) {
                continue;
            }
            let range = mmap_cache::shard_file_range(s_idx, file_count, num_shards);
            let _h_sym = scope.spawn(move || {
                drop(mmap_cache::save_symtab_shard_mmap(
                    &mmap_cache::symtab_shard_path(repo_ref, s_idx),
                    index,
                    s_idx,
                    num_shards,
                    range,
                ));
            });
        }
        for (s_idx, shard) in dirty_res_shards {
            let idx = *s_idx;
            let range = mmap_cache::shard_file_range(idx, file_count, num_shards);
            let _h_res = scope.spawn(move || {
                drop(mmap_cache::save_res_shard_mmap(
                    &mmap_cache::res_shard_path(repo_ref, idx),
                    idx,
                    num_shards,
                    range,
                    shard,
                ));
            });
        }
    });
}

/// Loaded state for a 0-changed cached run.
pub(crate) struct ZeroChangedCache {
    /// Minimal `Workspace` sufficient for `scc::with_condensed_dag`.
    pub minimal_ws: Workspace,
    /// Full `ResolutionOutput` (before boundary filtering).
    pub resolution: ResolutionOutput,
    /// Cached `companion_types_dag`, if requested and present.
    pub types_dag: Option<Dag>,
}

/// Loads `scc_core`, `res_00..NN.uhdm` + `res_overrides.uhdm`, and optionally `types_dag` in
/// parallel for a 0-changed run.
pub(crate) fn load_zero_changed_cache(
    config: &ParseCacheConfig,
    root: &Path,
    need_calls: bool,
    need_types: bool,
) -> Option<ZeroChangedCache> {
    let repo_dir = repo_cache_dir(&config.dir, root);
    let (ws_opt, res_opt, types_opt) = thread::scope(|scope| {
        let repo_ref = &repo_dir;
        let h_ws = need_calls.then(|| scope.spawn(move || load_scc_core(repo_ref)));
        let h_td = need_types.then(|| scope.spawn(move || load_types_dag(repo_ref)));
        let res = if need_calls {
            mmap_cache::open_res_shards_mmap(repo_ref).map(|(shards, ovr)| {
                let (overrides, generated, _) = ovr.decode_and_refresh(None, None);
                let slots: Vec<ResShardSlot> =
                    shards.into_iter().map(ResShardSlot::Mapped).collect();
                mmap_cache::assemble_resolution_from_slots(
                    slots,
                    overrides,
                    generated,
                    BoundaryMode::All,
                )
            })
        } else {
            Some(ResolutionOutput::default())
        };
        let ws = h_ws.map_or_else(
            || Some(Workspace::default()),
            |handle| {
                handle
                    .join()
                    .unwrap_or_else(|payload| panic::resume_unwind(payload))
            },
        );
        let td = h_td.and_then(|handle| {
            handle
                .join()
                .unwrap_or_else(|payload| panic::resume_unwind(payload))
        });
        (ws, res, td)
    });
    if need_types && types_opt.is_none() {
        return None;
    }
    Some(ZeroChangedCache {
        minimal_ws: ws_opt?,
        resolution: res_opt?,
        types_dag: types_opt,
    })
}

/// Loaded state for a body-only incremental run (`1..=MAX_INCREMENTAL_FILES` changed files).
pub(crate) struct IncrementalCache {
    /// Reconstructed `Workspace` (with derived lookup maps, no unchanged calls/local bindings).
    pub workspace: Workspace,
    /// Auto-scaled number of `.uhdm` shards.
    pub num_shards: usize,
    /// Zero-copy `mmap`-backed per-shard non-override resolution archives (`res_00..NN.uhdm`).
    pub res_shards: Vec<MmapResShard>,
    /// Zero-copy `mmap`-backed overrides & proto-generated service archive (`res_overrides.uhdm`).
    pub res_overrides: Option<MmapResOverrides>,
    /// Cached `companion_types_dag` when `all_type_spans_unchanged` and `need_types`.
    pub types_dag: Option<Dag>,
}

/// Opens `symtab_tables.uhdm`, `symtab_00..NN.uhdm`, `res_00..NN.uhdm`, `res_overrides.uhdm`, and
/// optionally `types_dag` via zero-copy `mmap`, decodes `symtab` shards in parallel (with flat
/// zero-rehash `StringInterner`), and keeps all `res` shards zero-copy `mmap`-ed so only dirty
/// resolution shards are decoded during splice.
#[expect(
    clippy::too_many_lines,
    reason = "orchestrates parallel mmap shard loading, interner restore, and table assembly"
)]
pub(crate) fn load_incremental_cache(
    config: &ParseCacheConfig,
    root: &Path,
    registry: &Registry,
    need_calls: bool,
    load_cached_types_dag: bool,
) -> Option<IncrementalCache> {
    let repo_dir = repo_cache_dir(&config.dir, root);
    let tables_archive = MmapSymtabTables::open(&mmap_cache::symtab_tables_path(&repo_dir))?;
    let num_shards = tables_archive.num_shards();

    let (symtab_shards, parts_opt, res_opt, types_opt) = thread::scope(|scope| {
        let repo_ref = &repo_dir;
        let tables_ref = &tables_archive;
        let h_tables = scope.spawn(move || {
            let interner = tables_ref.load_interner()?;
            decode_symtab_tables(
                tables_ref.tables_blob(),
                interner,
                Vec::new(),
                Vec::new(),
                Vec::new(),
            )
        });
        let h_td = load_cached_types_dag.then(|| scope.spawn(move || load_types_dag(repo_ref)));
        let h_res = need_calls.then(|| {
            scope.spawn(move || {
                let (shards, ovr) = mmap_cache::open_res_shards_mmap(repo_ref)?;
                if shards.len() != num_shards {
                    return None;
                }
                Some((shards, ovr))
            })
        });
        #[expect(
            clippy::needless_collect,
            reason = "spawn all symtab shard loader threads before joining any"
        )]
        let sym_handles: Vec<_> = (0_usize..num_shards)
            .map(|s_idx| {
                scope.spawn(move || {
                    let path = mmap_cache::symtab_shard_path(repo_ref, s_idx);
                    let mapped = MmapSymtabShard::open(&path, s_idx, num_shards)?;
                    mapped.decode(registry)
                })
            })
            .collect();
        let sym_parts: Vec<_> = sym_handles
            .into_iter()
            .map(|handle| {
                handle
                    .join()
                    .unwrap_or_else(|payload| panic::resume_unwind(payload))
            })
            .collect();
        let tables_parts = h_tables
            .join()
            .unwrap_or_else(|payload| panic::resume_unwind(payload));
        let res = h_res.map_or_else(
            || Some((Vec::new(), None)),
            |handle| {
                handle
                    .join()
                    .unwrap_or_else(|payload| panic::resume_unwind(payload))
                    .map(|(shards, ovr)| (shards, Some(ovr)))
            },
        );
        let td = h_td.and_then(|handle| {
            handle
                .join()
                .unwrap_or_else(|payload| panic::resume_unwind(payload))
        });
        (sym_parts, tables_parts, res, td)
    });

    if load_cached_types_dag && types_opt.is_none() {
        return None;
    }
    let mut parts = parts_opt?;
    let (res_shards, res_overrides) = res_opt?;

    let mut total_files = 0_usize;
    let mut total_callables = 0_usize;
    let mut total_types = 0_usize;
    let mut decoded_parts = Vec::with_capacity(num_shards);
    for part_opt in symtab_shards {
        let part = part_opt?;
        total_files = total_files.saturating_add(part.0.len());
        total_callables = total_callables.saturating_add(part.1.len());
        total_types = total_types.saturating_add(part.2.len());
        decoded_parts.push(part);
    }
    let mut all_files = Vec::with_capacity(total_files);
    let mut all_callables = Vec::with_capacity(total_callables);
    let mut all_types = Vec::with_capacity(total_types);
    for (mut shard_files, mut shard_callables, mut shard_types) in decoded_parts {
        all_files.append(&mut shard_files);
        all_callables.append(&mut shard_callables);
        all_types.append(&mut shard_types);
    }

    parts.files = all_files;
    parts.callables = all_callables;
    parts.types = all_types;
    let workspace = Workspace::from_cached_symtab(parts);
    Some(IncrementalCache {
        workspace,
        num_shards,
        res_shards,
        res_overrides,
        types_dag: types_opt,
    })
}

#[cfg(test)]
mod tests {
    use core::sync::atomic::{AtomicU64, Ordering};
    use core::time::Duration;
    use std::env;
    use std::fs;
    use std::io;
    use std::path::{Path, PathBuf};
    use std::process;
    use std::thread;

    use super::{
        CacheStats, MAX_DELTA_FILES, ParseCacheConfig, blake3_hash, decode_extracted_file,
        encode_extracted_file, parse_base_path, parse_delta_path, parse_delta_seq, repo_cache_dir,
    };
    use crate::pipeline::extract_from_disk_with_cache;
    use uhdiff_hir::edge::PossibleReason;
    use uhdiff_hir::hir::{
        Binding, BindingSource, CallSite, Callable, CallableKind, ContextualArg, ExportMember,
        Field, File as HirFile, GeneratedName, ImplementsEvidence, Import, MethodSig, ModDecl,
        Param, ReturnedValue, TraitImpl, TypeDecl, TypeKind, Visibility,
    };
    use uhdiff_hir::language::{Adapter, Registry, Subtyping};
    use uhdiff_hir::parse::treesitter::{ParseError, Span};
    use uhdiff_index::{ExtractedFile, FileFlags};

    /// Monotonic counter for unique temporary test directories.
    static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0_u64);

    /// RAII guard for a temporary directory cleaned up on drop.
    struct TempDir {
        /// Path on disk.
        path: PathBuf,
    }

    impl TempDir {
        /// Creates a fresh empty directory under `std::env::temp_dir()`.
        fn new(label: &str) -> Self {
            let seq = TEMP_COUNTER.fetch_add(1_u64, Ordering::Relaxed);
            let pid = process::id();
            let path = env::temp_dir().join(format!("uhdiff_cache_test_{label}_{pid}_{seq}"));
            let create_res = fs::create_dir_all(&path);
            assert!(
                create_res.is_ok(),
                "failed to create temp dir: {create_res:?}"
            );
            Self { path }
        }

        /// Returns the directory path.
        fn path(&self) -> &Path {
            &self.path
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            drop(fs::remove_dir_all(&self.path));
        }
    }

    /// Minimal deterministic test adapter parsing simple `fn <name>` lines in `.toy` files.
    struct ToyAdapter;

    #[expect(
        clippy::missing_trait_methods,
        reason = "test adapter uses default implementations for unused hooks"
    )]
    impl Adapter for ToyAdapter {
        fn id(&self) -> &'static str {
            "toy"
        }

        fn matches_path(&self, path: &Path) -> bool {
            path.extension().and_then(|ext| ext.to_str()) == Some("toy")
        }

        fn is_test_path(&self, path: &Path) -> bool {
            path.file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| name.ends_with("_test.toy"))
        }

        fn extract(&self, source: &str) -> Result<HirFile, ParseError> {
            let mut hir = HirFile::default();
            for (idx, line) in source.lines().enumerate() {
                let trimmed = line.trim();
                if let Some(name) = trimmed.strip_prefix("fn ") {
                    let line_no = u32::try_from(idx.saturating_add(1_usize)).unwrap_or(1_u32);
                    hir.callables.push(Callable::new(
                        name.trim().to_owned(),
                        CallableKind::Function,
                        None,
                        Vec::new(),
                        Vec::new(),
                        Vec::new(),
                        Span::new(line_no, line_no, 0_u32, 0_u32),
                    ));
                }
            }
            Ok(hir)
        }

        fn is_stdlib_import(&self, _import_path: &str) -> bool {
            false
        }

        fn is_builtin(&self, _name: &str) -> bool {
            false
        }
    }

    /// Asserts field-for-field equality of two [`ExtractedFile`] values.
    fn assert_extracted_eq(left: &ExtractedFile, right: &ExtractedFile) {
        assert_eq!(left.rel_path, right.rel_path);
        assert_eq!(left.language_id, right.language_id);
        assert_eq!(left.is_test, right.is_test);
        assert_eq!(left.hir, right.hir);
        assert_eq!(left.os_tags, right.os_tags);
        assert_eq!(left.import_resolutions, right.import_resolutions);
        assert_eq!(left.import_candidates, right.import_candidates);
        assert_eq!(left.member_candidates, right.member_candidates);
        assert_eq!(left.mod_candidates, right.mod_candidates);
        assert_eq!(left.module, right.module);
        assert_eq!(left.subtyping, right.subtyping);
        assert_eq!(left.flags, right.flags);
    }

    /// Builds a richly populated [`ExtractedFile`] exercising every field and enum variant.
    #[expect(
        clippy::too_many_lines,
        reason = "test fixture populates every field of ExtractedFile and HirFile"
    )]
    #[expect(
        clippy::field_reassign_with_default,
        reason = "readable step-by-step construction of HirFile test fixture"
    )]
    fn build_rich_extracted_file() -> ExtractedFile {
        let span_a = Span::new(1_u32, 5_u32, 0_u32, 84_u32);
        let span_b = Span::new(10_u32, 22_u32, 120_u32, 420_u32);
        let span_c = Span::new(30_u32, 35_u32, 500_u32, 610_u32);

        let mut hir = HirFile::default();
        hir.package = Some("acme.service".to_owned());
        hir.imports = vec![
            Import::new(
                "acme/net".to_owned(),
                Some("Client".to_owned()),
                Some("NetClient".to_owned()),
                false,
                span_a,
            )
            .with_private(true),
            Import::new("acme/util".to_owned(), None, None, true, span_b),
        ];
        hir.types = vec![
            TypeDecl::new(
                "Server".to_owned(),
                TypeKind::Struct,
                vec!["T: Clone".to_owned()],
                vec![
                    Field::new(Some("client".to_owned()), "*NetClient".to_owned(), span_a),
                    Field::from_value(
                        "logger".to_owned(),
                        BindingSource::CallReturn {
                            expr: "new_logger()".to_owned(),
                            return_index: 0_u32,
                        },
                        span_b,
                    ),
                ],
                vec!["Start".to_owned()],
                None,
                span_a,
            )
            .with_display_name("Outer.Server".to_owned())
            .with_namespace("acme::rpc".to_owned())
            .with_method_sigs(vec![
                MethodSig::new("Start".to_owned(), vec!["Context".to_owned()])
                    .with_return_types(vec!["Error".to_owned()]),
            ]),
            TypeDecl::new(
                "Handler".to_owned(),
                TypeKind::Interface,
                Vec::new(),
                Vec::new(),
                vec!["Serve".to_owned()],
                Some("BaseHandler".to_owned()),
                span_c,
            ),
        ];

        let mut method = Callable::new(
            "Serve".to_owned(),
            CallableKind::Method,
            Some("Server".to_owned()),
            vec!["R".to_owned()],
            vec![
                Param::new(Some("req".to_owned()), "R".to_owned())
                    .with_bounds(vec!["Read".to_owned(), "Send".to_owned()]),
                Param::new(None, "u32".to_owned()),
            ],
            vec!["Result<Response>".to_owned()],
            span_b,
        )
        .with_test(false)
        .with_property(true)
        .with_static(false)
        .with_consumes_self(true)
        .with_visibility(Visibility::Module)
        .with_arity(true, 2_u32)
        .with_param_labels(vec![Some("request".to_owned()), None])
        .with_final(true)
        .with_virtual(Some(true))
        .with_body(true)
        .with_overload_signature(false)
        .with_implements(Some("Handler".to_owned()));
        method.returned_values = vec![
            ReturnedValue::new(Some("inner".to_owned()), span_c)
                .with_qualifier(Some("self".to_owned()))
                .with_return_index(Some(1_u32)),
        ];
        hir.callables = vec![method];

        hir.bindings = vec![
            Binding::new(
                "cfg".to_owned(),
                BindingSource::OrFallback {
                    declared: Some("Config".to_owned()),
                    fallback: Box::new(BindingSource::LambdaParam {
                        call: Some(span_b),
                        arg_index: 1_u32,
                        param_index: 0_u32,
                        declared: Some("Consumer<Config>".to_owned()),
                    }),
                },
                Some(0_usize),
                span_b,
                span_c,
            )
            .with_possible(Some(PossibleReason::UnionMember))
            .with_bounds(vec!["Debug".to_owned(), "Sync".to_owned()]),
            Binding::new(
                "merged".to_owned(),
                BindingSource::Merged {
                    targets: vec!["base".to_owned(), "extra".to_owned()],
                },
                None,
                span_a,
                span_a,
            ),
        ];
        if let Some(first_binding) = hir.bindings.first_mut() {
            first_binding.exclusive_with = vec![span_a, span_c];
        }

        let mut call_site = CallSite::new(
            "Dispatch".to_owned(),
            Some("self.client".to_owned()),
            vec!["Request".to_owned()],
            Some(0_usize),
            span_c,
        )
        .with_callback_args(vec!["on_done".to_owned()])
        .with_property_access(true)
        .with_path_qualifier(true)
        .with_arg_labels(vec![None, Some("timeout".to_owned())])
        .with_arg_types(vec![Some("Request".to_owned()), None])
        .with_non_virtual(true)
        .with_macro_invocation(true)
        .with_constructs_this_class(true)
        .with_function_reference(true)
        .with_contextual_arg(ContextualArg::new(span_b, 2_u32, true));
        call_site.outer_receivers = vec!["OuterServer".to_owned()];
        hir.calls = vec![call_site];

        hir.generated = vec![
            GeneratedName::new(
                "java".to_owned(),
                Some("acme/proto/v1".to_owned()),
                "ServiceStub".to_owned(),
                "Service".to_owned(),
            )
            .with_rpcs(vec![("callPing".to_owned(), "Ping".to_owned())]),
        ];
        hir.implementations = vec![ImplementsEvidence::new(
            "Server".to_owned(),
            "Handler".to_owned(),
        )];
        hir.trait_impls = vec![TraitImpl::new(
            "Server".to_owned(),
            "Closer".to_owned(),
            span_a,
        )];
        hir.unconstrained_blanket_traits = vec!["AnyExt".to_owned()];
        hir.stdlib_blanket_traits = vec![("Iterator".to_owned(), "IterExt".to_owned())];
        hir.is_module = true;
        hir.mod_decls = vec![ModDecl::new("submod".to_owned(), false, true, span_a)];
        hir.default_export_members = vec![
            ExportMember::new(Some("serve".to_owned()), Some("Serve".to_owned())),
            ExportMember::new(None, None),
        ];

        ExtractedFile {
            rel_path: "src/server.toy".to_owned(),
            language_id: "toy",
            is_test: false,
            hir,
            os_tags: vec!["linux".to_owned(), "darwin".to_owned()],
            import_resolutions: vec![Some("src/net.toy".to_owned()), None],
            import_candidates: vec![vec!["src/net.toy".to_owned()], Vec::new()],
            member_candidates: vec![Vec::new(), vec!["src/util/mod.toy".to_owned()]],
            mod_candidates: vec![vec!["src/submod.toy".to_owned()]],
            module: Some("acme/server".to_owned()),
            subtyping: Subtyping::StructuralIdentical,
            flags: FileFlags {
                nested_simple_names: true,
                dir_visible: false,
                overloading: true,
                locals_type_earlier_uses: true,
            },
        }
    }

    /// Formats a 32-byte digest as a 64-character lowercase hexadecimal string.
    fn hex_digest(bytes: [u8; 32]) -> String {
        let mut out = String::with_capacity(64_usize);
        for byte in bytes {
            let hi = byte >> 4_u32;
            let lo = byte & 0x0f_u8;
            out.push(nibble_to_hex(hi));
            out.push(nibble_to_hex(lo));
        }
        out
    }

    /// Converts a 4-bit nibble (`0..=15`) to its lowercase hexadecimal ASCII character.
    const fn nibble_to_hex(nibble: u8) -> char {
        match nibble {
            0_u8 => '0',
            1_u8 => '1',
            2_u8 => '2',
            3_u8 => '3',
            4_u8 => '4',
            5_u8 => '5',
            6_u8 => '6',
            7_u8 => '7',
            8_u8 => '8',
            9_u8 => '9',
            10_u8 => 'a',
            11_u8 => 'b',
            12_u8 => 'c',
            13_u8 => 'd',
            14_u8 => 'e',
            _other => 'f',
        }
    }

    /// Builds the official BLAKE3 test-vector input pattern `[0, 1, ..., 250]` repeating to `len`.
    fn make_blake3_pattern(len: usize) -> Vec<u8> {
        let mut out = Vec::with_capacity(len);
        let mut val = 0_u8;
        for _idx in 0_usize..len {
            out.push(val);
            val = if val == 250_u8 {
                0_u8
            } else {
                val.saturating_add(1_u8)
            };
        }
        out
    }

    #[test]
    fn blake3_matches_official_test_vectors() {
        // Official BLAKE3 vector: empty input (0 bytes).
        assert_eq!(
            hex_digest(blake3_hash(b"")),
            "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
        );

        // Official BLAKE3 vector: "hello" (5 bytes).
        assert_eq!(
            hex_digest(blake3_hash(b"hello")),
            "ea8f163db38682925e4491c5e58d4bb3506ef8c14eb78a86e908c5624a67200f"
        );

        // Official BLAKE3 multi-chunk vector: 2048 bytes of (i % 251) (2 full chunks + parent node).
        let multi_chunk = make_blake3_pattern(2048_usize);
        assert_eq!(
            hex_digest(blake3_hash(&multi_chunk)),
            "e776b6028c7cd22a4d0ba182a8bf62205d2ef576467e838ed6f2529b85fba24a"
        );

        // Multi-level Merkle tree sanity: 5000 bytes (5 chunks) differs from 1-byte mutation.
        let mut five_chunks = make_blake3_pattern(5000_usize);
        let digest_before = blake3_hash(&five_chunks);
        if let Some(last) = five_chunks.last_mut() {
            *last ^= 0x01_u8;
        }
        assert_ne!(digest_before, blake3_hash(&five_chunks));
    }

    #[test]
    fn binary_round_trip_preserves_every_field() {
        let original = build_rich_extracted_file();
        let encoded = encode_extracted_file(&original);
        let decoded = decode_extracted_file(&encoded, "toy");
        assert!(decoded.is_some(), "round-trip decode failed");
        if let Some(file) = decoded {
            assert_extracted_eq(&original, &file);
        }

        // Truncated input must cleanly return None rather than panic.
        let truncated = encoded
            .get(..encoded.len().saturating_sub(3_usize))
            .unwrap_or(&[]);
        assert!(decode_extracted_file(truncated, "toy").is_none());
    }

    #[test]
    #[expect(
        clippy::panic_in_result_fn,
        reason = "integration test uses assertions alongside `?` I/O setup"
    )]
    fn disk_cache_cold_warm_edit_and_corrupt_recovery() -> io::Result<()> {
        let repo_dir = TempDir::new("repo");
        let cache_dir = TempDir::new("cache");

        let file_a = repo_dir.path().join("alpha.toy");
        let file_b = repo_dir.path().join("beta.toy");
        let file_c = repo_dir.path().join("gamma.toy");
        fs::write(&file_a, "fn alpha_v1\n")?;
        fs::write(&file_b, "fn beta_v1\n")?;
        fs::write(&file_c, "fn gamma_v1\n")?;

        let mut registry = Registry::new();
        registry.register(ToyAdapter);
        let config = ParseCacheConfig::new(cache_dir.path().to_path_buf());

        // 1. Cold run: all 3 files are misses.
        let (cold_files, _cold_meta, cold_stats) =
            extract_from_disk_with_cache(repo_dir.path(), &registry, true, Some(&config))?;
        assert_eq!(cold_stats, CacheStats::new(0_usize, 3_usize));
        assert_eq!(cold_files.len(), 3_usize);

        // 2. Warm run after touching/rewriting with identical content: still 3 hits, 0 misses!
        thread::sleep(Duration::from_millis(20_u64));
        fs::write(&file_a, "fn alpha_v1\n")?;
        let (warm_files, _warm_meta, warm_stats) =
            extract_from_disk_with_cache(repo_dir.path(), &registry, true, Some(&config))?;
        assert_eq!(warm_stats, CacheStats::new(3_usize, 0_usize));
        assert_eq!(warm_files.len(), cold_files.len());
        for (left, right) in cold_files.iter().zip(warm_files.iter()) {
            assert_extracted_eq(left, right);
        }

        // 3. Edit 1 file's content (same byte length, no sleep needed): 1 miss, 2 hits.
        fs::write(&file_b, "fn beta_v2\n")?;
        let (edit_files, _edit_meta, edit_stats) =
            extract_from_disk_with_cache(repo_dir.path(), &registry, true, Some(&config))?;
        assert_eq!(edit_stats, CacheStats::new(2_usize, 1_usize));
        let beta = edit_files.iter().find(|file| file.rel_path == "beta.toy");
        assert!(beta.is_some());
        if let Some(beta_file) = beta {
            assert_eq!(
                beta_file
                    .hir
                    .callables
                    .first()
                    .map(|callable| callable.name.as_str()),
                Some("beta_v2")
            );
        }

        // 4. Corrupt the base packfile: gracefully ignored and rebuilt.
        let pack_root = repo_cache_dir(cache_dir.path(), repo_dir.path());
        let base_pack = parse_base_path(&pack_root);
        assert!(base_pack.is_file(), "base packfile must exist on disk");
        fs::write(&base_pack, b"CORRUPTED_GARBAGE_BYTES")?;

        let (rec_files, _rec_meta, rec_stats) =
            extract_from_disk_with_cache(repo_dir.path(), &registry, true, Some(&config))?;
        assert!(
            rec_stats.misses >= 1_usize,
            "corrupted base packfile must cause at least one miss"
        );
        assert_eq!(rec_files.len(), 3_usize);

        // 5. Next warm run after recovery: all 3 files hit again!
        let (_files, _meta, post_stats) =
            extract_from_disk_with_cache(repo_dir.path(), &registry, true, Some(&config))?;
        assert_eq!(post_stats, CacheStats::new(3_usize, 0_usize));
        Ok(())
    }

    #[test]
    #[expect(
        clippy::panic_in_result_fn,
        reason = "test assertions intentionally panic on failure while propagating I/O errors"
    )]
    fn packfile_delta_overlay_and_auto_compaction() -> io::Result<()> {
        let repo_dir = TempDir::new("pack_delta_repo");
        let cache_dir = TempDir::new("pack_delta_cache");
        let file_a = repo_dir.path().join("alpha.toy");
        let file_b = repo_dir.path().join("beta.toy");
        let file_c = repo_dir.path().join("gamma.toy");
        fs::write(&file_a, "fn alpha_v0\n")?;
        fs::write(&file_b, "fn beta_v0\n")?;
        fs::write(&file_c, "fn gamma_v0\n")?;

        let mut registry = Registry::new();
        registry.register(ToyAdapter);
        let config = ParseCacheConfig::new(cache_dir.path().to_path_buf());
        let pack_root = repo_cache_dir(cache_dir.path(), repo_dir.path());
        let base_pack = parse_base_path(&pack_root);

        // Cold run creates exactly 1 base packfile and 0 delta overlays.
        let (_cold_files, _cold_meta, cold_stats) =
            extract_from_disk_with_cache(repo_dir.path(), &registry, true, Some(&config))?;
        assert_eq!(cold_stats, CacheStats::new(0_usize, 3_usize));
        assert!(base_pack.is_file());
        let initial_base_bytes = fs::read(&base_pack)?;

        // Perform MAX_DELTA_FILES incremental edits: each creates a tiny delta overlay without
        // rewriting parse_base.uhdm.
        for step in 1_usize..=MAX_DELTA_FILES {
            fs::write(&file_b, format!("fn beta_v{step}\n"))?;
            let (files, _step_meta, stats) =
                extract_from_disk_with_cache(repo_dir.path(), &registry, true, Some(&config))?;
            assert_eq!(stats, CacheStats::new(2_usize, 1_usize));
            let beta = files.iter().find(|file| file.rel_path == "beta.toy");
            assert_eq!(
                beta.and_then(|file| file.hir.callables.first())
                    .map(|callable| callable.name.as_str()),
                Some(format!("beta_v{step}").as_str())
            );
            let expected_delta =
                parse_delta_path(&pack_root, u32::try_from(step).unwrap_or(u32::MAX));
            assert!(
                expected_delta.is_file(),
                "expected delta overlay {} to exist",
                expected_delta.display()
            );
            assert_eq!(
                fs::read(&base_pack)?,
                initial_base_bytes,
                "base packfile must not be rewritten before compaction"
            );
        }

        // Warm run with MAX_DELTA_FILES overlays still gets 100% cache hits across base + deltas.
        let (_warm_files, _warm_meta, warm_stats) =
            extract_from_disk_with_cache(repo_dir.path(), &registry, true, Some(&config))?;
        assert_eq!(warm_stats, CacheStats::new(3_usize, 0_usize));

        // Next edit (MAX_DELTA_FILES + 1) triggers automatic compaction into parse_base.uhdm and
        // removes all old delta files.
        fs::write(&file_b, "fn beta_compacted\n")?;
        let (compacted, _compact_meta, compact_stats) =
            extract_from_disk_with_cache(repo_dir.path(), &registry, true, Some(&config))?;
        assert_eq!(compact_stats, CacheStats::new(2_usize, 1_usize));
        assert!(base_pack.is_file());
        let remaining_deltas: Vec<PathBuf> = fs::read_dir(&pack_root)?
            .flatten()
            .filter_map(|entry| {
                let name = entry.file_name();
                parse_delta_seq(name.to_str()?).map(|_| entry.path())
            })
            .collect();
        assert!(
            remaining_deltas.is_empty(),
            "compaction must remove all superseded delta files, found: {remaining_deltas:?}"
        );
        let beta = compacted.iter().find(|file| file.rel_path == "beta.toy");
        assert_eq!(
            beta.and_then(|file| file.hir.callables.first())
                .map(|callable| callable.name.as_str()),
            Some("beta_compacted")
        );

        // Post-compaction warm run hits all 3 files directly from the single compacted base.
        let (_post_files, _post_meta, post_stats) =
            extract_from_disk_with_cache(repo_dir.path(), &registry, true, Some(&config))?;
        assert_eq!(post_stats, CacheStats::new(3_usize, 0_usize));
        Ok(())
    }

    #[test]
    #[expect(
        clippy::panic_in_result_fn,
        reason = "test assertions intentionally panic on failure while propagating I/O errors"
    )]
    fn packfile_corrupt_delta_and_truncated_base_recovery() -> io::Result<()> {
        let repo_dir = TempDir::new("pack_corrupt_repo");
        let cache_dir = TempDir::new("pack_corrupt_cache");
        let file_a = repo_dir.path().join("alpha.toy");
        let file_b = repo_dir.path().join("beta.toy");
        fs::write(&file_a, "fn alpha_orig\n")?;
        fs::write(&file_b, "fn beta_orig\n")?;

        let mut registry = Registry::new();
        registry.register(ToyAdapter);
        let config = ParseCacheConfig::new(cache_dir.path().to_path_buf());
        let pack_root = repo_cache_dir(cache_dir.path(), repo_dir.path());

        // Populate base + 1 delta.
        let (_, _, cold) =
            extract_from_disk_with_cache(repo_dir.path(), &registry, true, Some(&config))?;
        assert_eq!(cold, CacheStats::new(0_usize, 2_usize));
        fs::write(&file_b, "fn beta_delta\n")?;
        let (_, _, edit) =
            extract_from_disk_with_cache(repo_dir.path(), &registry, true, Some(&config))?;
        assert_eq!(edit, CacheStats::new(1_usize, 1_usize));

        // Corrupt the delta file: alpha still hits from base, beta gracefully misses and writes a
        // fresh delta overlay.
        let delta1 = parse_delta_path(&pack_root, 1_u32);
        assert!(delta1.is_file());
        fs::write(&delta1, b"TRUNCATED_DELTA")?;
        let (rec, _, rec_stats) =
            extract_from_disk_with_cache(repo_dir.path(), &registry, true, Some(&config))?;
        assert_eq!(rec_stats, CacheStats::new(1_usize, 1_usize));
        assert_eq!(rec.len(), 2_usize);

        // Truncate the base packfile to half its length: base is rejected, full base is rebuilt.
        let base_pack = parse_base_path(&pack_root);
        let base_bytes = fs::read(&base_pack)?;
        let half_len = base_bytes.len() >> 1_usize;
        let truncated = base_bytes.get(..half_len).unwrap_or(&[]);
        fs::write(&base_pack, truncated)?;
        let (_rebuilt, _, rebuilt_stats) =
            extract_from_disk_with_cache(repo_dir.path(), &registry, true, Some(&config))?;
        assert!(rebuilt_stats.misses >= 1_usize);

        // Subsequent warm run hits 100% from the rebuilt base packfile.
        let (_warm, _, warm_stats) =
            extract_from_disk_with_cache(repo_dir.path(), &registry, true, Some(&config))?;
        assert_eq!(warm_stats, CacheStats::new(2_usize, 0_usize));
        Ok(())
    }

    #[test]
    #[expect(
        clippy::panic_in_result_fn,
        reason = "test assertions intentionally panic on failure while propagating I/O errors"
    )]
    fn packfile_disambiguates_identical_content_at_different_paths() -> io::Result<()> {
        let repo_dir = TempDir::new("pack_same_content_repo");
        let cache_dir = TempDir::new("pack_same_content_cache");
        let file_a = repo_dir.path().join("first.toy");
        let file_b = repo_dir.path().join("second.toy");
        fs::write(&file_a, "fn shared_name\n")?;
        fs::write(&file_b, "fn shared_name\n")?;

        let mut registry = Registry::new();
        registry.register(ToyAdapter);
        let config = ParseCacheConfig::new(cache_dir.path().to_path_buf());

        let (cold, _, cold_stats) =
            extract_from_disk_with_cache(repo_dir.path(), &registry, true, Some(&config))?;
        assert_eq!(cold_stats, CacheStats::new(0_usize, 2_usize));

        let (warm, _, warm_stats) =
            extract_from_disk_with_cache(repo_dir.path(), &registry, true, Some(&config))?;
        assert_eq!(warm_stats, CacheStats::new(2_usize, 0_usize));
        assert_eq!(cold.len(), warm.len());
        let mut paths: Vec<&str> = warm.iter().map(|file| file.rel_path.as_str()).collect();
        paths.sort_unstable();
        assert_eq!(paths, vec!["first.toy", "second.toy"]);
        Ok(())
    }

    /// Extended test adapter supporting `type <Name>`, `fn <name>` (with optional overloads), and
    /// `call <target>` inside the most recent function body.
    struct RichToyAdapter;

    #[expect(
        clippy::missing_trait_methods,
        reason = "test adapter uses default implementations for unused hooks"
    )]
    impl Adapter for RichToyAdapter {
        fn id(&self) -> &'static str {
            "rtoy"
        }

        fn matches_path(&self, path: &Path) -> bool {
            path.extension().and_then(|ext| ext.to_str()) == Some("rtoy")
        }

        fn is_test_path(&self, path: &Path) -> bool {
            path.file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| name.ends_with("_test.rtoy"))
        }

        fn extract(&self, source: &str) -> Result<HirFile, ParseError> {
            let mut hir = HirFile::default();
            let mut current_fn: Option<usize> = None;
            let mut offset = 0_u32;
            for (idx, line) in source.lines().enumerate() {
                let line_no = u32::try_from(idx.saturating_add(1_usize)).unwrap_or(1_u32);
                let line_len = u32::try_from(line.len()).unwrap_or(0_u32);
                let span = Span::new(line_no, line_no, offset, offset.saturating_add(line_len));
                offset = offset.saturating_add(line_len).saturating_add(1_u32);
                let trimmed = line.trim();
                if let Some(name) = trimmed.strip_prefix("type ") {
                    hir.types.push(TypeDecl::new(
                        name.trim().to_owned(),
                        TypeKind::Struct,
                        Vec::new(),
                        Vec::new(),
                        Vec::new(),
                        None,
                        span,
                    ));
                } else if let Some(name) = trimmed.strip_prefix("fn ") {
                    let fn_idx = hir.callables.len();
                    hir.callables.push(Callable::new(
                        name.trim().to_owned(),
                        CallableKind::Function,
                        None,
                        Vec::new(),
                        Vec::new(),
                        Vec::new(),
                        span,
                    ));
                    current_fn = Some(fn_idx);
                } else if let Some(callee) = trimmed.strip_prefix("call ") {
                    hir.calls.push(CallSite::new(
                        callee.trim().to_owned(),
                        None,
                        Vec::new(),
                        current_fn,
                        span,
                    ));
                } else {
                    // Ignore comments and blank lines in test fixtures.
                }
            }
            Ok(hir)
        }

        fn is_stdlib_import(&self, _import_path: &str) -> bool {
            false
        }

        fn is_builtin(&self, _name: &str) -> bool {
            false
        }
    }

    /// Runs `build_and_visit_borrowed_dag_with_cache` and returns compact JSON bytes + stats.
    fn run_dag_json(
        root: &Path,
        registry: &Registry,
        cache: Option<&ParseCacheConfig>,
    ) -> io::Result<(Vec<u8>, CacheStats)> {
        use crate::pipeline::{DagLayer, DagOptions, build_and_visit_borrowed_dag_with_cache};

        let mut opts = DagOptions::new(true);
        opts.layer = DagLayer::Both;
        let (json_res, stats) =
            build_and_visit_borrowed_dag_with_cache(root, registry, &opts, cache, |dag| {
                let mut buf = Vec::new();
                let res = dag.write_compact_json(&mut buf);
                res.map(|()| buf)
            })?;
        Ok((json_res?, stats))
    }

    /// Wraps `n` into `0..15` without using `%`.
    const fn wrap_15(n: usize) -> usize {
        if n >= 15_usize {
            n.saturating_sub(15_usize)
        } else {
            n
        }
    }

    #[test]
    #[expect(
        clippy::panic_in_result_fn,
        reason = "integration test verifies exact JSON parity across cache modes"
    )]
    fn resolved_graph_cache_parity_zero_body_sig_and_non_git() -> io::Result<()> {
        let repo = TempDir::new("resolved_nongit");
        let cache = TempDir::new("resolved_cache");

        // Create 15 files with types, overloaded functions, and cross-file calls.
        for idx in 0_usize..15_usize {
            let next = wrap_15(idx.saturating_add(1_usize));
            let content = format!(
                "type Node{idx}\nfn work_{idx}\ncall work_{next}\nfn dup_{idx}\nfn dup_{idx}\n"
            );
            fs::write(repo.path().join(format!("mod_{idx:02}.rtoy")), content)?;
        }

        let mut registry = Registry::new();
        registry.register(RichToyAdapter);
        let cfg = ParseCacheConfig::new(cache.path().to_path_buf());

        // 1. Cold populate vs uncached cold run: exact byte-for-byte JSON parity.
        let (cold_uncached, _) = run_dag_json(repo.path(), &registry, None)?;
        let (cold_cached, cold_stats) = run_dag_json(repo.path(), &registry, Some(&cfg))?;
        assert_eq!(cold_stats, CacheStats::new(0_usize, 15_usize));
        assert_eq!(cold_cached, cold_uncached);

        // 2. Warm 0-changed run: 15 hits, 0 misses, exact JSON parity.
        let (warm0_json, warm0_stats) = run_dag_json(repo.path(), &registry, Some(&cfg))?;
        assert_eq!(warm0_stats, CacheStats::new(15_usize, 0_usize));
        assert_eq!(warm0_json, cold_uncached);

        // 3. Body-only edits on 10 files (adding a new call + shifting lines of types and
        //    overloaded `#<line>` functions): 5 hits, 10 misses, exact JSON parity!
        for idx in 0_usize..10_usize {
            let alt = wrap_15(idx.saturating_add(2_usize));
            let content = format!(
                "// leading comment shift\ntype Node{idx}\nfn work_{idx}\ncall work_{alt}\nfn dup_{idx}\nfn dup_{idx}\n"
            );
            fs::write(repo.path().join(format!("mod_{idx:02}.rtoy")), content)?;
        }
        let (body_cached, body_stats) = run_dag_json(repo.path(), &registry, Some(&cfg))?;
        let (body_cold, _) = run_dag_json(repo.path(), &registry, None)?;
        assert_eq!(body_stats, CacheStats::new(5_usize, 10_usize));
        assert_eq!(body_cached, body_cold);
        assert_ne!(body_cached, cold_uncached);

        // 4. Signature edits on 10 files (adding a brand-new function): clean fallback, exact
        //    JSON parity!
        for idx in 0_usize..10_usize {
            let alt = wrap_15(idx.saturating_add(2_usize));
            let content = format!(
                "type Node{idx}\nfn work_{idx}\ncall work_{alt}\nfn extra_{idx}\nfn dup_{idx}\nfn dup_{idx}\n"
            );
            fs::write(repo.path().join(format!("mod_{idx:02}.rtoy")), content)?;
        }
        let (sig_cached, _) = run_dag_json(repo.path(), &registry, Some(&cfg))?;
        let (sig_cold, _) = run_dag_json(repo.path(), &registry, None)?;
        assert_eq!(sig_cached, sig_cold);

        // 5. Corrupt a resolved-graph shard: gracefully falls back and recovers exact parity.
        let repo_cache = repo_cache_dir(cache.path(), repo.path());
        fs::write(repo_cache.join("res_00.uhdm"), b"CORRUPTED_RES_SHARD")?;
        let (rec_cached, _) = run_dag_json(repo.path(), &registry, Some(&cfg))?;
        assert_eq!(rec_cached, sig_cold);
        Ok(())
    }

    #[test]
    #[expect(
        clippy::panic_in_result_fn,
        reason = "integration test asserts exact binary parity across cache modes"
    )]
    fn mmap_sharded_symtab_res_round_trip_and_binary_parity() -> io::Result<()> {
        use crate::mmap_cache;
        use crate::pipeline::{DagOptions, build_and_write_binary_dag};

        let repo = TempDir::new("mmap_roundtrip_repo");
        let cache = TempDir::new("mmap_roundtrip_cache");
        for idx in 0_usize..12_usize {
            let next = if idx.saturating_add(1_usize) >= 12_usize {
                0_usize
            } else {
                idx.saturating_add(1_usize)
            };
            let content = format!("type Item{idx}\nfn f_{idx}\ncall f_{next}\n");
            fs::write(repo.path().join(format!("unit_{idx:02}.rtoy")), content)?;
        }

        let mut registry = Registry::new();
        registry.register(RichToyAdapter);
        let cfg = ParseCacheConfig::new(cache.path().to_path_buf());

        let run_bin = |cache_opt: Option<&ParseCacheConfig>| -> io::Result<Vec<u8>> {
            let mut opts = DagOptions::new(true);
            opts.cache = cache_opt.cloned();
            let mut buf = Vec::new();
            let _unresolved = build_and_write_binary_dag(repo.path(), &registry, &opts, &mut buf)?;
            Ok(buf)
        };

        let bin_no_cache = run_bin(None)?;
        let bin_cold = run_bin(Some(&cfg))?;
        let bin_warm0 = run_bin(Some(&cfg))?;
        assert_eq!(bin_no_cache, bin_cold);
        assert_eq!(bin_cold, bin_warm0);

        let repo_cache = repo_cache_dir(cache.path(), repo.path());
        assert!(mmap_cache::symtab_tables_path(&repo_cache).exists());
        assert!(mmap_cache::symtab_shard_path(&repo_cache, 0).exists());
        assert!(mmap_cache::res_overrides_path(&repo_cache).exists());
        assert!(mmap_cache::res_shard_path(&repo_cache, 0).exists());

        // Body-only edit on 3 files: verify binary parity against cold --no-cache.
        for idx in 0_usize..3_usize {
            let alt = idx.saturating_add(2_usize);
            let content = format!("type Item{idx}\nfn f_{idx}\ncall f_{alt}\n");
            fs::write(repo.path().join(format!("unit_{idx:02}.rtoy")), content)?;
        }
        let bin_edit = run_bin(Some(&cfg))?;
        let bin_edit_cold = run_bin(None)?;
        assert_eq!(bin_edit, bin_edit_cold);
        assert_ne!(bin_edit, bin_cold);
        Ok(())
    }

    #[test]
    #[expect(
        clippy::panic_in_result_fn,
        reason = "unit test verifies dirty-shard-only update leaves clean shards untouched"
    )]
    fn mmap_sharded_dirty_shard_only_update_preserves_clean_shards() -> io::Result<()> {
        use crate::mmap_cache;
        use uhdiff_hir::edge::DispatchKind;
        use uhdiff_hir::ids::CallableId;
        use uhdiff_resolve::calls::ResolvedEdge;

        let dir = TempDir::new("mmap_dirty_only");
        let num_shards = 4_usize;
        let file_count = 40_usize;

        for s_idx in 0_usize..num_shards {
            let range = mmap_cache::shard_file_range(s_idx, file_count, num_shards);
            let shard = super::ResolutionShard {
                edges: vec![ResolvedEdge {
                    from: CallableId(u32::try_from(s_idx).unwrap_or(0)),
                    to: CallableId(u32::try_from(s_idx.saturating_add(1)).unwrap_or(0)),
                    dispatch: DispatchKind::Direct,
                    line: 10,
                    possible: None,
                }],
                externals: Vec::new(),
                unresolved: Vec::new(),
            };
            mmap_cache::save_res_shard_mmap(
                &mmap_cache::res_shard_path(dir.path(), s_idx),
                s_idx,
                num_shards,
                range,
                &shard,
            )?;
        }
        mmap_cache::save_res_overrides_mmap(
            &mmap_cache::res_overrides_path(dir.path()),
            num_shards,
            file_count,
            &[],
            &[],
        )?;

        let clean_before: Vec<Vec<u8>> = [0_usize, 2_usize, 3_usize]
            .into_iter()
            .map(|idx| fs::read(mmap_cache::res_shard_path(dir.path(), idx)))
            .collect::<io::Result<Vec<_>>>()?;

        // Rewrite ONLY dirty shard 1.
        let updated_shard = super::ResolutionShard {
            edges: vec![ResolvedEdge {
                from: CallableId(1),
                to: CallableId(99),
                dispatch: DispatchKind::Direct,
                line: 42,
                possible: None,
            }],
            externals: Vec::new(),
            unresolved: Vec::new(),
        };
        mmap_cache::save_res_shard_mmap(
            &mmap_cache::res_shard_path(dir.path(), 1),
            1,
            num_shards,
            mmap_cache::shard_file_range(1, file_count, num_shards),
            &updated_shard,
        )?;

        let (opened, _ovr) =
            mmap_cache::open_res_shards_mmap(dir.path()).expect("open 4 mmap res shards");
        assert_eq!(opened.len(), 4);
        assert_eq!(opened[1].edges().len(), 1);
        assert_eq!(opened[1].edges()[0].to_callable, 99);
        assert_eq!(opened[1].edges()[0].line, 42);

        for (pos, idx) in [0_usize, 2_usize, 3_usize].into_iter().enumerate() {
            let after = fs::read(mmap_cache::res_shard_path(dir.path(), idx))?;
            assert_eq!(after, clean_before[pos]);
        }
        Ok(())
    }

    #[test]
    #[expect(
        clippy::panic_in_result_fn,
        reason = "integration test verifies corrupt-shard fallback never panics and recovers parity"
    )]
    fn mmap_sharded_corrupt_shard_falls_back_cleanly() -> io::Result<()> {
        use crate::mmap_cache;

        let repo = TempDir::new("mmap_corrupt_repo");
        let cache = TempDir::new("mmap_corrupt_cache");
        for idx in 0_usize..8_usize {
            let next = if idx.saturating_add(1_usize) >= 8_usize {
                0_usize
            } else {
                idx.saturating_add(1_usize)
            };
            let content = format!("type T{idx}\nfn g_{idx}\ncall g_{next}\n");
            fs::write(repo.path().join(format!("f_{idx:02}.rtoy")), content)?;
        }
        let mut registry = Registry::new();
        registry.register(RichToyAdapter);
        let cfg = ParseCacheConfig::new(cache.path().to_path_buf());

        let (expected, _) = run_dag_json(repo.path(), &registry, None)?;
        let (cold_cached, _) = run_dag_json(repo.path(), &registry, Some(&cfg))?;
        assert_eq!(cold_cached, expected);

        let repo_cache = repo_cache_dir(cache.path(), repo.path());
        for (iter_idx, corrupt_path) in [
            mmap_cache::symtab_shard_path(&repo_cache, 0),
            mmap_cache::symtab_tables_path(&repo_cache),
            mmap_cache::res_shard_path(&repo_cache, 0),
            mmap_cache::res_overrides_path(&repo_cache),
        ]
        .into_iter()
        .enumerate()
        {
            fs::write(&corrupt_path, b"TRUNCATED_OR_CORRUPT_UHDM")?;
            assert!(
                super::load_incremental_cache(&cfg, repo.path(), &registry, true, false).is_none()
            );
            // Trigger a body edit so the incremental path runs and gracefully rebuilds.
            fs::write(
                repo.path().join("f_00.rtoy"),
                format!("type T0\nfn g_0\ncall g_1\n// recover_{iter_idx}\n"),
            )?;
            let (expected_after, _) = run_dag_json(repo.path(), &registry, None)?;
            let (recovered, _) = run_dag_json(repo.path(), &registry, Some(&cfg))?;
            assert_eq!(recovered, expected_after);
        }
        Ok(())
    }
}
