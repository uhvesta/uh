//! Zero-copy `mmap` flat archive integration (`.uhdm`) for warm 0-changed DAG caching and
//! Experiment B declaration-skeleton persistence.
//!
//! This module contains zero `unsafe` code (inheriting workspace `#![forbid(unsafe_code)]`) and
//! delegates all OS memory mapping to `uhdiff-mmap`.

use alloc::borrow::Cow;
use alloc::sync::Arc;
use core::borrow::Borrow;
use core::num::NonZeroUsize;
use core::ops::Range;
use std::io;
use std::path::{Path, PathBuf};
use std::thread;

use crate::cache::{
    ResolutionShard, decode_binding_source_bytes, decode_returned_values_bytes,
    encode_binding_source_bytes, encode_returned_values_bytes,
};
use crate::pipeline::BoundaryMode;
use uhdiff_hir::edge::{
    Confidence, DispatchKind, ExternalKind, OpaqueChain, PossibleReason, UnresolvedCall,
};
use uhdiff_hir::fx::FxHashSet;
use uhdiff_hir::hir::{
    Callable, CallableKind, ExportMember, Field, File as HirFile, Import, MethodSig, ModDecl,
    Param, TypeDecl, TypeKind, Visibility,
};
use uhdiff_hir::ids::{CallableId, FileId, TypeId};
use uhdiff_hir::intern::StringInterner;
use uhdiff_hir::language::{Registry, Subtyping};
use uhdiff_hir::parse::discover::{SkippedSource, WorkspaceMeta};
use uhdiff_hir::parse::treesitter::Span;
use uhdiff_index::{
    ExtractedFile, FileFlags, IndexedCallable, IndexedFile, IndexedType, Workspace,
    first_import_by_name,
};
use uhdiff_mmap::rows::{
    DagEdgeRow, DagExtRow, DagNodeRow, DagStatsRow, DagUnresolvedRow, NO_STR, ResEdgeRow,
    ResExtRow, ResShardMetaRow, ResUnresRow, SkeletonCallableRow, SkeletonFileRow,
    SkeletonImportRow, SkeletonTypeRow, SymtabCallableRow, SymtabExportMemberRow, SymtabFieldRow,
    SymtabFileRow, SymtabImportRow, SymtabMethodSigRow, SymtabModDeclRow, SymtabRangeRow,
    SymtabShardMetaRow, SymtabTypeRow,
};
use uhdiff_mmap::{
    FlatArchive, FlatArchiveWriter, Seal, StringPoolBuilder, StringPoolView, write_sealed_atomic,
};
use uhdiff_report::{
    BorrowedDag, BorrowedDagEdge, BorrowedDagMember, BorrowedDagNode, BorrowedExternalBoundary,
    BorrowedLines, BorrowedMembers, Dag, DagNodeKind, DagStats,
};
use uhdiff_resolve::calls::{ExternalHit, ResolutionOutput, ResolvedEdge};

/// Section tags for condensed DAG `.uhdm` archives.
const TAG_DAG_NODES: u32 = 1;
/// Flat member string-ID array for multi-member SCC nodes.
const TAG_DAG_MEMBERS: u32 = 2;
/// Condensed DAG edges.
const TAG_DAG_EDGES: u32 = 3;
/// Flat call-site line numbers referenced by `DagEdgeRow`.
const TAG_DAG_LINES: u32 = 4;
/// External boundary leaves.
const TAG_DAG_EXTS: u32 = 5;
/// Intra-SCC edges.
const TAG_DAG_INTRA: u32 = 6;
/// Unresolved internal calls.
const TAG_DAG_UNRES: u32 = 7;
/// Summary statistics (`[DagStatsRow; 1]`).
const TAG_DAG_STATS: u32 = 8;
/// String pool offsets (`&[u32]`).
const TAG_STR_OFFSETS: u32 = 9;
/// String pool UTF-8 bytes (`&[u8]`).
const TAG_STR_BYTES: u32 = 10;
/// Section tag: recursive-group member spans (`&[u32]`, see `uhdiff_report`'s `.uhdm` writer).
const TAG_DAG_MEMBER_SPANS: u32 = 13;
/// Section tag: opaque external chains (`&[u32]`, [`OPAQUE_ROW_WORDS`] words each, see
/// `uhdiff_report`'s `.uhdm` writer). Absent when the DAG has none.
const TAG_DAG_OPAQUE: u32 = 14;
/// `DagNodeRow::kind_flags` bit for an initializer node.
const NODE_INITIALIZER_BIT: u32 = 1_u32 << 4_u32;

/// First `kind_flags` bit of a type graph node's kind (mirrors `uhdiff_report`'s binary layout).
const NODE_TYPE_KIND_SHIFT: u32 = 5_u32;

/// First member `flags` bit of a type group member's kind (mirrors `uhdiff_report`).
const MEMBER_TYPE_KIND_SHIFT: u32 = 3_u32;

/// Decodes a type graph node's kind from the low 3 bits of `bits`.
fn decode_dag_type_kind(bits: u32) -> Option<TypeKind> {
    uhdiff_report::type_kind_from_code(u8::try_from(bits & 0b111).unwrap_or(0))
}

/// Section tags for declaration-skeleton `.uhdm` archives.
const TAG_SKEL_FILES: u32 = 101;
/// Declaration-skeleton type rows.
const TAG_SKEL_TYPES: u32 = 102;
/// Declaration-skeleton callable rows.
const TAG_SKEL_CALLABLES: u32 = 103;
/// Declaration-skeleton import rows.
const TAG_SKEL_IMPORTS: u32 = 104;
/// Flat string-ID table for callable param types and return types.
const TAG_SKEL_TYPE_STRS: u32 = 105;
/// Flat `StringInterner` byte offsets (`&[u32]`) for zero-rehash warm load.
const TAG_SKEL_INT_OFFSETS: u32 = 106;
/// Flat `StringInterner` contiguous UTF-8 byte buffer (`&[u8]`).
const TAG_SKEL_INT_BYTES: u32 = 107;
/// Flat `StringInterner` cached 64-bit `FxHash` array (`&[u64]`).
const TAG_SKEL_INT_HASHES: u32 = 108;
/// Flat `StringInterner` packed open-addressing bucket table (`&[u64]`).
const TAG_SKEL_INT_BUCKETS: u32 = 109;

/// Returns the `.uhdm` file path for a condensed call DAG under `repo_dir` for `boundaries`.
#[must_use]
pub(crate) fn dag_mmap_path(repo_dir: &Path, boundaries: BoundaryMode) -> PathBuf {
    let suffix = match boundaries {
        BoundaryMode::All => "all",
        BoundaryMode::ThirdParty => "tp",
        BoundaryMode::None => "none",
    };
    repo_dir.join(format!("dag_calls_{suffix}.uhdm"))
}

/// Where a freshly built condensed call DAG is cached: the repository cache directory, the
/// boundary mode that names the file, and the seal naming the state it was built from
/// (`cache::StateKeys::calls_dag`).
pub(crate) type DagCacheSlot<'path> = (&'path Path, BoundaryMode, Seal);

/// Writes `dag_calls_{suffix}.uhdm` (the binary DAG `bytes` followed by `seal`) atomically.
fn write_dag_mmap_bytes(repo_dir: &Path, boundaries: BoundaryMode, seal: Seal, bytes: &[u8]) {
    drop(write_sealed_atomic(
        &dag_mmap_path(repo_dir, boundaries),
        bytes,
        seal,
    ));
}

/// Decodes [`DagNodeKind`] from 2 bits.
const fn decode_node_kind(bits: u32) -> DagNodeKind {
    match bits & 0b11 {
        1 => DagNodeKind::RecursiveGroup,
        2 => DagNodeKind::Declaration,
        _ => DagNodeKind::Callable,
    }
}

/// Encodes [`DispatchKind`] into a `u8`.
const fn encode_dispatch(kind: DispatchKind) -> u8 {
    match kind {
        DispatchKind::Direct => 0,
        DispatchKind::DynamicDispatch => 1,
        DispatchKind::Override => 2,
        DispatchKind::NonVirtual => 3,
        DispatchKind::Bridge => 4,
        DispatchKind::StructField => 5,
        DispatchKind::Embeds => 6,
        DispatchKind::Implements => 7,
        DispatchKind::TypeAlias => 8,
        DispatchKind::Generated => 9,
        DispatchKind::FunctionRef => 10,
    }
}

/// Decodes [`DispatchKind`] from a `u8`.
const fn decode_dispatch(val: u8) -> DispatchKind {
    match val {
        1 => DispatchKind::DynamicDispatch,
        2 => DispatchKind::Override,
        3 => DispatchKind::NonVirtual,
        4 => DispatchKind::Bridge,
        5 => DispatchKind::StructField,
        6 => DispatchKind::Embeds,
        7 => DispatchKind::Implements,
        8 => DispatchKind::TypeAlias,
        9 => DispatchKind::Generated,
        10 => DispatchKind::FunctionRef,
        _ => DispatchKind::Direct,
    }
}

/// Decodes [`Confidence`] from a `u8`.
const fn decode_confidence(val: u8) -> Confidence {
    match val {
        1 => Confidence::Possible,
        _ => Confidence::Certain,
    }
}

/// Encodes `Option<PossibleReason>` into a `u8`.
const fn encode_reason(reason: Option<PossibleReason>) -> u8 {
    match reason {
        None => 0,
        Some(PossibleReason::AmbiguousOverload) => 1,
        Some(PossibleReason::DispatchNoEvidence) => 2,
        Some(PossibleReason::FallbackNameMatch) => 3,
        Some(PossibleReason::UnresolvedInclude) => 4,
        Some(PossibleReason::AlternativeDefinition) => 5,
        Some(PossibleReason::ReassignableBinding) => 6,
        Some(PossibleReason::DecoratorWrapped) => 7,
        Some(PossibleReason::ExternalShadowing) => 8,
        Some(PossibleReason::UnionMember) => 9,
        Some(PossibleReason::ExternalPassthrough) => 10,
    }
}

/// Decodes `Option<PossibleReason>` from a `u8`.
const fn decode_reason(val: u8) -> Option<PossibleReason> {
    match val {
        1 => Some(PossibleReason::AmbiguousOverload),
        2 => Some(PossibleReason::DispatchNoEvidence),
        3 => Some(PossibleReason::FallbackNameMatch),
        4 => Some(PossibleReason::UnresolvedInclude),
        5 => Some(PossibleReason::AlternativeDefinition),
        6 => Some(PossibleReason::ReassignableBinding),
        7 => Some(PossibleReason::DecoratorWrapped),
        8 => Some(PossibleReason::ExternalShadowing),
        9 => Some(PossibleReason::UnionMember),
        10 => Some(PossibleReason::ExternalPassthrough),
        _ => None,
    }
}

/// Encodes [`ExternalKind`] into a `u8`.
const fn encode_ext_kind_u8(kind: ExternalKind) -> u8 {
    match kind {
        ExternalKind::Stdlib => 0,
        ExternalKind::Dependency => 1,
        ExternalKind::Interface => 2,
        ExternalKind::Generated => 3,
    }
}

/// Decodes [`ExternalKind`] from a `u32`.
const fn decode_ext_kind(val: u32) -> ExternalKind {
    match val {
        1 => ExternalKind::Dependency,
        2 => ExternalKind::Interface,
        3 => ExternalKind::Generated,
        _ => ExternalKind::Stdlib,
    }
}

/// Widens a `u32` offset/length from a mapped POD row to `usize`.
fn u32_to_usize(value: u32) -> usize {
    usize::try_from(value).unwrap_or(usize::MAX)
}

/// Decodes flat [`DagEdgeRow`]s into zero-copy [`BorrowedDagEdge`]s borrowing strings from `pool`.
#[expect(
    clippy::little_endian_bytes,
    reason = "explicit little-endian wire decoding for .uhdm POD rows"
)]
fn decode_edge_rows<'archive>(
    rows: &[DagEdgeRow],
    lines: &[u32],
    pool: StringPoolView<'archive>,
) -> Vec<BorrowedDagEdge<'archive>> {
    let mut out = Vec::with_capacity(rows.len());
    for row in rows {
        let [d_byte, c_byte, r_byte, _] = row.tags.to_le_bytes();
        let start = u32_to_usize(row.lines_start);
        let len = u32_to_usize(row.lines_len);
        let call_lines = if len == 1 {
            let line = lines.get(start).copied().unwrap_or(0);
            BorrowedLines::One([line])
        } else {
            let slice = lines.get(start..start.saturating_add(len)).unwrap_or(&[]);
            BorrowedLines::Many(slice.to_vec())
        };
        out.push(BorrowedDagEdge {
            from: pool.get(row.from_str),
            to: pool.get(row.to_str),
            dispatch: decode_dispatch(d_byte),
            call_lines,
            confidence: decode_confidence(c_byte),
            reason: decode_reason(r_byte),
            from_member: pool.get_opt(row.from_member_str),
            to_member: pool.get_opt(row.to_member_str),
        });
    }
    out
}

/// Persists a condensed [`BorrowedDag`] into an 8-byte-aligned zero-copy `.uhdm` archive
/// (payload byte-for-byte identical to [`BorrowedDag::write_binary`]) sealed with `seal`, for
/// warm 0-changed loading.
pub(crate) fn save_borrowed_dag_mmap(
    repo_dir: &Path,
    boundaries: BoundaryMode,
    seal: Seal,
    dag: &BorrowedDag<'_>,
) {
    let mut buf = Vec::new();
    if dag.write_binary(&mut buf).is_ok() {
        write_dag_mmap_bytes(repo_dir, boundaries, seal, &buf);
    }
}

/// Encodes `dag` ONCE into `.uhdm` binary format and writes it to both `out` and the warm-0
/// `dag_calls_{suffix}.uhdm` cache in parallel (when `save_to_cache` is `Some`).
///
/// # Errors
///
/// Returns any [`io::Error`] encountered while encoding or writing to `out`.
pub(crate) fn write_and_maybe_cache_binary_dag<W>(
    dag: &BorrowedDag<'_>,
    save_to_cache: Option<DagCacheSlot<'_>>,
    out: &mut W,
) -> io::Result<()>
where
    W: io::Write + ?Sized,
{
    let Some((repo_dir, boundaries, seal)) = save_to_cache else {
        return dag.write_binary(out);
    };
    let est_cap = dag
        .nodes
        .len()
        .saturating_mul(160)
        .saturating_add(dag.edges.len().saturating_mul(36))
        .saturating_add(4096);
    let mut buf = Vec::with_capacity(est_cap);
    dag.write_binary(&mut buf)?;
    let bytes = buf.as_slice();
    thread::scope(|scope| {
        let h_save = scope.spawn(move || write_dag_mmap_bytes(repo_dir, boundaries, seal, bytes));
        let write_res = out.write_all(bytes);
        drop(h_save.join());
        write_res
    })
}

/// Streams an already-cached `.uhdm` condensed call DAG, verified to carry `expected`, directly
/// from its memory-mapped pages into `out` without decoding rows.
///
/// Returns `Ok(Some(unresolved_count))` on cache hit, `Ok(None)` when the file is missing,
/// damaged or was built from another state, or `Err(io_err)` if writing to `out` fails.
pub(crate) fn try_stream_zero_changed_dag_mmap<W>(
    repo_dir: &Path,
    boundaries: BoundaryMode,
    expected: Seal,
    out: &mut W,
) -> io::Result<Option<usize>>
where
    W: io::Write + ?Sized,
{
    let path = dag_mmap_path(repo_dir, boundaries);
    let Ok(archive) = FlatArchive::open_sealed(&path, expected) else {
        return Ok(None);
    };
    let Some(stats_row) = archive
        .section_slice::<DagStatsRow>(TAG_DAG_STATS)
        .and_then(|slice| slice.first().copied())
    else {
        return Ok(None);
    };
    out.write_all(archive.as_bytes())?;
    Ok(Some(
        usize::try_from(stats_row.unresolved).unwrap_or(usize::MAX),
    ))
}

/// Opens the zero-copy `.uhdm` condensed call DAG archive for `boundaries`, verifies it carries
/// `expected`, constructs a zero-copy [`BorrowedDag`] borrowing directly from `mmap` pages, and
/// passes it to `visit`. Returns `Err(visit)` when the file is missing, damaged or was built
/// from another state. `skipped_files` is the manifest's list: the archive does not hold it.
pub(crate) fn visit_zero_changed_dag_mmap<R, F>(
    repo_dir: &Path,
    boundaries: BoundaryMode,
    expected: Seal,
    companion_types_dag: Option<&Dag>,
    skipped_files: &[SkippedSource],
    visit: F,
) -> Result<R, F>
where
    F: FnOnce(&BorrowedDag<'_>) -> R,
{
    let path = dag_mmap_path(repo_dir, boundaries);
    let Ok(archive) = FlatArchive::open_sealed(&path, expected) else {
        return Err(visit);
    };

    let (
        Some(node_rows),
        Some(member_ids),
        Some(edge_rows),
        Some(call_lines),
        Some(ext_rows),
        Some(intra_rows),
        Some(unres_rows),
        Some(stats_row),
        Some(pool),
    ) = (
        archive.section_slice::<DagNodeRow>(TAG_DAG_NODES),
        archive.section_slice::<u32>(TAG_DAG_MEMBERS),
        archive.section_slice::<DagEdgeRow>(TAG_DAG_EDGES),
        archive.section_slice::<u32>(TAG_DAG_LINES),
        archive.section_slice::<DagExtRow>(TAG_DAG_EXTS),
        archive.section_slice::<DagEdgeRow>(TAG_DAG_INTRA),
        archive.section_slice::<DagUnresolvedRow>(TAG_DAG_UNRES),
        archive
            .section_slice::<DagStatsRow>(TAG_DAG_STATS)
            .and_then(|slice| slice.first().copied()),
        archive.string_pool(TAG_STR_OFFSETS, TAG_STR_BYTES),
    )
    else {
        return Err(visit);
    };

    let parallel =
        node_rows.len() >= 4096 && thread::available_parallelism().map_or(1, NonZeroUsize::get) > 1;

    let (mut nodes, edges, external_boundaries, intra_scc_edges, unresolved_owned) = if parallel {
        thread::scope(|scope| {
            let h_nodes = scope.spawn(move || build_borrowed_nodes(node_rows, member_ids, pool));
            let h_edges = scope.spawn(move || decode_edge_rows(edge_rows, call_lines, pool));
            let h_exts = scope.spawn(move || build_borrowed_externals(ext_rows, pool));
            let h_intra = scope.spawn(move || decode_edge_rows(intra_rows, call_lines, pool));
            let unres = build_unresolved_calls(unres_rows, pool);
            (
                h_nodes.join().unwrap_or_default(),
                h_edges.join().unwrap_or_default(),
                h_exts.join().unwrap_or_default(),
                h_intra.join().unwrap_or_default(),
                unres,
            )
        })
    } else {
        (
            build_borrowed_nodes(node_rows, member_ids, pool),
            decode_edge_rows(edge_rows, call_lines, pool),
            build_borrowed_externals(ext_rows, pool),
            decode_edge_rows(intra_rows, call_lines, pool),
            build_unresolved_calls(unres_rows, pool),
        )
    };

    if let Some(spans) = archive.section_slice::<u32>(TAG_DAG_MEMBER_SPANS)
        && attach_borrowed_member_spans(spans, pool, &mut nodes).is_none()
    {
        return Err(visit);
    }

    let opaque_owned = archive
        .section_slice::<u32>(TAG_DAG_OPAQUE)
        .map_or_else(Vec::new, |words| decode_opaque_words(words, pool, |_| true));
    let stats = DagStats {
        files_indexed: usize::try_from(stats_row.files_indexed).unwrap_or(usize::MAX),
        callables: usize::try_from(stats_row.callables).unwrap_or(usize::MAX),
        edges: usize::try_from(stats_row.edges).unwrap_or(usize::MAX),
        unresolved: usize::try_from(stats_row.unresolved).unwrap_or(usize::MAX),
        opaque_external: 0,
        untyped_stdlib: 0,
        skipped_files: skipped_files.len(),
    }
    .with_opaque_chains(&opaque_owned);

    let dag = BorrowedDag {
        nodes,
        edges,
        external_boundaries,
        intra_scc_edges,
        unresolved_internal: unresolved_owned.as_slice(),
        opaque_external_chains: opaque_owned.as_slice(),
        skipped_files,
        stats,
        companion_types_dag,
    };
    Ok(visit(&dag))
}

/// Builds zero-copy [`BorrowedDagNode`]s directly over mapped [`DagNodeRow`]s.
fn build_borrowed_nodes<'archive>(
    node_rows: &[DagNodeRow],
    member_ids: &[u32],
    pool: StringPoolView<'archive>,
) -> Vec<BorrowedDagNode<'archive>> {
    let mut nodes = Vec::with_capacity(node_rows.len());
    for row in node_rows {
        let start = u32_to_usize(row.members_start);
        let len = u32_to_usize(row.members_len);
        let members = if len == 1 {
            let sid = member_ids.get(start).copied().unwrap_or(NO_STR);
            BorrowedMembers::Single([pool.get(sid)])
        } else {
            let slice = member_ids
                .get(start..start.saturating_add(len))
                .unwrap_or(&[]);
            BorrowedMembers::Many(slice.iter().map(|&sid| pool.get(sid)).collect())
        };
        nodes.push(BorrowedDagNode {
            id: pool.get(row.id_str),
            kind: decode_node_kind(row.kind_flags),
            name: Cow::Borrowed(pool.get(row.name_str)),
            qualified_name: Cow::Borrowed(pool.get(row.qname_str)),
            file: pool.get(row.file_str),
            start_line: row.start_line,
            end_line: row.end_line,
            topo_layer: row.topo_layer,
            is_test: (row.kind_flags & (1_u32 << 2_u32)) != 0,
            changed: (row.kind_flags & (1_u32 << 3_u32)) != 0,
            members,
            is_initializer: (row.kind_flags & NODE_INITIALIZER_BIT) != 0,
            member_spans: Vec::new(),
            type_kind: decode_dag_type_kind(row.kind_flags >> NODE_TYPE_KIND_SHIFT),
        });
    }
    nodes
}

/// Fills [`BorrowedDagNode::member_spans`] from a `TAG_DAG_MEMBER_SPANS` section (the layout
/// `uhdiff_report`'s `.uhdm` writer uses). Returns `None` on a malformed section.
fn attach_borrowed_member_spans<'archive>(
    spans: &[u32],
    pool: StringPoolView<'archive>,
    nodes: &mut [BorrowedDagNode<'archive>],
) -> Option<()> {
    let mut iter = spans.iter().copied();
    while let Some(node_idx) = iter.next() {
        let count = u32_to_usize(iter.next()?);
        let node = nodes.get_mut(u32_to_usize(node_idx))?;
        node.member_spans.reserve(count.min(1024));
        for _ in 0..count {
            let id = pool.get(iter.next()?);
            let file = pool.get(iter.next()?);
            let start_line = iter.next()?;
            let end_line = iter.next()?;
            let flags = iter.next()?;
            node.member_spans.push(BorrowedDagMember {
                id,
                kind: decode_node_kind(flags),
                file,
                start_line,
                end_line,
                is_initializer: (flags & (1_u32 << 2_u32)) != 0,
                type_kind: decode_dag_type_kind(flags >> MEMBER_TYPE_KIND_SHIFT),
            });
        }
    }
    Some(())
}

/// Builds zero-copy [`BorrowedExternalBoundary`] views directly over mapped [`DagExtRow`]s.
fn build_borrowed_externals<'archive>(
    ext_rows: &[DagExtRow],
    pool: StringPoolView<'archive>,
) -> Vec<BorrowedExternalBoundary<'archive>> {
    let mut out = Vec::with_capacity(ext_rows.len());
    for row in ext_rows {
        out.push(BorrowedExternalBoundary {
            id: pool.get(row.id_str),
            kind: decode_ext_kind(row.kind & 0xf_u32),
            origin: pool.get(row.package_str),
            target: pool.get(row.symbol_str),
            topo_layer: row.kind >> 4_u32,
        });
    }
    out
}

/// Reconstructs [`UnresolvedCall`] entries from mapped [`DagUnresolvedRow`]s.
fn build_unresolved_calls(
    rows: &[DagUnresolvedRow],
    pool: StringPoolView<'_>,
) -> Vec<UnresolvedCall> {
    let mut out = Vec::with_capacity(rows.len());
    for row in rows {
        out.push(UnresolvedCall {
            file: pool.get(row.file_str).to_owned(),
            line: row.line,
            expression: pool.get(row.expression_str).to_owned(),
            reason: pool.get(row.reason_str).to_owned(),
        });
    }
    out
}

// ---------------------------------------------------------------------------
// Experiment B: Zero-Copy mmap Declaration Skeleton Archive (.uhdm)
// ---------------------------------------------------------------------------

/// Zero-copy `mmap`-backed declaration skeleton archive (`.uhdm`).
///
/// Stores `SkeletonFileRow`, `SkeletonTypeRow`, `SkeletonCallableRow`, `SkeletonImportRow`, and
/// `StringPool` directly on mapped pages for O(1) (< 1 ms) warm open.
#[derive(Debug)]
pub struct MmapSkeletonArchive {
    /// Underlying validated `.uhdm` archive.
    archive: FlatArchive,
}

impl MmapSkeletonArchive {
    /// Opens an existing declaration-skeleton `.uhdm` archive via `mmap` in O(1).
    ///
    /// # Errors
    ///
    /// Returns [`io::Error`] if the file cannot be mapped or fails validation.
    pub fn open(path: &Path) -> io::Result<Self> {
        let archive = FlatArchive::open(path)?;
        Ok(Self { archive })
    }

    /// Returns zero-copy file rows directly over the mapped pages.
    #[must_use]
    pub fn files(&self) -> &[SkeletonFileRow] {
        self.archive
            .section_slice::<SkeletonFileRow>(TAG_SKEL_FILES)
            .unwrap_or(&[])
    }

    /// Returns zero-copy type rows directly over the mapped pages.
    #[must_use]
    pub fn types(&self) -> &[SkeletonTypeRow] {
        self.archive
            .section_slice::<SkeletonTypeRow>(TAG_SKEL_TYPES)
            .unwrap_or(&[])
    }

    /// Returns zero-copy callable rows directly over the mapped pages.
    #[must_use]
    pub fn callables(&self) -> &[SkeletonCallableRow] {
        self.archive
            .section_slice::<SkeletonCallableRow>(TAG_SKEL_CALLABLES)
            .unwrap_or(&[])
    }

    /// Returns zero-copy import rows directly over the mapped pages.
    #[must_use]
    pub fn imports(&self) -> &[SkeletonImportRow] {
        self.archive
            .section_slice::<SkeletonImportRow>(TAG_SKEL_IMPORTS)
            .unwrap_or(&[])
    }

    /// Returns the zero-copy string pool view over the mapped pages.
    #[must_use]
    pub fn strings(&self) -> Option<StringPoolView<'_>> {
        self.archive.string_pool(TAG_STR_OFFSETS, TAG_STR_BYTES)
    }

    /// Returns the total mapped byte length of the skeleton archive.
    #[must_use]
    pub fn byte_len(&self) -> usize {
        self.archive.byte_len()
    }

    /// Restores the persisted flat [`StringInterner`] directly from the mapped archive via bulk
    /// O(n) copies with zero per-string hashing or probing, or returns `None` if absent.
    #[must_use]
    pub fn load_interner(&self) -> Option<StringInterner> {
        let offsets = self.archive.section_slice::<u32>(TAG_SKEL_INT_OFFSETS)?;
        let bytes = self.archive.section_bytes(TAG_SKEL_INT_BYTES)?;
        let hashes = self.archive.section_slice::<u64>(TAG_SKEL_INT_HASHES)?;
        let buckets = self.archive.section_slice::<u64>(TAG_SKEL_INT_BUCKETS)?;
        StringInterner::from_flat(bytes.to_vec(), offsets, hashes.to_vec(), buckets)
    }

    /// Reconstructs declaration-skeleton [`ExtractedFile`]s from the mapped POD tables in parallel
    /// across all CPU cores for lightweight inspection or skeleton-only indexing.
    #[must_use]
    pub fn materialize_skeleton_files(&self) -> Vec<ExtractedFile> {
        let Some(pool) = self.strings() else {
            return Vec::new();
        };
        let files = self.files();
        let types = self.types();
        let callables = self.callables();
        let imports = self.imports();
        let type_strs = self
            .archive
            .section_slice::<u32>(TAG_SKEL_TYPE_STRS)
            .unwrap_or(&[]);

        let workers = thread::available_parallelism().map_or(1, NonZeroUsize::get);
        if files.len() < 256 || workers <= 1 {
            return materialize_skeleton_chunk(files, types, callables, imports, type_strs, pool);
        }
        let chunk_size = files.len().div_ceil(workers).max(1);
        let parts: Vec<Vec<ExtractedFile>> = thread::scope(|scope| {
            #[expect(
                clippy::needless_collect,
                reason = "must spawn all worker threads before joining"
            )]
            let handles: Vec<_> = files
                .chunks(chunk_size)
                .map(|chunk| {
                    scope.spawn(move || {
                        materialize_skeleton_chunk(
                            chunk, types, callables, imports, type_strs, pool,
                        )
                    })
                })
                .collect();
            handles
                .into_iter()
                .filter_map(|handle| handle.join().ok())
                .collect()
        });
        let mut out = Vec::with_capacity(files.len());
        for part in parts {
            out.extend(part);
        }
        out
    }

    /// Reconstructs declaration-skeleton [`Arc<ExtractedFile>`]s from the mapped POD tables in
    /// parallel across all CPU cores.
    #[must_use]
    pub fn materialize_skeleton_arcs(&self) -> Vec<Arc<ExtractedFile>> {
        self.materialize_skeleton_files()
            .into_iter()
            .map(Arc::new)
            .collect()
    }

    /// Builds a skeleton [`Workspace`] directly from this mapped archive, reusing the persisted
    /// flat [`StringInterner`] (if present) for zero-rehash parallel workspace construction.
    #[must_use]
    pub fn build_workspace(&self, meta: WorkspaceMeta, include_tests: bool) -> Workspace {
        let (arcs, interner) = thread::scope(|scope| {
            let h_int = scope.spawn(|| self.load_interner());
            let arcs = self.materialize_skeleton_arcs();
            (arcs, h_int.join().ok().flatten())
        });
        Workspace::build_from_skeleton_arcs(&arcs, meta, include_tests, interner)
    }
}

/// Materializes one contiguous chunk of [`SkeletonFileRow`]s into [`ExtractedFile`]s.
#[expect(
    clippy::too_many_lines,
    reason = "materializes types, callables, imports, and file metadata from flat POD tables"
)]
fn materialize_skeleton_chunk(
    files: &[SkeletonFileRow],
    types: &[SkeletonTypeRow],
    callables: &[SkeletonCallableRow],
    imports: &[SkeletonImportRow],
    type_strs: &[u32],
    pool: StringPoolView<'_>,
) -> Vec<ExtractedFile> {
    let mut out = Vec::with_capacity(files.len());
    for frow in files {
        let mut hir = HirFile {
            package: pool.get_opt(frow.package_str).map(str::to_owned),
            is_module: (frow.flags & (1_u32 << 1_u32)) != 0,
            ..HirFile::default()
        };
        let t_start = u32_to_usize(frow.types_start);
        let t_end = t_start.saturating_add(u32_to_usize(frow.types_len));
        for trow in types.get(t_start..t_end).unwrap_or(&[]) {
            let mut decl = TypeDecl::new(
                pool.get(trow.name_str).to_owned(),
                decode_type_kind(trow.kind),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                pool.get_opt(trow.alias_target_str).map(str::to_owned),
                Span::new(
                    trow.start_line,
                    trow.end_line,
                    trow.start_byte,
                    trow.end_byte,
                ),
            );
            decl.display_name = pool.get_opt(trow.display_name_str).map(str::to_owned);
            decl.namespace = pool.get_opt(trow.namespace_str).map(str::to_owned);
            hir.types.push(decl);
        }

        let c_start = u32_to_usize(frow.callables_start);
        let c_end = c_start.saturating_add(u32_to_usize(frow.callables_len));
        for crow in callables.get(c_start..c_end).unwrap_or(&[]) {
            let p_start = u32_to_usize(crow.params_start);
            let p_end = p_start.saturating_add(u32_to_usize(crow.params_len));
            let params: Vec<Param> = type_strs
                .get(p_start..p_end)
                .unwrap_or(&[])
                .iter()
                .map(|&sid| Param {
                    name: None,
                    type_name: pool.get(sid).to_owned(),
                    bounds: Vec::new(),
                })
                .collect();
            let r_start = u32_to_usize(crow.returns_start);
            let r_end = r_start.saturating_add(u32_to_usize(crow.returns_len));
            let return_types: Vec<String> = type_strs
                .get(r_start..r_end)
                .unwrap_or(&[])
                .iter()
                .map(|&sid| pool.get(sid).to_owned())
                .collect();
            let mut callable = Callable::new(
                pool.get(crow.name_str).to_owned(),
                decode_callable_kind(crow.flags & 0x7_u32),
                pool.get_opt(crow.owner_type_str).map(str::to_owned),
                Vec::new(),
                params,
                return_types,
                Span::new(
                    crow.start_line,
                    crow.end_line,
                    crow.start_byte,
                    crow.end_byte,
                ),
            );
            callable.visibility = decode_visibility((crow.flags >> 3_u32) & 0x3_u32);
            callable.is_test = (crow.flags & (1_u32 << 5_u32)) != 0;
            callable.is_property = (crow.flags & (1_u32 << 6_u32)) != 0;
            callable.is_static = (crow.flags & (1_u32 << 7_u32)) != 0;
            callable.consumes_self = (crow.flags & (1_u32 << 8_u32)) != 0;
            callable.is_variadic = (crow.flags & (1_u32 << 9_u32)) != 0;
            callable.is_final = (crow.flags & (1_u32 << 10_u32)) != 0;
            callable.has_body = (crow.flags & (1_u32 << 11_u32)) != 0;
            callable.is_overload_signature = (crow.flags & (1_u32 << 12_u32)) != 0;
            callable.is_initializer = (crow.flags & (1_u32 << 15_u32)) != 0;
            callable.owner_is_ref = (crow.flags & (1_u32 << 16_u32)) != 0;
            callable.is_c_exported = (crow.flags & (1_u32 << 17_u32)) != 0;
            callable.c_abi_export = pool.get_opt(crow.c_abi_export_str).map(str::to_owned);
            callable.superseded_at = (crow.superseded_at != 0).then_some(crow.superseded_at);
            callable.is_virtual = match (crow.flags >> 13_u32) & 0x3_u32 {
                1 => Some(true),
                2 => Some(false),
                _ => None,
            };
            callable.optional_params = crow.optional_params;
            callable.implements = pool.get_opt(crow.implements_str).map(str::to_owned);
            hir.callables.push(callable);
        }

        let i_start = u32_to_usize(frow.imports_start);
        let i_end = i_start.saturating_add(u32_to_usize(frow.imports_len));
        let mut import_resolutions = Vec::with_capacity(u32_to_usize(frow.imports_len));
        for irow in imports.get(i_start..i_end).unwrap_or(&[]) {
            hir.imports.push(Import {
                path: pool.get(irow.path_str).to_owned(),
                symbol: pool.get_opt(irow.symbol_str).map(str::to_owned),
                alias: pool.get_opt(irow.alias_str).map(str::to_owned),
                is_glob: (irow.flags & 1_u32) != 0,
                is_private: (irow.flags & 2_u32) != 0,
                yields_to_package: (irow.flags & 4_u32) != 0,
                span: Span::new(irow.start_line, irow.end_line, 0, 0),
            });
            import_resolutions.push(pool.get_opt(irow.resolution_str).map(str::to_owned));
        }

        let lang_id = intern_static_lang_id(pool.get(frow.language_id_str));
        let mut ef = ExtractedFile::new(
            pool.get(frow.rel_path_str).to_owned(),
            lang_id,
            (frow.flags & 1_u32) != 0,
            hir,
        );
        ef.module = pool.get_opt(frow.module_str).map(str::to_owned);
        ef.import_resolutions = import_resolutions;
        ef.subtyping = match (frow.flags >> 6_u32) & 0x3_u32 {
            1 => Subtyping::Nominal,
            2 => Subtyping::StructuralIdentical,
            _ => Subtyping::Structural,
        };
        ef.flags = FileFlags {
            nested_simple_names: (frow.flags & (1_u32 << 2_u32)) != 0,
            dir_visible: (frow.flags & (1_u32 << 3_u32)) != 0,
            overloading: (frow.flags & (1_u32 << 4_u32)) != 0,
            locals_type_earlier_uses: (frow.flags & (1_u32 << 5_u32)) != 0,
        };
        out.push(ef);
    }
    out
}

/// Persists a slice of declaration-skeleton [`ExtractedFile`]s into a zero-copy `.uhdm` flat
/// archive at `path`.
///
/// # Errors
///
/// Returns [`io::Error`] if writing the archive atomically fails.
pub fn save_skeleton_archive(path: &Path, skeletons: &[ExtractedFile]) -> io::Result<()> {
    save_skeleton_archive_inner(path, skeletons, None)
}

/// Persists a slice of shared declaration-skeleton [`Arc<ExtractedFile>`]s together with an
/// optional pre-built [`StringInterner`] into a zero-copy `.uhdm` flat archive at `path`.
///
/// # Errors
///
/// Returns [`io::Error`] if writing the archive atomically fails.
pub fn save_skeleton_archive_with_interner(
    path: &Path,
    skeletons: &[Arc<ExtractedFile>],
    interner: Option<&StringInterner>,
) -> io::Result<()> {
    save_skeleton_archive_inner(path, skeletons, interner)
}

/// Shared implementation for persisting declaration-skeleton `.uhdm` archives.
#[expect(
    clippy::too_many_lines,
    clippy::cognitive_complexity,
    reason = "packs file, type, callable, import, and optional interner tables into a flat .uhdm archive"
)]
fn save_skeleton_archive_inner<T>(
    path: &Path,
    skeletons: &[T],
    interner: Option<&StringInterner>,
) -> io::Result<()>
where
    T: Borrow<ExtractedFile>,
{
    let mut pool = StringPoolBuilder::with_capacity(
        skeletons.len().saturating_mul(8),
        skeletons.len().saturating_mul(256),
    );
    let mut file_rows = Vec::with_capacity(skeletons.len());
    let mut type_rows = Vec::new();
    let mut callable_rows = Vec::new();
    let mut import_rows = Vec::new();
    let mut type_strs = Vec::new();

    for (fidx, item) in skeletons.iter().enumerate() {
        let file = item.borrow();
        let file_id = u32::try_from(fidx).unwrap_or(u32::MAX);
        let types_start = u32::try_from(type_rows.len()).unwrap_or(u32::MAX);
        for td in &file.hir.types {
            type_rows.push(SkeletonTypeRow {
                file_id,
                name_str: pool.intern(&td.name),
                alias_target_str: pool.intern_opt(td.alias_target.as_deref()),
                display_name_str: pool.intern_opt(td.display_name.as_deref()),
                namespace_str: pool.intern_opt(td.namespace.as_deref()),
                kind: encode_type_kind(td.kind),
                start_line: td.span.start_line,
                end_line: td.span.end_line,
                start_byte: td.span.start_byte,
                end_byte: td.span.end_byte,
            });
        }
        let types_len = u32::try_from(file.hir.types.len()).unwrap_or(u32::MAX);

        let callables_start = u32::try_from(callable_rows.len()).unwrap_or(u32::MAX);
        for callable in &file.hir.callables {
            let params_start = u32::try_from(type_strs.len()).unwrap_or(u32::MAX);
            for param in &callable.params {
                type_strs.push(pool.intern(&param.type_name));
            }
            let params_len = u32::try_from(callable.params.len()).unwrap_or(u32::MAX);
            let returns_start = u32::try_from(type_strs.len()).unwrap_or(u32::MAX);
            for rt in &callable.return_types {
                type_strs.push(pool.intern(rt));
            }
            let returns_len = u32::try_from(callable.return_types.len()).unwrap_or(u32::MAX);
            let mut flags = encode_callable_kind(callable.kind)
                | (encode_visibility(callable.visibility) << 3_u32);
            if callable.is_test {
                flags |= 1_u32 << 5_u32;
            }
            if callable.is_property {
                flags |= 1_u32 << 6_u32;
            }
            if callable.is_static {
                flags |= 1_u32 << 7_u32;
            }
            if callable.consumes_self {
                flags |= 1_u32 << 8_u32;
            }
            if callable.is_variadic {
                flags |= 1_u32 << 9_u32;
            }
            if callable.is_final {
                flags |= 1_u32 << 10_u32;
            }
            if callable.has_body {
                flags |= 1_u32 << 11_u32;
            }
            if callable.is_overload_signature {
                flags |= 1_u32 << 12_u32;
            }
            let virt_bits = match callable.is_virtual {
                Some(true) => 1_u32,
                Some(false) => 2_u32,
                None => 0_u32,
            };
            flags |= virt_bits << 13_u32;
            if callable.is_initializer {
                flags |= 1_u32 << 15_u32;
            }
            if callable.owner_is_ref {
                flags |= 1_u32 << 16_u32;
            }
            if callable.is_c_exported {
                flags |= 1_u32 << 17_u32;
            }

            callable_rows.push(SkeletonCallableRow {
                file_id,
                name_str: pool.intern(&callable.name),
                owner_type_str: pool.intern_opt(callable.owner_type.as_deref()),
                implements_str: pool.intern_opt(callable.implements.as_deref()),
                c_abi_export_str: pool.intern_opt(callable.c_abi_export.as_deref()),
                flags,
                optional_params: callable.optional_params,
                params_start,
                params_len,
                returns_start,
                returns_len,
                start_line: callable.span.start_line,
                end_line: callable.span.end_line,
                start_byte: callable.span.start_byte,
                end_byte: callable.span.end_byte,
                superseded_at: callable.superseded_at.unwrap_or(0),
            });
        }
        let callables_len = u32::try_from(file.hir.callables.len()).unwrap_or(u32::MAX);

        let imports_start = u32::try_from(import_rows.len()).unwrap_or(u32::MAX);
        for (iidx, imp) in file.hir.imports.iter().enumerate() {
            let res_opt = file
                .import_resolutions
                .get(iidx)
                .and_then(|opt| opt.as_deref());
            let mut iflags = 0_u32;
            if imp.is_glob {
                iflags |= 1_u32;
            }
            if imp.is_private {
                iflags |= 2_u32;
            }
            if imp.yields_to_package {
                iflags |= 4_u32;
            }
            import_rows.push(SkeletonImportRow {
                file_id,
                path_str: pool.intern(&imp.path),
                symbol_str: pool.intern_opt(imp.symbol.as_deref()),
                alias_str: pool.intern_opt(imp.alias.as_deref()),
                resolution_str: pool.intern_opt(res_opt),
                flags: iflags,
                start_line: imp.span.start_line,
                end_line: imp.span.end_line,
            });
        }
        let imports_len = u32::try_from(file.hir.imports.len()).unwrap_or(u32::MAX);

        let mut fflags = 0_u32;
        if file.is_test {
            fflags |= 1_u32;
        }
        if file.hir.is_module {
            fflags |= 1_u32 << 1_u32;
        }
        if file.flags.nested_simple_names {
            fflags |= 1_u32 << 2_u32;
        }
        if file.flags.dir_visible {
            fflags |= 1_u32 << 3_u32;
        }
        if file.flags.overloading {
            fflags |= 1_u32 << 4_u32;
        }
        if file.flags.locals_type_earlier_uses {
            fflags |= 1_u32 << 5_u32;
        }
        let sub_bits = match file.subtyping {
            Subtyping::Structural => 0_u32,
            Subtyping::Nominal => 1_u32,
            Subtyping::StructuralIdentical => 2_u32,
        };
        fflags |= sub_bits << 6_u32;

        file_rows.push(SkeletonFileRow {
            file_id,
            rel_path_str: pool.intern(&file.rel_path),
            language_id_str: pool.intern(file.language_id),
            package_str: pool.intern_opt(file.hir.package.as_deref()),
            module_str: pool.intern_opt(file.module.as_deref()),
            flags: fflags,
            types_start,
            types_len,
            callables_start,
            callables_len,
            imports_start,
            imports_len,
        });
    }

    let mut writer = FlatArchiveWriter::new();
    writer.push_slice(TAG_SKEL_FILES, &file_rows);
    writer.push_slice(TAG_SKEL_TYPES, &type_rows);
    writer.push_slice(TAG_SKEL_CALLABLES, &callable_rows);
    writer.push_slice(TAG_SKEL_IMPORTS, &import_rows);
    writer.push_slice(TAG_SKEL_TYPE_STRS, &type_strs);
    writer.push_string_pool(TAG_STR_OFFSETS, TAG_STR_BYTES, &pool);
    if let Some(int) = interner {
        let flat = int.export_flat();
        writer.push_slice(TAG_SKEL_INT_OFFSETS, &flat.offsets);
        writer.push_bytes(TAG_SKEL_INT_BYTES, &flat.bytes);
        writer.push_slice(TAG_SKEL_INT_HASHES, &flat.hashes);
        writer.push_slice(TAG_SKEL_INT_BUCKETS, &flat.packed_buckets);
    }
    writer.write_atomic(path)
}

/// Maps a known language identifier string to its `&'static str`.
fn intern_static_lang_id(id: &str) -> &'static str {
    match id {
        "go" => "go",
        "rust" => "rust",
        "python" => "python",
        "java" => "java",
        "typescript" => "typescript",
        "tsx" => "tsx",
        "javascript" => "javascript",
        "jsx" => "jsx",
        "cpp" => "cpp",
        "starlark" => "starlark",
        "proto" => "proto",
        "swift" => "swift",
        "zig" => "zig",
        _ => "",
    }
}

/// Encodes [`TypeKind`] into a `u32`.
const fn encode_type_kind(kind: TypeKind) -> u32 {
    match kind {
        TypeKind::Struct => 0,
        TypeKind::Class => 1,
        TypeKind::Interface => 2,
        TypeKind::Enum => 3,
        TypeKind::Alias => 4,
    }
}

/// Decodes [`TypeKind`] from a `u32`.
const fn decode_type_kind(val: u32) -> TypeKind {
    match val {
        1 => TypeKind::Class,
        2 => TypeKind::Interface,
        3 => TypeKind::Enum,
        4 => TypeKind::Alias,
        _ => TypeKind::Struct,
    }
}

/// Encodes [`CallableKind`] into 3 bits.
const fn encode_callable_kind(kind: CallableKind) -> u32 {
    match kind {
        CallableKind::Function => 0,
        CallableKind::Method => 1,
        CallableKind::Constructor => 2,
        CallableKind::Macro => 3,
    }
}

/// Decodes [`CallableKind`] from 3 bits.
const fn decode_callable_kind(val: u32) -> CallableKind {
    match val {
        1 => CallableKind::Method,
        2 => CallableKind::Constructor,
        3 => CallableKind::Macro,
        _ => CallableKind::Function,
    }
}

/// Encodes [`Visibility`] into 2 bits.
const fn encode_visibility(vis: Visibility) -> u32 {
    match vis {
        Visibility::Unknown => 0,
        Visibility::File => 1,
        Visibility::Module => 2,
        Visibility::Public => 3,
    }
}

/// Decodes [`Visibility`] from 2 bits.
const fn decode_visibility(val: u32) -> Visibility {
    match val {
        1 => Visibility::File,
        2 => Visibility::Module,
        3 => Visibility::Public,
        _ => Visibility::Unknown,
    }
}

// ---------------------------------------------------------------------------
// Auto-scaled 16-32 MiB sharded mmap resolved-graph cache (`res_XX.uhdm`)
// ---------------------------------------------------------------------------

/// Target byte size per incremental cache shard (~16-24 MiB, within the 16-32 MiB band).
pub(crate) const TARGET_SHARD_BYTES: usize = 16 * 1024 * 1024;

/// Maximum number of incremental shards for both `symtab` and `res`.
pub(crate) const MAX_GRAPH_SHARDS: usize = 32;

/// Binary schema version for `res_XX.uhdm` and `res_overrides.uhdm`.
pub(crate) const RES_SHARD_SCHEMA_VERSION: u32 = 7;

/// Flat opaque external chain steps (`&[u32]`, [`OPAQUE_ROW_WORDS`] words each). Absent when
/// the shard has none.
const TAG_RES_OPAQUE: u32 = 208;

/// Section tags for sharded resolved-graph `.uhdm` archives.
const TAG_RES_META: u32 = 201;
/// Flat resolved edges (`&[ResEdgeRow]`).
const TAG_RES_EDGES: u32 = 202;
/// Flat external hits (`&[ResExtRow]`).
const TAG_RES_EXTS: u32 = 203;
/// Flat unresolved calls (`&[ResUnresRow]`).
const TAG_RES_UNRES: u32 = 204;
/// Flat generated-service edges (`&[ResEdgeRow]`) stored inside `res_overrides.uhdm`.
const TAG_RES_GEN_EDGES: u32 = 205;
/// String pool offsets for `res_XX.uhdm`.
const TAG_RES_STR_OFFSETS: u32 = 206;
/// String pool UTF-8 bytes for `res_XX.uhdm`.
const TAG_RES_STR_BYTES: u32 = 207;

/// Computes an auto-scaled shard count in `1..=MAX_GRAPH_SHARDS` targeting ~16-32 MiB per
/// symbol-table shard while ensuring multi-core parallelism on medium and large workspaces.
#[must_use]
pub(crate) fn compute_num_shards(index: &Workspace) -> usize {
    if index.files.is_empty() {
        return 1;
    }
    let est_bytes = index
        .files
        .len()
        .saturating_mul(500)
        .saturating_add(index.callables.len().saturating_mul(300))
        .saturating_add(index.types.len().saturating_mul(320));
    let min_shards = if index.files.len() >= 1024 { 4 } else { 1 };
    let desired = est_bytes
        .div_ceil(TARGET_SHARD_BYTES)
        .clamp(min_shards, MAX_GRAPH_SHARDS);
    desired.min(index.files.len())
}

/// Maps `file_idx` in `0..file_count` to its contiguous shard index in `0..num_shards`.
#[must_use]
pub(crate) fn shard_for_file(file_idx: usize, file_count: usize, num_shards: usize) -> usize {
    let shard_count = num_shards.max(1);
    if file_count == 0 {
        return 0;
    }
    let per_shard = file_count.div_ceil(shard_count).max(1);
    file_idx
        .checked_div(per_shard)
        .unwrap_or(0)
        .min(shard_count.saturating_sub(1))
}

/// Returns the contiguous `file_start..file_end` range owned by `shard_idx` in `0..num_shards`.
#[must_use]
pub(crate) fn shard_file_range(
    shard_idx: usize,
    file_count: usize,
    num_shards: usize,
) -> Range<usize> {
    let n = num_shards.max(1);
    let per_shard = file_count.div_ceil(n).max(1);
    let start = shard_idx.saturating_mul(per_shard).min(file_count);
    let end = if shard_idx.saturating_add(1) == n {
        file_count
    } else {
        start.saturating_add(per_shard).min(file_count)
    };
    start..end
}

/// Returns the path to resolution shard `shard_idx` (`res_XX.uhdm`).
#[must_use]
pub(crate) fn res_shard_path(repo_dir: &Path, shard_idx: usize) -> PathBuf {
    repo_dir.join(format!("res_{shard_idx:02}.uhdm"))
}

/// Returns the path to the resolution overrides/generated archive (`res_overrides.uhdm`).
#[must_use]
pub(crate) fn res_overrides_path(repo_dir: &Path) -> PathBuf {
    repo_dir.join("res_overrides.uhdm")
}

/// Packs `(dispatch, possible)` into a `u32` for [`ResEdgeRow`].
#[expect(
    clippy::little_endian_bytes,
    reason = "explicit little-endian wire encoding for .uhdm POD rows"
)]
const fn pack_res_edge_tags(dispatch: DispatchKind, possible: Option<PossibleReason>) -> u32 {
    u32::from_le_bytes([encode_dispatch(dispatch), encode_reason(possible), 0, 0])
}

/// Decodes a [`ResEdgeRow`] into a [`ResolvedEdge`].
#[expect(
    clippy::little_endian_bytes,
    reason = "explicit little-endian wire decoding for .uhdm POD rows"
)]
#[inline]
const fn decode_res_edge_row(row: ResEdgeRow) -> ResolvedEdge {
    let [d_byte, r_byte, _, _] = row.tags.to_le_bytes();
    ResolvedEdge {
        from: CallableId(row.from_callable),
        to: CallableId(row.to_callable),
        dispatch: decode_dispatch(d_byte),
        line: row.line,
        possible: decode_reason(r_byte),
    }
}

/// Packs `(ExternalKind, Option<PossibleReason>, DispatchKind)` into a `u32` for [`ResExtRow`].
#[expect(
    clippy::little_endian_bytes,
    reason = "explicit little-endian wire encoding for .uhdm POD rows"
)]
const fn pack_res_ext_tags(
    kind: ExternalKind,
    possible: Option<PossibleReason>,
    dispatch: DispatchKind,
) -> u32 {
    u32::from_le_bytes([
        encode_ext_kind_u8(kind),
        encode_reason(possible),
        encode_dispatch(dispatch),
        0,
    ])
}

/// Decodes `(ExternalKind, Option<PossibleReason>, DispatchKind)` from [`ResExtRow::tags`].
#[expect(
    clippy::little_endian_bytes,
    reason = "explicit little-endian wire decoding for .uhdm POD rows"
)]
#[inline]
fn decode_res_ext_tags(tags: u32) -> (ExternalKind, Option<PossibleReason>, DispatchKind) {
    let [k_byte, r_byte, d_byte, _] = tags.to_le_bytes();
    (
        decode_ext_kind(u32::from(k_byte)),
        decode_reason(r_byte),
        decode_dispatch(d_byte),
    )
}

/// Returns `true` if an external boundary of `kind` should be retained under `boundaries`.
///
/// The one definition of what a `--boundaries` mode keeps: the uncached pipeline
/// (`pipeline::filter_boundaries`) and every cached decoder go through it, so they cannot
/// disagree. `third-party` keeps `dependency` boundaries only (not `interface` or `generated`
/// ones, which are workspace declarations).
#[inline]
pub(crate) const fn keep_ext_kind(kind: ExternalKind, boundaries: BoundaryMode) -> bool {
    match boundaries {
        BoundaryMode::All => true,
        BoundaryMode::ThirdParty => matches!(kind, ExternalKind::Dependency),
        BoundaryMode::None => false,
    }
}

/// Zero-copy `mmap`-backed resolved-graph shard (`res_XX.uhdm`).
#[derive(Debug)]
pub(crate) struct MmapResShard {
    /// Underlying validated `.uhdm` archive.
    archive: FlatArchive,
}

impl MmapResShard {
    /// Opens `res_XX.uhdm` via `mmap` if it carries `seal` (see `cache::StateKeys`).
    #[must_use]
    pub(crate) fn open(
        path: &Path,
        expected_idx: usize,
        expected_num_shards: usize,
        seal: Seal,
    ) -> Option<Self> {
        let archive = FlatArchive::open_sealed(path, seal).ok()?;
        let meta = *archive
            .section_slice::<ResShardMetaRow>(TAG_RES_META)?
            .first()?;
        if meta.schema_version != RES_SHARD_SCHEMA_VERSION
            || meta.flags != 0
            || u32_to_usize(meta.shard_idx) != expected_idx
            || u32_to_usize(meta.num_shards) != expected_num_shards
        {
            return None;
        }
        // Validate presence of all required sections up front.
        let _edges = archive.section_slice::<ResEdgeRow>(TAG_RES_EDGES)?;
        let _exts = archive.section_slice::<ResExtRow>(TAG_RES_EXTS)?;
        let _unres = archive.section_slice::<ResUnresRow>(TAG_RES_UNRES)?;
        let _pool = archive.string_pool(TAG_RES_STR_OFFSETS, TAG_RES_STR_BYTES)?;
        Some(Self { archive })
    }

    /// Returns zero-copy resolved edge rows directly from `mmap` pages.
    #[must_use]
    pub(crate) fn edges(&self) -> &[ResEdgeRow] {
        self.archive
            .section_slice::<ResEdgeRow>(TAG_RES_EDGES)
            .unwrap_or(&[])
    }

    /// Returns zero-copy external hit rows directly from `mmap` pages.
    #[must_use]
    pub(crate) fn externals(&self) -> &[ResExtRow] {
        self.archive
            .section_slice::<ResExtRow>(TAG_RES_EXTS)
            .unwrap_or(&[])
    }

    /// Returns zero-copy unresolved call rows directly from `mmap` pages.
    #[must_use]
    pub(crate) fn unresolved(&self) -> &[ResUnresRow] {
        self.archive
            .section_slice::<ResUnresRow>(TAG_RES_UNRES)
            .unwrap_or(&[])
    }

    /// Returns the zero-copy string pool view over the mapped pages.
    #[must_use]
    pub(crate) fn strings(&self) -> Option<StringPoolView<'_>> {
        self.archive
            .string_pool(TAG_RES_STR_OFFSETS, TAG_RES_STR_BYTES)
    }

    /// Decodes this shard's opaque external chain steps (`TAG_RES_OPAQUE`), keeping those
    /// `keep` accepts by kind.
    fn opaque(
        &self,
        pool: StringPoolView<'_>,
        keep: impl Fn(ExternalKind) -> bool,
    ) -> Vec<OpaqueChain> {
        self.archive
            .section_slice::<u32>(TAG_RES_OPAQUE)
            .map_or_else(Vec::new, |words| decode_opaque_words(words, pool, keep))
    }

    /// Decodes this shard into an owned [`ResolutionShard`] (used only for dirty shards).
    #[must_use]
    pub(crate) fn decode_to_shard(&self) -> ResolutionShard {
        let Some(pool) = self.strings() else {
            return ResolutionShard::default();
        };
        let edge_rows = self.edges();
        let mut edges = Vec::with_capacity(edge_rows.len());
        for &row in edge_rows {
            edges.push(decode_res_edge_row(row));
        }
        let ext_rows = self.externals();
        let mut externals = Vec::with_capacity(ext_rows.len());
        for &row in ext_rows {
            let (kind, possible, dispatch) = decode_res_ext_tags(row.tags);
            externals.push(ExternalHit {
                from: CallableId(row.from_callable),
                id: pool.get(row.id_str).to_owned(),
                kind,
                origin: pool.get(row.origin_str).to_owned(),
                target: pool.get(row.target_str).to_owned(),
                line: row.line,
                dispatch,
                possible,
            });
        }
        let unres_rows = self.unresolved();
        let mut unresolved = Vec::with_capacity(unres_rows.len());
        for &row in unres_rows {
            unresolved.push(UnresolvedCall {
                file: pool.get(row.file_str).to_owned(),
                line: row.line,
                expression: pool.get(row.expr_str).to_owned(),
                reason: pool.get(row.reason_str).to_owned(),
            });
        }
        ResolutionShard {
            edges,
            externals,
            unresolved,
            opaque: self.opaque(pool, |_| true),
        }
    }

    /// Decodes this shard directly into filtered `(edges, externals, unresolved)` for assembly.
    #[must_use]
    pub(crate) fn decode_filtered(&self, boundaries: BoundaryMode) -> ResolutionShard {
        let Some(pool) = self.strings() else {
            return ResolutionShard::default();
        };
        let edge_rows = self.edges();
        let mut edges = Vec::with_capacity(edge_rows.len());
        for &row in edge_rows {
            edges.push(decode_res_edge_row(row));
        }
        let ext_rows = self.externals();
        let mut externals = if boundaries == BoundaryMode::None {
            Vec::new()
        } else {
            Vec::with_capacity(ext_rows.len())
        };
        if boundaries != BoundaryMode::None {
            for &row in ext_rows {
                let (kind, possible, dispatch) = decode_res_ext_tags(row.tags);
                if !keep_ext_kind(kind, boundaries) {
                    continue;
                }
                externals.push(ExternalHit {
                    from: CallableId(row.from_callable),
                    id: pool.get(row.id_str).to_owned(),
                    kind,
                    origin: pool.get(row.origin_str).to_owned(),
                    target: pool.get(row.target_str).to_owned(),
                    line: row.line,
                    dispatch,
                    possible,
                });
            }
        }
        let unres_rows = self.unresolved();
        let mut unresolved = Vec::with_capacity(unres_rows.len());
        for &row in unres_rows {
            unresolved.push(UnresolvedCall {
                file: pool.get(row.file_str).to_owned(),
                line: row.line,
                expression: pool.get(row.expr_str).to_owned(),
                reason: pool.get(row.reason_str).to_owned(),
            });
        }
        ResolutionShard {
            edges,
            externals,
            unresolved,
            opaque: self.opaque(pool, |kind| keep_ext_kind(kind, boundaries)),
        }
    }
}

/// Words per [`OpaqueChain`] in a flat `u32` section (`TAG_RES_OPAQUE`, `TAG_DAG_OPAQUE`):
/// `file_str, line, expression_str, head_str, kind, calls`.
const OPAQUE_ROW_WORDS: usize = 6;

/// Decodes the [`OpaqueChain`]s of a flat `u32` section whose strings are in `pool`, keeping
/// those `keep` accepts by kind. A trailing partial row is ignored.
fn decode_opaque_words(
    words: &[u32],
    pool: StringPoolView<'_>,
    keep: impl Fn(ExternalKind) -> bool,
) -> Vec<OpaqueChain> {
    words
        .as_chunks::<OPAQUE_ROW_WORDS>()
        .0
        .iter()
        .filter_map(
            |&[file_str, line, expression_str, head_str, kind_bits, calls]| {
                let kind = decode_ext_kind(kind_bits & 0xf_u32);
                keep(kind).then(|| OpaqueChain {
                    file: pool.get(file_str).to_owned(),
                    line,
                    expression: pool.get(expression_str).to_owned(),
                    head: pool.get(head_str).to_owned(),
                    kind,
                    calls,
                })
            },
        )
        .collect()
}

/// Zero-copy `mmap`-backed overrides & generated-service edges archive (`res_overrides.uhdm`).
#[derive(Debug)]
pub(crate) struct MmapResOverrides {
    /// Underlying validated `.uhdm` archive.
    archive: FlatArchive,
    /// Validated metadata row.
    meta: ResShardMetaRow,
}

impl MmapResOverrides {
    /// Opens `res_overrides.uhdm` via `mmap` if it carries `seal` (see `cache::StateKeys`).
    #[must_use]
    pub(crate) fn open(path: &Path, seal: Seal) -> Option<Self> {
        let archive = FlatArchive::open_sealed(path, seal).ok()?;
        let meta = *archive
            .section_slice::<ResShardMetaRow>(TAG_RES_META)?
            .first()?;
        let num_shards = u32_to_usize(meta.num_shards);
        if meta.schema_version != RES_SHARD_SCHEMA_VERSION
            || meta.flags != 1
            || num_shards == 0
            || num_shards > MAX_GRAPH_SHARDS
        {
            return None;
        }
        let _ovr = archive.section_slice::<ResEdgeRow>(TAG_RES_EDGES)?;
        let _gen = archive.section_slice::<ResEdgeRow>(TAG_RES_GEN_EDGES)?;
        Some(Self { archive, meta })
    }

    /// Returns the total shard count recorded in the overrides archive.
    #[must_use]
    pub(crate) fn num_shards(&self) -> usize {
        u32_to_usize(self.meta.num_shards)
    }

    /// Returns zero-copy override edge rows.
    #[must_use]
    pub(crate) fn override_edges(&self) -> &[ResEdgeRow] {
        self.archive
            .section_slice::<ResEdgeRow>(TAG_RES_EDGES)
            .unwrap_or(&[])
    }

    /// Returns zero-copy proto-generated service edge rows.
    #[must_use]
    pub(crate) fn generated_edges(&self) -> &[ResEdgeRow] {
        self.archive
            .section_slice::<ResEdgeRow>(TAG_RES_GEN_EDGES)
            .unwrap_or(&[])
    }

    /// Decodes override + generated-service edges, refreshing `line` from `index.callables`
    /// whenever the callable the line belongs to is in `dirty_files`: an override edge's line
    /// is the overridden declaration's (`edge.from`, see `chain_override_edges`), and a
    /// generated edge's the first line of the rpc, or of the checked-in stub method, it leaves
    /// (`edge.from` too). Returns `(overrides, generated, any_changed)`.
    #[must_use]
    pub(crate) fn decode_and_refresh(
        &self,
        index: Option<&Workspace>,
        dirty_files: Option<&FxHashSet<FileId>>,
    ) -> (Vec<ResolvedEdge>, Vec<ResolvedEdge>, bool) {
        let mut any_changed = false;
        let decode_slice = |rows: &[ResEdgeRow],
                            line_owner: fn(&ResolvedEdge) -> CallableId,
                            changed: &mut bool|
         -> Vec<ResolvedEdge> {
            let mut out = Vec::with_capacity(rows.len());
            for &row in rows {
                let mut edge = decode_res_edge_row(row);
                if let (Some(ws), Some(dirty)) = (index, dirty_files)
                    && let Some(owner) = ws.callables.get(line_owner(&edge).idx())
                    && dirty.contains(&owner.file_id)
                {
                    let new_line = owner.span.start_line;
                    if edge.line != new_line {
                        edge.line = new_line;
                        *changed = true;
                    }
                }
                out.push(edge);
            }
            out
        };
        let overrides = decode_slice(self.override_edges(), |edge| edge.from, &mut any_changed);
        let generated = decode_slice(self.generated_edges(), |edge| edge.from, &mut any_changed);
        (overrides, generated, any_changed)
    }
}

/// Slot holding either a zero-copy `mmap`-ed resolution shard or a freshly spliced dirty shard.
pub(crate) enum ResShardSlot {
    /// Unchanged shard backed directly by OS `mmap` pages.
    Mapped(MmapResShard),
    /// Dirty shard spliced in memory for the edited files.
    Owned(ResolutionShard),
}

/// Saves one [`ResolutionShard`] to an 8-byte-aligned `.uhdm` archive atomically, sealed with
/// `seal`.
pub(crate) fn save_res_shard_mmap(
    path: &Path,
    shard_idx: usize,
    num_shards: usize,
    file_range: Range<usize>,
    shard: &ResolutionShard,
    seal: Seal,
) -> io::Result<()> {
    let meta = [ResShardMetaRow {
        schema_version: RES_SHARD_SCHEMA_VERSION,
        shard_idx: u32::try_from(shard_idx).unwrap_or(u32::MAX),
        num_shards: u32::try_from(num_shards).unwrap_or(u32::MAX),
        file_start: u32::try_from(file_range.start).unwrap_or(u32::MAX),
        file_end: u32::try_from(file_range.end).unwrap_or(u32::MAX),
        flags: 0,
    }];
    let mut edge_rows = Vec::with_capacity(shard.edges.len());
    for edge in &shard.edges {
        edge_rows.push(ResEdgeRow {
            from_callable: edge.from.0,
            to_callable: edge.to.0,
            line: edge.line,
            tags: pack_res_edge_tags(edge.dispatch, edge.possible),
        });
    }
    let mut pool = StringPoolBuilder::with_capacity(
        shard
            .externals
            .len()
            .saturating_add(shard.unresolved.len())
            .saturating_mul(2),
        shard
            .externals
            .len()
            .saturating_add(shard.unresolved.len())
            .saturating_mul(48),
    );
    let mut ext_rows = Vec::with_capacity(shard.externals.len());
    for hit in &shard.externals {
        ext_rows.push(ResExtRow {
            from_callable: hit.from.0,
            id_str: pool.intern(&hit.id),
            origin_str: pool.intern(&hit.origin),
            target_str: pool.intern(&hit.target),
            line: hit.line,
            tags: pack_res_ext_tags(hit.kind, hit.possible, hit.dispatch),
        });
    }
    let mut unres_rows = Vec::with_capacity(shard.unresolved.len());
    for call in &shard.unresolved {
        unres_rows.push(ResUnresRow {
            file_str: pool.intern(&call.file),
            line: call.line,
            expr_str: pool.intern(&call.expression),
            reason_str: pool.intern(&call.reason),
        });
    }
    let mut opaque_words: Vec<u32> =
        Vec::with_capacity(shard.opaque.len().saturating_mul(OPAQUE_ROW_WORDS));
    for chain in &shard.opaque {
        opaque_words.push(pool.intern(&chain.file));
        opaque_words.push(chain.line);
        opaque_words.push(pool.intern(&chain.expression));
        opaque_words.push(pool.intern(&chain.head));
        opaque_words.push(u32::from(encode_ext_kind_u8(chain.kind)));
        opaque_words.push(chain.calls);
    }

    let mut writer = FlatArchiveWriter::new();
    writer.push_slice(TAG_RES_META, &meta);
    writer.push_slice(TAG_RES_EDGES, &edge_rows);
    writer.push_slice(TAG_RES_EXTS, &ext_rows);
    writer.push_slice(TAG_RES_UNRES, &unres_rows);
    if !opaque_words.is_empty() {
        writer.push_slice(TAG_RES_OPAQUE, &opaque_words);
    }
    writer.push_string_pool(TAG_RES_STR_OFFSETS, TAG_RES_STR_BYTES, &pool);
    writer.write_sealed_atomic(path, seal)
}

/// Saves override edges and proto-generated service edges to `res_overrides.uhdm` atomically,
/// sealed with `seal`.
pub(crate) fn save_res_overrides_mmap(
    path: &Path,
    num_shards: usize,
    file_count: usize,
    overrides: &[ResolvedEdge],
    generated: &[ResolvedEdge],
    seal: Seal,
) -> io::Result<()> {
    let meta = [ResShardMetaRow {
        schema_version: RES_SHARD_SCHEMA_VERSION,
        shard_idx: 0,
        num_shards: u32::try_from(num_shards).unwrap_or(u32::MAX),
        file_start: 0,
        file_end: u32::try_from(file_count).unwrap_or(u32::MAX),
        flags: 1,
    }];
    let encode_rows = |edges: &[ResolvedEdge]| -> Vec<ResEdgeRow> {
        let mut rows = Vec::with_capacity(edges.len());
        for edge in edges {
            rows.push(ResEdgeRow {
                from_callable: edge.from.0,
                to_callable: edge.to.0,
                line: edge.line,
                tags: pack_res_edge_tags(edge.dispatch, edge.possible),
            });
        }
        rows
    };
    let ovr_rows = encode_rows(overrides);
    let gen_rows = encode_rows(generated);
    let mut writer = FlatArchiveWriter::new();
    writer.push_slice(TAG_RES_META, &meta);
    writer.push_slice(TAG_RES_EDGES, &ovr_rows);
    writer.push_slice(TAG_RES_GEN_EDGES, &gen_rows);
    writer.write_sealed_atomic(path, seal)
}

/// Opens `res_overrides.uhdm` (which must carry `overrides_seal`) and all `res_00..NN.uhdm`
/// shards (each of which must carry `shard_seal(idx, num_shards)`) via zero-copy `mmap`.
#[must_use]
pub(crate) fn open_res_shards_mmap<F>(
    repo_dir: &Path,
    overrides_seal: Seal,
    shard_seal: F,
) -> Option<(Vec<MmapResShard>, MmapResOverrides)>
where
    F: Fn(usize, usize) -> Seal,
{
    let overrides = MmapResOverrides::open(&res_overrides_path(repo_dir), overrides_seal)?;
    let num_shards = overrides.num_shards();
    let mut shards = Vec::with_capacity(num_shards);
    for s_idx in 0..num_shards {
        let shard = MmapResShard::open(
            &res_shard_path(repo_dir, s_idx),
            s_idx,
            num_shards,
            shard_seal(s_idx, num_shards),
        )?;
        shards.push(shard);
    }
    Some((shards, overrides))
}

/// Assembles a filtered [`ResolutionOutput`] from mixed `mmap`-ed clean shards and owned dirty
/// shards, decoding clean shards in parallel across CPU cores.
#[must_use]
pub(crate) fn assemble_resolution_from_slots(
    slots: Vec<ResShardSlot>,
    overrides: Vec<ResolvedEdge>,
    generated: Vec<ResolvedEdge>,
    boundaries: BoundaryMode,
) -> ResolutionOutput {
    let workers = thread::available_parallelism().map_or(1, NonZeroUsize::get);
    let decode_slot = |slot: ResShardSlot| match slot {
        ResShardSlot::Mapped(mapped) => mapped.decode_filtered(boundaries),
        ResShardSlot::Owned(mut owned) => {
            match boundaries {
                BoundaryMode::None => {
                    owned.externals.clear();
                    owned.opaque.clear();
                }
                BoundaryMode::ThirdParty => {
                    owned
                        .externals
                        .retain(|hit| keep_ext_kind(hit.kind, boundaries));
                    owned
                        .opaque
                        .retain(|chain| chain.kind == ExternalKind::Dependency);
                }
                BoundaryMode::All => {}
            }
            owned
        }
    };
    let decoded: Vec<ResolutionShard> = if slots.len() > 1 && workers > 1 {
        thread::scope(|scope| {
            let handles: Vec<_> = slots
                .into_iter()
                .map(|slot| scope.spawn(move || decode_slot(slot)))
                .collect();
            handles
                .into_iter()
                .filter_map(|handle| handle.join().ok())
                .collect()
        })
    } else {
        slots.into_iter().map(decode_slot).collect()
    };

    let edge_cap = decoded
        .iter()
        .map(|shard| shard.edges.len())
        .sum::<usize>()
        .saturating_add(overrides.len())
        .saturating_add(generated.len());
    let ext_cap: usize = decoded.iter().map(|shard| shard.externals.len()).sum();
    let unres_cap: usize = decoded.iter().map(|shard| shard.unresolved.len()).sum();
    let mut out = ResolutionOutput::default();
    out.edges.reserve(edge_cap);
    out.externals.reserve(ext_cap);
    out.unresolved.reserve(unres_cap);
    // Keep generated-service edges first (matching `resolve_all` order), then per-file shards,
    // then overrides.
    out.edges.extend(generated);
    for mut shard in decoded {
        out.edges.append(&mut shard.edges);
        out.externals.append(&mut shard.externals);
        out.unresolved.append(&mut shard.unresolved);
        out.opaque.append(&mut shard.opaque);
    }
    out.edges.extend(overrides);
    out
}

// ---------------------------------------------------------------------------
// Auto-scaled 16-32 MiB sharded mmap symbol-table cache (`symtab_XX.uhdm`)
// ---------------------------------------------------------------------------

/// Binary schema version for `symtab_XX.uhdm` and `symtab_tables.uhdm`.
pub(crate) const SYMTAB_SHARD_SCHEMA_VERSION: u32 = 15;

/// Section tags for sharded symbol-table `.uhdm` archives.
const TAG_SYMTAB_META: u32 = 301;
/// Flat file rows (`&[SymtabFileRow]`).
const TAG_SYMTAB_FILES: u32 = 302;
/// Flat import rows (`&[SymtabImportRow]`).
const TAG_SYMTAB_IMPORTS: u32 = 303;
/// Flat module declaration rows (`&[SymtabModDeclRow]`).
const TAG_SYMTAB_MOD_DECLS: u32 = 304;
/// Flat default export member rows (`&[SymtabExportMemberRow]`).
const TAG_SYMTAB_EXPORTS: u32 = 305;
/// Flat callable rows (`&[SymtabCallableRow]`).
const TAG_SYMTAB_CALLABLES: u32 = 306;
/// Flat type rows (`&[SymtabTypeRow]`).
const TAG_SYMTAB_TYPES: u32 = 307;
/// Flat field rows (`&[SymtabFieldRow]`).
const TAG_SYMTAB_FIELDS: u32 = 308;
/// Flat method signature rows (`&[SymtabMethodSigRow]`).
const TAG_SYMTAB_METHOD_SIGS: u32 = 309;
/// Flat nested list range rows (`&[SymtabRangeRow]`).
const TAG_SYMTAB_RANGES: u32 = 310;
/// Flat string-ID list (`&[u32]`).
const TAG_SYMTAB_STR_LISTS: u32 = 311;
/// Flat `u32` list for `mod_files` (`&[u32]`, `NO_STR` = `None`).
const TAG_SYMTAB_U32_LISTS: u32 = 312;
/// Compact raw bytes for `ReturnedValue` and `Field::value` payloads.
const TAG_SYMTAB_EXTRA_BYTES: u32 = 313;
/// String pool offsets (`&[u32]`).
const TAG_SYMTAB_STR_OFFSETS: u32 = 314;
/// String pool UTF-8 bytes (`&[u8]`).
const TAG_SYMTAB_STR_BYTES: u32 = 315;
/// Flat `StringInterner` offsets (`&[u32]`) in `symtab_tables.uhdm`.
const TAG_SYMTAB_INT_OFFSETS: u32 = 316;
/// Flat `StringInterner` UTF-8 bytes (`&[u8]`) in `symtab_tables.uhdm`.
const TAG_SYMTAB_INT_BYTES: u32 = 317;
/// Flat `StringInterner` cached hashes (`&[u64]`) in `symtab_tables.uhdm`.
const TAG_SYMTAB_INT_HASHES: u32 = 318;
/// Flat `StringInterner` packed open-addressing buckets (`&[u64]`) in `symtab_tables.uhdm`.
const TAG_SYMTAB_INT_BUCKETS: u32 = 319;
/// Encoded global workspace resolution tables blob in `symtab_tables.uhdm`.
const TAG_SYMTAB_TABLES_BLOB: u32 = 320;

/// Returns the path to symbol-table shard `shard_idx` (`symtab_XX.uhdm`).
#[must_use]
pub(crate) fn symtab_shard_path(repo_dir: &Path, shard_idx: usize) -> PathBuf {
    repo_dir.join(format!("symtab_{shard_idx:02}.uhdm"))
}

/// Returns the path to the global symbol-table archive (`symtab_tables.uhdm`).
#[must_use]
pub(crate) fn symtab_tables_path(repo_dir: &Path) -> PathBuf {
    repo_dir.join("symtab_tables.uhdm")
}

/// Zero-copy `mmap`-backed global symbol-table tables archive (`symtab_tables.uhdm`).
#[derive(Debug)]
pub(crate) struct MmapSymtabTables {
    /// Underlying validated `.uhdm` archive.
    archive: FlatArchive,
    /// Validated metadata row.
    meta: SymtabShardMetaRow,
}

impl MmapSymtabTables {
    /// Opens `symtab_tables.uhdm` via `mmap` if it carries `seal` (see `cache::StateKeys`).
    #[must_use]
    pub(crate) fn open(path: &Path, seal: Seal) -> Option<Self> {
        let archive = FlatArchive::open_sealed(path, seal).ok()?;
        let meta = *archive
            .section_slice::<SymtabShardMetaRow>(TAG_SYMTAB_META)?
            .first()?;
        let num_shards = u32_to_usize(meta.num_shards);
        if meta.schema_version != SYMTAB_SHARD_SCHEMA_VERSION
            || meta.flags != 1
            || num_shards == 0
            || num_shards > MAX_GRAPH_SHARDS
        {
            return None;
        }
        let _blob = archive.section_bytes(TAG_SYMTAB_TABLES_BLOB)?;
        Some(Self { archive, meta })
    }

    /// Returns the total number of `symtab_XX.uhdm` shards.
    #[must_use]
    pub(crate) fn num_shards(&self) -> usize {
        u32_to_usize(self.meta.num_shards)
    }

    /// Restores the persisted flat [`StringInterner`] via bulk O(n) memcpy (zero rehashing).
    #[must_use]
    pub(crate) fn load_interner(&self) -> Option<StringInterner> {
        let offsets = self.archive.section_slice::<u32>(TAG_SYMTAB_INT_OFFSETS)?;
        let bytes = self.archive.section_bytes(TAG_SYMTAB_INT_BYTES)?;
        let hashes = self.archive.section_slice::<u64>(TAG_SYMTAB_INT_HASHES)?;
        let buckets = self.archive.section_slice::<u64>(TAG_SYMTAB_INT_BUCKETS)?;
        StringInterner::from_flat(bytes.to_vec(), offsets, hashes.to_vec(), buckets)
    }

    /// Returns the zero-copy raw byte slice for the remaining workspace tables.
    #[must_use]
    pub(crate) fn tables_blob(&self) -> &[u8] {
        self.archive
            .section_bytes(TAG_SYMTAB_TABLES_BLOB)
            .unwrap_or(&[])
    }
}

/// Saves `symtab_tables.uhdm` with flat zero-rehash `StringInterner` + global tables blob,
/// sealed with `seal`.
pub(crate) fn save_symtab_tables_mmap(
    path: &Path,
    num_shards: usize,
    file_count: usize,
    interner: &StringInterner,
    tables_blob: &[u8],
    seal: Seal,
) -> io::Result<()> {
    let meta = [SymtabShardMetaRow {
        schema_version: SYMTAB_SHARD_SCHEMA_VERSION,
        shard_idx: 0,
        num_shards: u32::try_from(num_shards).unwrap_or(u32::MAX),
        file_start: 0,
        file_end: u32::try_from(file_count).unwrap_or(u32::MAX),
        flags: 1,
    }];
    let flat = interner.export_flat();
    let mut writer = FlatArchiveWriter::new();
    writer.push_slice(TAG_SYMTAB_META, &meta);
    writer.push_slice(TAG_SYMTAB_INT_OFFSETS, &flat.offsets);
    writer.push_bytes(TAG_SYMTAB_INT_BYTES, &flat.bytes);
    writer.push_slice(TAG_SYMTAB_INT_HASHES, &flat.hashes);
    writer.push_slice(TAG_SYMTAB_INT_BUCKETS, &flat.packed_buckets);
    writer.push_bytes(TAG_SYMTAB_TABLES_BLOB, tables_blob);
    writer.write_sealed_atomic(path, seal)
}

/// Zero-copy `mmap`-backed symbol-table shard (`symtab_XX.uhdm`).
#[derive(Debug)]
pub(crate) struct MmapSymtabShard {
    /// Underlying validated `.uhdm` archive.
    archive: FlatArchive,
}

impl MmapSymtabShard {
    /// Opens `symtab_XX.uhdm` via `mmap` if it carries `seal` (see `cache::StateKeys`).
    #[must_use]
    pub(crate) fn open(
        path: &Path,
        expected_idx: usize,
        expected_num_shards: usize,
        seal: Seal,
    ) -> Option<Self> {
        let archive = FlatArchive::open_sealed(path, seal).ok()?;
        let meta = *archive
            .section_slice::<SymtabShardMetaRow>(TAG_SYMTAB_META)?
            .first()?;
        if meta.schema_version != SYMTAB_SHARD_SCHEMA_VERSION
            || meta.flags != 0
            || u32_to_usize(meta.shard_idx) != expected_idx
            || u32_to_usize(meta.num_shards) != expected_num_shards
        {
            return None;
        }
        let _files = archive.section_slice::<SymtabFileRow>(TAG_SYMTAB_FILES)?;
        let _callables = archive.section_slice::<SymtabCallableRow>(TAG_SYMTAB_CALLABLES)?;
        let _types = archive.section_slice::<SymtabTypeRow>(TAG_SYMTAB_TYPES)?;
        let _pool = archive.string_pool(TAG_SYMTAB_STR_OFFSETS, TAG_SYMTAB_STR_BYTES)?;
        Some(Self { archive })
    }

    /// Materializes `(files, callables, types)` directly from mapped POD rows (zero varint decode).
    #[must_use]
    #[expect(
        clippy::too_many_lines,
        reason = "decodes flat POD file, callable, and type tables from one mapped shard"
    )]
    pub(crate) fn decode(
        &self,
        registry: &Registry,
    ) -> Option<(Vec<IndexedFile>, Vec<IndexedCallable>, Vec<IndexedType>)> {
        let pool = self
            .archive
            .string_pool(TAG_SYMTAB_STR_OFFSETS, TAG_SYMTAB_STR_BYTES)?;
        let file_rows = self
            .archive
            .section_slice::<SymtabFileRow>(TAG_SYMTAB_FILES)?;
        let import_rows = self
            .archive
            .section_slice::<SymtabImportRow>(TAG_SYMTAB_IMPORTS)?;
        let mod_decl_rows = self
            .archive
            .section_slice::<SymtabModDeclRow>(TAG_SYMTAB_MOD_DECLS)?;
        let export_rows = self
            .archive
            .section_slice::<SymtabExportMemberRow>(TAG_SYMTAB_EXPORTS)?;
        let callable_rows = self
            .archive
            .section_slice::<SymtabCallableRow>(TAG_SYMTAB_CALLABLES)?;
        let type_rows = self
            .archive
            .section_slice::<SymtabTypeRow>(TAG_SYMTAB_TYPES)?;
        let field_rows = self
            .archive
            .section_slice::<SymtabFieldRow>(TAG_SYMTAB_FIELDS)?;
        let sig_rows = self
            .archive
            .section_slice::<SymtabMethodSigRow>(TAG_SYMTAB_METHOD_SIGS)?;
        let range_rows = self
            .archive
            .section_slice::<SymtabRangeRow>(TAG_SYMTAB_RANGES)?;
        let str_lists = self.archive.section_slice::<u32>(TAG_SYMTAB_STR_LISTS)?;
        let u32_lists = self.archive.section_slice::<u32>(TAG_SYMTAB_U32_LISTS)?;
        let extra_bytes = self.archive.section_bytes(TAG_SYMTAB_EXTRA_BYTES)?;

        let read_str_vec = |start: u32, len: u32| -> Vec<String> {
            let lo = u32_to_usize(start);
            let hi = lo.saturating_add(u32_to_usize(len));
            str_lists
                .get(lo..hi)
                .unwrap_or(&[])
                .iter()
                .map(|&sid| pool.get(sid).to_owned())
                .collect()
        };
        let read_opt_str_vec = |start: u32, len: u32| -> Vec<Option<String>> {
            let lo = u32_to_usize(start);
            let hi = lo.saturating_add(u32_to_usize(len));
            str_lists
                .get(lo..hi)
                .unwrap_or(&[])
                .iter()
                .map(|&sid| pool.get_opt(sid).map(str::to_owned))
                .collect()
        };

        let mut files = Vec::with_capacity(file_rows.len());
        for frow in file_rows {
            let lang_id = registry.by_id(pool.get(frow.lang_str))?.id();
            let subtyping = match (frow.flags >> 8_u32) & 0x03_u32 {
                0 => Subtyping::Structural,
                1 => Subtyping::StructuralIdentical,
                2 => Subtyping::Nominal,
                _ => return None,
            };
            let imp_s = u32_to_usize(frow.imports_start);
            let imp_e = imp_s.saturating_add(u32_to_usize(frow.imports_len));
            let imports: Vec<Import> = import_rows
                .get(imp_s..imp_e)
                .unwrap_or(&[])
                .iter()
                .map(|irow| Import {
                    path: pool.get(irow.path_str).to_owned(),
                    symbol: pool.get_opt(irow.symbol_str).map(str::to_owned),
                    alias: pool.get_opt(irow.alias_str).map(str::to_owned),
                    is_glob: (irow.flags & 0x01_u32) != 0,
                    is_private: (irow.flags & 0x02_u32) != 0,
                    yields_to_package: (irow.flags & 0x04_u32) != 0,
                    span: Span::new(
                        irow.start_line,
                        irow.end_line,
                        irow.start_byte,
                        irow.end_byte,
                    ),
                })
                .collect();
            let os_tags = read_str_vec(frow.os_tags_start, frow.os_tags_len);
            let import_resolutions = read_opt_str_vec(frow.import_res_start, frow.import_res_len);
            let cand_s = u32_to_usize(frow.import_cands_start);
            let cand_e = cand_s.saturating_add(u32_to_usize(frow.import_cands_len));
            let import_candidates: Vec<Vec<String>> = range_rows
                .get(cand_s..cand_e)
                .unwrap_or(&[])
                .iter()
                .map(|range| read_str_vec(range.start, range.len))
                .collect();
            let mod_decl_start = u32_to_usize(frow.mod_decls_start);
            let mod_decl_end = mod_decl_start.saturating_add(u32_to_usize(frow.mod_decls_len));
            let mod_decls: Vec<ModDecl> = mod_decl_rows
                .get(mod_decl_start..mod_decl_end)
                .unwrap_or(&[])
                .iter()
                .map(|mrow| ModDecl {
                    name: pool.get(mrow.name_str).to_owned(),
                    inline: (mrow.flags & 0x01_u32) != 0,
                    macro_use: (mrow.flags & 0x02_u32) != 0,
                    span: Span::new(
                        mrow.start_line,
                        mrow.end_line,
                        mrow.start_byte,
                        mrow.end_byte,
                    ),
                    include_proto: (mrow.include_proto_str != NO_STR)
                        .then(|| pool.get(mrow.include_proto_str).to_owned()),
                    cfg_test: (mrow.flags & 0x04_u32) != 0,
                })
                .collect();
            let mod_file_start = u32_to_usize(frow.mod_files_start);
            let mod_file_end = mod_file_start.saturating_add(u32_to_usize(frow.mod_files_len));
            let mod_files: Vec<Option<FileId>> = u32_lists
                .get(mod_file_start..mod_file_end)
                .unwrap_or(&[])
                .iter()
                .map(|&raw| (raw != NO_STR).then_some(FileId(raw)))
                .collect();
            let ex_s = u32_to_usize(frow.exports_start);
            let ex_e = ex_s.saturating_add(u32_to_usize(frow.exports_len));
            let default_export_members: Vec<ExportMember> = export_rows
                .get(ex_s..ex_e)
                .unwrap_or(&[])
                .iter()
                .map(|erow| ExportMember {
                    key: pool.get_opt(erow.key_str).map(str::to_owned),
                    value: pool.get_opt(erow.value_str).map(str::to_owned),
                })
                .collect();
            let glob_exports = (frow.glob_exports_range != NO_STR).then(|| {
                range_rows
                    .get(u32_to_usize(frow.glob_exports_range))
                    .map_or_else(Vec::new, |range| read_str_vec(range.start, range.len))
            });
            let import_by_name = first_import_by_name(&imports);
            files.push(IndexedFile {
                id: FileId(frow.file_id),
                rel_path: pool.get(frow.rel_path_str).to_owned(),
                dir_path: pool.get(frow.dir_path_str).to_owned(),
                language_id: lang_id,
                is_test: (frow.flags & 0x01_u32) != 0,
                package: pool.get_opt(frow.package_str).map(str::to_owned),
                imports,
                os_tags,
                import_resolutions,
                import_candidates,
                member_candidates: Vec::new(),
                module: pool.get(frow.module_str).to_owned(),
                nested_simple_names: (frow.flags & 0x02_u32) != 0,
                subtyping,
                dir_visible: (frow.flags & 0x04_u32) != 0,
                overloading: (frow.flags & 0x08_u32) != 0,
                locals_type_earlier_uses: (frow.flags & 0x10_u32) != 0,
                is_module: (frow.flags & 0x20_u32) != 0,
                mod_decls,
                mod_files,
                mod_candidates: Vec::new(),
                import_by_name,
                default_export_members,
                glob_exports,
                stub_for: if (frow.flags & 0x80_u32) != 0 {
                    vec![String::new()]
                } else {
                    Vec::new()
                },
                shadowed_stub: (frow.flags & 0x40_u32) != 0,
            });
        }

        let mut callables = Vec::with_capacity(callable_rows.len());
        for crow in callable_rows {
            let kind = decode_callable_kind(crow.flags & 0x03_u32);
            let visibility = decode_visibility((crow.flags >> 2_u32) & 0x03_u32);
            let is_virtual = match (crow.flags >> 4_u32) & 0x03_u32 {
                0 => None,
                1 => Some(false),
                2 => Some(true),
                _ => return None,
            };
            let bf = (crow.flags >> 8_u32) & 0xff_u32;
            let param_labels = if crow.param_labels_start == NO_STR {
                None
            } else {
                Some(read_opt_str_vec(
                    crow.param_labels_start,
                    crow.param_labels_len,
                ))
            };
            let returned_values = if crow.ret_vals_byte_len == 0 {
                Vec::new()
            } else {
                let lo = u32_to_usize(crow.ret_vals_byte_start);
                let hi = lo.saturating_add(u32_to_usize(crow.ret_vals_byte_len));
                decode_returned_values_bytes(extra_bytes.get(lo..hi)?)?
            };
            callables.push(IndexedCallable {
                id: CallableId(crow.callable_id),
                file_id: FileId(crow.file_id),
                name: pool.get(crow.name_str).to_owned(),
                qualified_name: pool.get(crow.qname_str).to_owned(),
                kind,
                owner_type: pool.get_opt(crow.owner_type_str).map(str::to_owned),
                type_params: read_str_vec(crow.type_params_start, crow.type_params_len),
                param_types: read_str_vec(crow.param_types_start, crow.param_types_len),
                return_types: read_str_vec(crow.return_types_start, crow.return_types_len),
                is_test: (bf & 0x01_u32) != 0,
                is_property: (bf & 0x02_u32) != 0,
                is_static: (bf & 0x04_u32) != 0,
                consumes_self: (bf & 0x08_u32) != 0,
                owner_is_ref: (crow.flags & (1_u32 << 17_u32)) != 0,
                is_c_exported: (crow.flags & (1_u32 << 18_u32)) != 0,
                c_abi_export: pool.get_opt(crow.c_abi_export_str).map(str::to_owned),
                visibility,
                is_variadic: (bf & 0x10_u32) != 0,
                optional_params: crow.optional_params,
                param_labels,
                is_final: (bf & 0x20_u32) != 0,
                is_virtual,
                has_body: (bf & 0x40_u32) != 0,
                is_declaration: (bf & 0x80_u32) != 0,
                is_initializer: (crow.flags & (1_u32 << 16_u32)) != 0,
                superseded_at: (crow.superseded_at != 0).then_some(crow.superseded_at),
                implements: pool.get_opt(crow.implements_str).map(str::to_owned),
                returned_values,
                span: Span::new(
                    crow.start_line,
                    crow.end_line,
                    crow.start_byte,
                    crow.end_byte,
                ),
                owner_short_range: (crow.owner_short_start, crow.owner_short_end),
            });
        }

        let mut types = Vec::with_capacity(type_rows.len());
        for trow in type_rows {
            let kind = decode_type_kind(trow.flags & 0x0f_u32);
            let is_test = (trow.flags & 0x10_u32) != 0;
            let f_s = u32_to_usize(trow.fields_start);
            let f_e = f_s.saturating_add(u32_to_usize(trow.fields_len));
            let mut fields = Vec::with_capacity(u32_to_usize(trow.fields_len));
            for frow in field_rows.get(f_s..f_e).unwrap_or(&[]) {
                let value = if frow.value_byte_len == 0 {
                    None
                } else {
                    let lo = u32_to_usize(frow.value_byte_start);
                    let hi = lo.saturating_add(u32_to_usize(frow.value_byte_len));
                    Some(decode_binding_source_bytes(extra_bytes.get(lo..hi)?)?)
                };
                fields.push(Field {
                    name: pool.get_opt(frow.name_str).map(str::to_owned),
                    type_name: pool.get(frow.type_name_str).to_owned(),
                    span: Span::new(
                        frow.start_line,
                        frow.end_line,
                        frow.start_byte,
                        frow.end_byte,
                    ),
                    value,
                });
            }
            let ms_s = u32_to_usize(trow.method_sigs_start);
            let ms_e = ms_s.saturating_add(u32_to_usize(trow.method_sigs_len));
            let method_sigs: Vec<MethodSig> = sig_rows
                .get(ms_s..ms_e)
                .unwrap_or(&[])
                .iter()
                .map(|srow| MethodSig {
                    name: pool.get(srow.name_str).to_owned(),
                    param_types: read_str_vec(srow.param_types_start, srow.param_types_len),
                    return_types: read_str_vec(srow.return_types_start, srow.return_types_len),
                })
                .collect();
            types.push(IndexedType {
                id: TypeId(trow.type_id),
                file_id: FileId(trow.file_id),
                name: pool.get(trow.name_str).to_owned(),
                qualified_name: pool.get(trow.qname_str).to_owned(),
                kind,
                type_params: read_str_vec(trow.type_params_start, trow.type_params_len),
                fields,
                methods: read_str_vec(trow.methods_start, trow.methods_len),
                method_sigs,
                alias_target: pool.get_opt(trow.alias_target_str).map(str::to_owned),
                is_test,
                span: Span::new(
                    trow.start_line,
                    trow.end_line,
                    trow.start_byte,
                    trow.end_byte,
                ),
                display_name: pool.get_opt(trow.display_name_str).map(str::to_owned),
                namespace: pool.get_opt(trow.namespace_str).map(str::to_owned),
            });
        }

        Some((files, callables, types))
    }
}

/// Saves one contiguous symbol-table shard (`file_range`) to an 8-byte-aligned `.uhdm` archive.
#[expect(
    clippy::too_many_lines,
    clippy::cognitive_complexity,
    reason = "packs files, callables, types, and sub-tables into flat POD sections"
)]
pub(crate) fn save_symtab_shard_mmap(
    path: &Path,
    index: &Workspace,
    shard_idx: usize,
    num_shards: usize,
    file_range: Range<usize>,
    seal: Seal,
) -> io::Result<()> {
    let files_slice = index.files.get(file_range.clone()).unwrap_or(&[]);
    let mut callables: Vec<&IndexedCallable> = Vec::new();
    let mut types: Vec<&IndexedType> = Vec::new();
    for fid in file_range.clone() {
        if let Some(cids) = index.callables_by_file.get(fid) {
            for &cid in cids {
                if let Some(callable) = index.callables.get(cid.idx()) {
                    callables.push(callable);
                }
            }
        }
        if let Some(tids) = index.types_by_file.get(fid) {
            for &tid in tids {
                if let Some(decl) = index.types.get(tid.idx()) {
                    types.push(decl);
                }
            }
        }
    }

    let mut pool = StringPoolBuilder::with_capacity(
        files_slice
            .len()
            .saturating_add(callables.len())
            .saturating_add(types.len())
            .saturating_mul(2),
        files_slice
            .len()
            .saturating_mul(128)
            .saturating_add(callables.len().saturating_mul(48)),
    );
    let mut file_rows = Vec::with_capacity(files_slice.len());
    let mut import_rows = Vec::new();
    let mut mod_decl_rows = Vec::new();
    let mut export_rows = Vec::new();
    let mut range_rows = Vec::new();
    let mut str_lists: Vec<u32> = Vec::new();
    let mut u32_lists: Vec<u32> = Vec::new();
    let mut extra_bytes: Vec<u8> = Vec::new();

    for file in files_slice {
        let imports_start = u32::try_from(import_rows.len()).unwrap_or(u32::MAX);
        for imp in &file.imports {
            let iflags = u32::from(imp.is_glob)
                | (u32::from(imp.is_private) << 1_u32)
                | (u32::from(imp.yields_to_package) << 2_u32);
            import_rows.push(SymtabImportRow {
                path_str: pool.intern(&imp.path),
                symbol_str: pool.intern_opt(imp.symbol.as_deref()),
                alias_str: pool.intern_opt(imp.alias.as_deref()),
                flags: iflags,
                start_line: imp.span.start_line,
                end_line: imp.span.end_line,
                start_byte: imp.span.start_byte,
                end_byte: imp.span.end_byte,
            });
        }
        let imports_len = u32::try_from(file.imports.len()).unwrap_or(u32::MAX);

        let os_tags_start = u32::try_from(str_lists.len()).unwrap_or(u32::MAX);
        for tag in &file.os_tags {
            str_lists.push(pool.intern(tag));
        }
        let os_tags_len = u32::try_from(file.os_tags.len()).unwrap_or(u32::MAX);

        let import_res_start = u32::try_from(str_lists.len()).unwrap_or(u32::MAX);
        for res in &file.import_resolutions {
            str_lists.push(pool.intern_opt(res.as_deref()));
        }
        let import_res_len = u32::try_from(file.import_resolutions.len()).unwrap_or(u32::MAX);

        let import_cands_start = u32::try_from(range_rows.len()).unwrap_or(u32::MAX);
        for cands in &file.import_candidates {
            let start = u32::try_from(str_lists.len()).unwrap_or(u32::MAX);
            for cand in cands {
                str_lists.push(pool.intern(cand));
            }
            range_rows.push(SymtabRangeRow {
                start,
                len: u32::try_from(cands.len()).unwrap_or(u32::MAX),
            });
        }
        let import_cands_len = u32::try_from(file.import_candidates.len()).unwrap_or(u32::MAX);

        let mod_decls_start = u32::try_from(mod_decl_rows.len()).unwrap_or(u32::MAX);
        for decl in &file.mod_decls {
            let mflags = u32::from(decl.inline)
                | (u32::from(decl.macro_use) << 1_u32)
                | (u32::from(decl.cfg_test) << 2_u32);
            mod_decl_rows.push(SymtabModDeclRow {
                name_str: pool.intern(&decl.name),
                flags: mflags,
                start_line: decl.span.start_line,
                end_line: decl.span.end_line,
                start_byte: decl.span.start_byte,
                end_byte: decl.span.end_byte,
                include_proto_str: decl
                    .include_proto
                    .as_deref()
                    .map_or(NO_STR, |package| pool.intern(package)),
            });
        }
        let mod_decls_len = u32::try_from(file.mod_decls.len()).unwrap_or(u32::MAX);

        let mod_files_start = u32::try_from(u32_lists.len()).unwrap_or(u32::MAX);
        for opt_fid in &file.mod_files {
            u32_lists.push(opt_fid.map_or(NO_STR, |fid| fid.0));
        }
        let mod_files_len = u32::try_from(file.mod_files.len()).unwrap_or(u32::MAX);

        let exports_start = u32::try_from(export_rows.len()).unwrap_or(u32::MAX);
        for member in &file.default_export_members {
            export_rows.push(SymtabExportMemberRow {
                key_str: pool.intern_opt(member.key.as_deref()),
                value_str: pool.intern_opt(member.value.as_deref()),
            });
        }
        let exports_len = u32::try_from(file.default_export_members.len()).unwrap_or(u32::MAX);
        let glob_exports_range = file.glob_exports.as_ref().map_or(NO_STR, |names| {
            let start = u32::try_from(str_lists.len()).unwrap_or(u32::MAX);
            for name in names {
                str_lists.push(pool.intern(name));
            }
            let range_idx = u32::try_from(range_rows.len()).unwrap_or(u32::MAX);
            range_rows.push(SymtabRangeRow {
                start,
                len: u32::try_from(names.len()).unwrap_or(u32::MAX),
            });
            range_idx
        });

        let sub_bits = match file.subtyping {
            Subtyping::Structural => 0_u32,
            Subtyping::StructuralIdentical => 1_u32,
            Subtyping::Nominal => 2_u32,
        };
        let fflags = u32::from(file.is_test)
            | (u32::from(file.nested_simple_names) << 1_u32)
            | (u32::from(file.dir_visible) << 2_u32)
            | (u32::from(file.overloading) << 3_u32)
            | (u32::from(file.locals_type_earlier_uses) << 4_u32)
            | (u32::from(file.is_module) << 5_u32)
            | (u32::from(file.shadowed_stub) << 6_u32)
            | (u32::from(!file.stub_for.is_empty()) << 7_u32)
            | (sub_bits << 8_u32);

        file_rows.push(SymtabFileRow {
            file_id: file.id.0,
            rel_path_str: pool.intern(&file.rel_path),
            dir_path_str: pool.intern(&file.dir_path),
            lang_str: pool.intern(file.language_id),
            package_str: pool.intern_opt(file.package.as_deref()),
            module_str: pool.intern(&file.module),
            flags: fflags,
            imports_start,
            imports_len,
            os_tags_start,
            os_tags_len,
            import_res_start,
            import_res_len,
            import_cands_start,
            import_cands_len,
            mod_decls_start,
            mod_decls_len,
            mod_files_start,
            mod_files_len,
            exports_start,
            exports_len,
            glob_exports_range,
        });
    }

    let mut callable_rows = Vec::with_capacity(callables.len());
    for callable in callables {
        let kind_bits = encode_callable_kind(callable.kind);
        let vis_bits = encode_visibility(callable.visibility);
        let virt_bits = match callable.is_virtual {
            None => 0_u32,
            Some(false) => 1_u32,
            Some(true) => 2_u32,
        };
        let bf = u32::from(callable.is_test)
            | (u32::from(callable.is_property) << 1_u32)
            | (u32::from(callable.is_static) << 2_u32)
            | (u32::from(callable.consumes_self) << 3_u32)
            | (u32::from(callable.is_variadic) << 4_u32)
            | (u32::from(callable.is_final) << 5_u32)
            | (u32::from(callable.has_body) << 6_u32)
            | (u32::from(callable.is_declaration) << 7_u32);
        let cflags = kind_bits
            | (vis_bits << 2_u32)
            | (virt_bits << 4_u32)
            | (bf << 8_u32)
            | (u32::from(callable.is_initializer) << 16_u32)
            | (u32::from(callable.owner_is_ref) << 17_u32)
            | (u32::from(callable.is_c_exported) << 18_u32);

        let type_params_start = u32::try_from(str_lists.len()).unwrap_or(u32::MAX);
        for tp in &callable.type_params {
            str_lists.push(pool.intern(tp));
        }
        let type_params_len = u32::try_from(callable.type_params.len()).unwrap_or(u32::MAX);

        let param_types_start = u32::try_from(str_lists.len()).unwrap_or(u32::MAX);
        for pt in &callable.param_types {
            str_lists.push(pool.intern(pt));
        }
        let param_types_len = u32::try_from(callable.param_types.len()).unwrap_or(u32::MAX);

        let return_types_start = u32::try_from(str_lists.len()).unwrap_or(u32::MAX);
        for rt in &callable.return_types {
            str_lists.push(pool.intern(rt));
        }
        let return_types_len = u32::try_from(callable.return_types.len()).unwrap_or(u32::MAX);

        let (param_labels_start, param_labels_len) =
            callable
                .param_labels
                .as_ref()
                .map_or((NO_STR, 0_u32), |labels| {
                    let start = u32::try_from(str_lists.len()).unwrap_or(u32::MAX);
                    for lbl in labels {
                        str_lists.push(pool.intern_opt(lbl.as_deref()));
                    }
                    (start, u32::try_from(labels.len()).unwrap_or(u32::MAX))
                });

        let (ret_vals_byte_start, ret_vals_byte_len) = if callable.returned_values.is_empty() {
            (0_u32, 0_u32)
        } else {
            let start = extra_bytes.len();
            encode_returned_values_bytes(&mut extra_bytes, &callable.returned_values);
            let len = extra_bytes.len().saturating_sub(start);
            (
                u32::try_from(start).unwrap_or(u32::MAX),
                u32::try_from(len).unwrap_or(u32::MAX),
            )
        };

        callable_rows.push(SymtabCallableRow {
            callable_id: callable.id.0,
            file_id: callable.file_id.0,
            name_str: pool.intern(&callable.name),
            qname_str: pool.intern(&callable.qualified_name),
            owner_type_str: pool.intern_opt(callable.owner_type.as_deref()),
            implements_str: pool.intern_opt(callable.implements.as_deref()),
            c_abi_export_str: pool.intern_opt(callable.c_abi_export.as_deref()),
            flags: cflags,
            optional_params: callable.optional_params,
            type_params_start,
            type_params_len,
            param_types_start,
            param_types_len,
            return_types_start,
            return_types_len,
            param_labels_start,
            param_labels_len,
            ret_vals_byte_start,
            ret_vals_byte_len,
            start_line: callable.span.start_line,
            end_line: callable.span.end_line,
            start_byte: callable.span.start_byte,
            end_byte: callable.span.end_byte,
            owner_short_start: callable.owner_short_range.0,
            owner_short_end: callable.owner_short_range.1,
            superseded_at: callable.superseded_at.unwrap_or(0),
        });
    }

    let mut type_rows = Vec::with_capacity(types.len());
    let mut field_rows = Vec::new();
    let mut sig_rows = Vec::new();
    for decl in types {
        let tflags = encode_type_kind(decl.kind) | (u32::from(decl.is_test) << 4_u32);
        let type_params_start = u32::try_from(str_lists.len()).unwrap_or(u32::MAX);
        for tp in &decl.type_params {
            str_lists.push(pool.intern(tp));
        }
        let type_params_len = u32::try_from(decl.type_params.len()).unwrap_or(u32::MAX);

        let fields_start = u32::try_from(field_rows.len()).unwrap_or(u32::MAX);
        for field in &decl.fields {
            let (value_byte_start, value_byte_len) =
                field.value.as_ref().map_or((0_u32, 0_u32), |src| {
                    let start = extra_bytes.len();
                    encode_binding_source_bytes(&mut extra_bytes, src);
                    let len = extra_bytes.len().saturating_sub(start);
                    (
                        u32::try_from(start).unwrap_or(u32::MAX),
                        u32::try_from(len).unwrap_or(u32::MAX),
                    )
                });
            field_rows.push(SymtabFieldRow {
                name_str: pool.intern_opt(field.name.as_deref()),
                type_name_str: pool.intern(&field.type_name),
                start_line: field.span.start_line,
                end_line: field.span.end_line,
                start_byte: field.span.start_byte,
                end_byte: field.span.end_byte,
                value_byte_start,
                value_byte_len,
            });
        }
        let fields_len = u32::try_from(decl.fields.len()).unwrap_or(u32::MAX);

        let methods_start = u32::try_from(str_lists.len()).unwrap_or(u32::MAX);
        for method_name in &decl.methods {
            str_lists.push(pool.intern(method_name));
        }
        let methods_len = u32::try_from(decl.methods.len()).unwrap_or(u32::MAX);

        let method_sigs_start = u32::try_from(sig_rows.len()).unwrap_or(u32::MAX);
        for sig in &decl.method_sigs {
            let pt_s = u32::try_from(str_lists.len()).unwrap_or(u32::MAX);
            for pt in &sig.param_types {
                str_lists.push(pool.intern(pt));
            }
            let rt_s = u32::try_from(str_lists.len()).unwrap_or(u32::MAX);
            for rt in &sig.return_types {
                str_lists.push(pool.intern(rt));
            }
            sig_rows.push(SymtabMethodSigRow {
                name_str: pool.intern(&sig.name),
                param_types_start: pt_s,
                param_types_len: u32::try_from(sig.param_types.len()).unwrap_or(u32::MAX),
                return_types_start: rt_s,
                return_types_len: u32::try_from(sig.return_types.len()).unwrap_or(u32::MAX),
            });
        }
        let method_sigs_len = u32::try_from(decl.method_sigs.len()).unwrap_or(u32::MAX);

        type_rows.push(SymtabTypeRow {
            type_id: decl.id.0,
            file_id: decl.file_id.0,
            name_str: pool.intern(&decl.name),
            qname_str: pool.intern(&decl.qualified_name),
            alias_target_str: pool.intern_opt(decl.alias_target.as_deref()),
            display_name_str: pool.intern_opt(decl.display_name.as_deref()),
            namespace_str: pool.intern_opt(decl.namespace.as_deref()),
            flags: tflags,
            type_params_start,
            type_params_len,
            fields_start,
            fields_len,
            methods_start,
            methods_len,
            method_sigs_start,
            method_sigs_len,
            start_line: decl.span.start_line,
            end_line: decl.span.end_line,
            start_byte: decl.span.start_byte,
            end_byte: decl.span.end_byte,
        });
    }

    let meta = [SymtabShardMetaRow {
        schema_version: SYMTAB_SHARD_SCHEMA_VERSION,
        shard_idx: u32::try_from(shard_idx).unwrap_or(u32::MAX),
        num_shards: u32::try_from(num_shards).unwrap_or(u32::MAX),
        file_start: u32::try_from(file_range.start).unwrap_or(u32::MAX),
        file_end: u32::try_from(file_range.end).unwrap_or(u32::MAX),
        flags: 0,
    }];

    let mut writer = FlatArchiveWriter::new();
    writer.push_slice(TAG_SYMTAB_META, &meta);
    writer.push_slice(TAG_SYMTAB_FILES, &file_rows);
    writer.push_slice(TAG_SYMTAB_IMPORTS, &import_rows);
    writer.push_slice(TAG_SYMTAB_MOD_DECLS, &mod_decl_rows);
    writer.push_slice(TAG_SYMTAB_EXPORTS, &export_rows);
    writer.push_slice(TAG_SYMTAB_CALLABLES, &callable_rows);
    writer.push_slice(TAG_SYMTAB_TYPES, &type_rows);
    writer.push_slice(TAG_SYMTAB_FIELDS, &field_rows);
    writer.push_slice(TAG_SYMTAB_METHOD_SIGS, &sig_rows);
    writer.push_slice(TAG_SYMTAB_RANGES, &range_rows);
    writer.push_slice(TAG_SYMTAB_STR_LISTS, &str_lists);
    writer.push_slice(TAG_SYMTAB_U32_LISTS, &u32_lists);
    writer.push_bytes(TAG_SYMTAB_EXTRA_BYTES, &extra_bytes);
    writer.push_string_pool(TAG_SYMTAB_STR_OFFSETS, TAG_SYMTAB_STR_BYTES, &pool);
    writer.write_sealed_atomic(path, seal)
}
