//! Compact binary DAG (`.uhdm`) encoder and lossless decoder for [`Dag`] and [`BorrowedDag`].
//!
//! Uses `uhdiff-mmap`'s 8-byte-aligned [`FlatArchiveWriter`] with `u32`-indexed node, edge,
//! external-boundary, unresolved, and deduplicated UTF-8 string-pool tables — eliminating repeated
//! 80+ byte FQN strings on large graphs while supporting 100% lossless round-trip decoding.

use core::num::NonZeroUsize;
use std::io;
use std::path::Path;
use std::thread;

use crate::{
    BorrowedDag, BorrowedDagEdge, BorrowedLines, BorrowedMembers, Dag, DagEdge, DagMember, DagNode,
    DagNodeKind, DagStats, ExternalBoundary, type_kind_code, type_kind_from_code,
};
use uhdiff_hir::edge::{
    Confidence, DispatchKind, ExternalKind, OpaqueChain, PossibleReason, UnresolvedCall,
};
use uhdiff_hir::hir::TypeKind;
use uhdiff_mmap::rows::{DagEdgeRow, DagExtRow, DagNodeRow, DagStatsRow, DagUnresolvedRow, NO_STR};
use uhdiff_mmap::{FlatArchive, FlatArchiveWriter, MappedFile, StringPoolBuilder, StringPoolView};

/// Section tag: condensed DAG nodes (`&[DagNodeRow]`).
const TAG_DAG_NODES: u32 = 1;
/// Section tag: flat member string-ID array (`&[u32]`).
const TAG_DAG_MEMBERS: u32 = 2;
/// Section tag: condensed DAG edges (`&[DagEdgeRow]`).
const TAG_DAG_EDGES: u32 = 3;
/// Section tag: flat call-site line numbers (`&[u32]`).
const TAG_DAG_LINES: u32 = 4;
/// Section tag: external boundary leaves (`&[DagExtRow]`).
const TAG_DAG_EXTS: u32 = 5;
/// Section tag: intra-SCC edges (`&[DagEdgeRow]`).
const TAG_DAG_INTRA: u32 = 6;
/// Section tag: unresolved internal calls (`&[DagUnresolvedRow]`).
const TAG_DAG_UNRES: u32 = 7;
/// Section tag: summary statistics (`&[DagStatsRow; 1]`).
const TAG_DAG_STATS: u32 = 8;
/// Section tag: string pool offsets (`&[u32]`).
const TAG_STR_OFFSETS: u32 = 9;
/// Section tag: string pool UTF-8 bytes (`&[u8]`).
const TAG_STR_BYTES: u32 = 10;
/// Section tag: optional nested `.uhdm` archive for `companion_types_dag`.
const TAG_COMPANION_DAG: u32 = 12;
/// Section tag: recursive-group member spans (`&[u32]`): for each node that has any, the node
/// index, the span count, then per span `id_str, file_str, start_line, end_line, flags`
/// (`flags` = node kind bits `| is_initializer << 2 | type kind << 3`). Absent in archives without groups.
const TAG_DAG_MEMBER_SPANS: u32 = 13;

/// Section tag: opaque external chains (`&[u32]`), [`OPAQUE_ROW_WORDS`] words per
/// [`OpaqueChain`]: `file_str, line, expression_str, head_str, kind, calls`. Absent in archives
/// without any.
const TAG_DAG_OPAQUE: u32 = 14;

/// Words per [`OpaqueChain`] in a `TAG_DAG_OPAQUE` section.
const OPAQUE_ROW_WORDS: usize = 6;

/// `kind_flags` bit for [`crate::DagNode::is_initializer`].
const NODE_INITIALIZER_BIT: u32 = 1_u32 << 4_u32;

/// First `kind_flags` bit of a type graph node's [`crate::DagNode::type_kind`]
/// ([`encode_type_kind`], 3 bits).
const NODE_TYPE_KIND_SHIFT: u32 = 5_u32;

/// First member `flags` bit of a type group member's [`crate::DagMember::type_kind`]
/// ([`encode_type_kind`], 3 bits).
const MEMBER_TYPE_KIND_SHIFT: u32 = 3_u32;

/// Encodes a type graph node's [`TypeKind`] into 3 bits ([`type_kind_code`]).
fn encode_type_kind(kind: Option<TypeKind>) -> u32 {
    u32::from(type_kind_code(kind))
}

/// Decodes a type graph node's [`TypeKind`] from the low 3 bits of `bits`.
fn decode_type_kind(bits: u32) -> Option<TypeKind> {
    type_kind_from_code(u8::try_from(bits & 0b111).unwrap_or(0))
}

/// Minimum edge count before spawning worker threads for parallel edge row encoding.
const PARALLEL_EDGE_THRESHOLD: usize = 4096;

/// Encodes [`DagNodeKind`] into 2 bits (`0..=2`).
const fn encode_node_kind(kind: DagNodeKind) -> u32 {
    match kind {
        DagNodeKind::Callable => 0,
        DagNodeKind::RecursiveGroup => 1,
        DagNodeKind::Declaration => 2,
    }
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

/// Encodes [`Confidence`] into a `u8`.
const fn encode_confidence(conf: Confidence) -> u8 {
    match conf {
        Confidence::Certain => 0,
        Confidence::Possible => 1,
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

/// Encodes [`ExternalKind`] into 4 bits.
const fn encode_ext_kind(kind: ExternalKind) -> u32 {
    match kind {
        ExternalKind::Stdlib => 0,
        ExternalKind::Dependency => 1,
        ExternalKind::Interface => 2,
        ExternalKind::Generated => 3,
    }
}

/// Decodes [`ExternalKind`] from 4 bits.
const fn decode_ext_kind(val: u32) -> ExternalKind {
    match val {
        1 => ExternalKind::Dependency,
        2 => ExternalKind::Interface,
        3 => ExternalKind::Generated,
        _ => ExternalKind::Stdlib,
    }
}

/// Widens a `u32` offset/length to `usize`.
#[inline]
fn u32_to_usize(value: u32) -> usize {
    usize::try_from(value).unwrap_or(usize::MAX)
}

/// Packs `(dispatch, confidence, reason)` into a `u32`.
#[expect(
    clippy::little_endian_bytes,
    reason = "explicit little-endian wire encoding for .uhdm POD rows"
)]
const fn pack_edge_tags(
    dispatch: DispatchKind,
    confidence: Confidence,
    reason: Option<PossibleReason>,
) -> u32 {
    u32::from_le_bytes([
        encode_dispatch(dispatch),
        encode_confidence(confidence),
        encode_reason(reason),
        0,
    ])
}

/// Missed string lookup recorded during read-only parallel edge encoding.
#[derive(Clone, Copy)]
enum MissedEdgeField {
    /// Edge `from` string was not pre-interned in the pool.
    From,
    /// Edge `to` string was not pre-interned in the pool.
    To,
    /// Edge `from_member` string was not pre-interned in the pool.
    FromMember,
    /// Edge `to_member` string was not pre-interned in the pool.
    ToMember,
}

/// Encodes a slice of [`BorrowedDagEdge`]s into flat [`DagEdgeRow`]s and appended call lines.
///
/// Uses parallel read-only string-pool lookups across CPU cores when `edges.len() >= 4096`
/// (since ~100% of edge endpoints are already interned from `nodes` and `external_boundaries`),
/// Parallel edge-encoding chunk output: `(rows, flattened_call_lines, missed_pool_lookups)`.
type EncodedEdgeChunk = (Vec<DagEdgeRow>, Vec<u32>, Vec<(usize, MissedEdgeField)>);

/// patching any rare unlisted strings serially afterward.
#[expect(
    clippy::too_many_lines,
    reason = "handles sequential small-graph and parallel read-only large-graph edge encoding"
)]
fn encode_borrowed_edges(
    edges: &[BorrowedDagEdge<'_>],
    pool: &mut StringPoolBuilder,
    lines_out: &mut Vec<u32>,
) -> Vec<DagEdgeRow> {
    let workers = thread::available_parallelism().map_or(1, NonZeroUsize::get);
    if edges.len() < PARALLEL_EDGE_THRESHOLD || workers <= 1 {
        let mut rows = Vec::with_capacity(edges.len());
        for edge in edges {
            let from_str = pool.intern(edge.from);
            let to_str = pool.intern(edge.to);
            let from_member_str = pool.intern_opt(edge.from_member);
            let to_member_str = pool.intern_opt(edge.to_member);
            let lines_start = u32::try_from(lines_out.len()).unwrap_or(u32::MAX);
            let lines_len = match &edge.call_lines {
                BorrowedLines::One([line]) => {
                    lines_out.push(*line);
                    1_u32
                }
                BorrowedLines::Many(list) => {
                    lines_out.extend_from_slice(list);
                    u32::try_from(list.len()).unwrap_or(u32::MAX)
                }
            };
            rows.push(DagEdgeRow {
                from_str,
                to_str,
                tags: pack_edge_tags(edge.dispatch, edge.confidence, edge.reason),
                from_member_str,
                to_member_str,
                lines_start,
                lines_len,
            });
        }
        return rows;
    }

    let chunk_size = edges.len().div_ceil(workers).max(1);
    let pool_ref: &StringPoolBuilder = pool;
    let parts: Vec<EncodedEdgeChunk> = thread::scope(|scope| {
        #[expect(
            clippy::needless_collect,
            reason = "must spawn all worker threads before joining"
        )]
        let handles: Vec<_> = edges
            .chunks(chunk_size)
            .enumerate()
            .map(|(chunk_idx, chunk)| {
                let base = chunk_idx.saturating_mul(chunk_size);
                scope.spawn(move || {
                    let mut local_rows = Vec::with_capacity(chunk.len());
                    let mut local_lines = Vec::with_capacity(chunk.len());
                    let mut missed = Vec::new();
                    for (offset, edge) in chunk.iter().enumerate() {
                        let global_idx = base.saturating_add(offset);
                        let from_str = pool_ref.get(edge.from).unwrap_or_else(|| {
                            missed.push((global_idx, MissedEdgeField::From));
                            NO_STR
                        });
                        let to_str = pool_ref.get(edge.to).unwrap_or_else(|| {
                            missed.push((global_idx, MissedEdgeField::To));
                            NO_STR
                        });
                        let from_member_str = edge.from_member.map_or(NO_STR, |member| {
                            pool_ref.get(member).unwrap_or_else(|| {
                                missed.push((global_idx, MissedEdgeField::FromMember));
                                NO_STR
                            })
                        });
                        let to_member_str = edge.to_member.map_or(NO_STR, |member| {
                            pool_ref.get(member).unwrap_or_else(|| {
                                missed.push((global_idx, MissedEdgeField::ToMember));
                                NO_STR
                            })
                        });
                        let lines_start = u32::try_from(local_lines.len()).unwrap_or(u32::MAX);
                        let lines_len = match &edge.call_lines {
                            BorrowedLines::One([line]) => {
                                local_lines.push(*line);
                                1_u32
                            }
                            BorrowedLines::Many(list) => {
                                local_lines.extend_from_slice(list);
                                u32::try_from(list.len()).unwrap_or(u32::MAX)
                            }
                        };
                        local_rows.push(DagEdgeRow {
                            from_str,
                            to_str,
                            tags: pack_edge_tags(edge.dispatch, edge.confidence, edge.reason),
                            from_member_str,
                            to_member_str,
                            lines_start,
                            lines_len,
                        });
                    }
                    (local_rows, local_lines, missed)
                })
            })
            .collect();
        handles
            .into_iter()
            .filter_map(|handle| handle.join().ok())
            .collect()
    });

    let mut rows = Vec::with_capacity(edges.len());
    let mut all_missed = Vec::new();
    for (mut chunk_rows, chunk_lines, chunk_missed) in parts {
        let lines_base = u32::try_from(lines_out.len()).unwrap_or(u32::MAX);
        if lines_base != 0 {
            for row in &mut chunk_rows {
                row.lines_start = row.lines_start.saturating_add(lines_base);
            }
        }
        rows.extend(chunk_rows);
        lines_out.extend_from_slice(&chunk_lines);
        all_missed.extend(chunk_missed);
    }

    for (edge_idx, field) in all_missed {
        if let (Some(edge), Some(row)) = (edges.get(edge_idx), rows.get_mut(edge_idx)) {
            match field {
                MissedEdgeField::From => row.from_str = pool.intern(edge.from),
                MissedEdgeField::To => row.to_str = pool.intern(edge.to),
                MissedEdgeField::FromMember => {
                    row.from_member_str = pool.intern_opt(edge.from_member);
                }
                MissedEdgeField::ToMember => row.to_member_str = pool.intern_opt(edge.to_member),
            }
        }
    }
    rows
}

/// Builds a populated [`FlatArchiveWriter`] containing all `.uhdm` sections for `dag` (including
/// an optional nested `.uhdm` section for `companion_types_dag`).
#[expect(
    clippy::too_many_lines,
    reason = "packs nodes, members, edges, boundaries, unresolved calls, stats, and companion DAG"
)]
fn build_borrowed_dag_archive(dag: &BorrowedDag<'_>) -> FlatArchiveWriter {
    let mut pool = StringPoolBuilder::with_capacity(
        dag.nodes
            .len()
            .saturating_mul(2)
            .saturating_add(dag.external_boundaries.len().saturating_mul(2)),
        dag.nodes.len().saturating_mul(72),
    );
    let mut node_rows = Vec::with_capacity(dag.nodes.len());
    let mut member_ids = Vec::with_capacity(dag.nodes.len());
    let mut member_spans: Vec<u32> = Vec::new();
    for (node_idx, node) in dag.nodes.iter().enumerate() {
        let id_str = pool.intern(node.id);
        let name_str = if node.name.as_ref() == node.id {
            id_str
        } else {
            pool.intern(node.name.as_ref())
        };
        let qname_str = if node.qualified_name.as_ref() == node.id {
            id_str
        } else {
            pool.intern(node.qualified_name.as_ref())
        };
        let file_str = pool.intern(node.file);
        let members_start = u32::try_from(member_ids.len()).unwrap_or(u32::MAX);
        let members_len = match &node.members {
            BorrowedMembers::Single([single]) => {
                let sid = if *single == node.id {
                    id_str
                } else {
                    pool.intern(single)
                };
                member_ids.push(sid);
                1_u32
            }
            BorrowedMembers::Many(list) => {
                for &member in list {
                    let sid = if member == node.id {
                        id_str
                    } else {
                        pool.intern(member)
                    };
                    member_ids.push(sid);
                }
                u32::try_from(list.len()).unwrap_or(u32::MAX)
            }
        };
        let mut kind_flags = encode_node_kind(node.kind);
        if node.is_test {
            kind_flags |= 1_u32 << 2_u32;
        }
        if node.changed {
            kind_flags |= 1_u32 << 3_u32;
        }
        if node.is_initializer {
            kind_flags |= NODE_INITIALIZER_BIT;
        }
        kind_flags |= encode_type_kind(node.type_kind) << NODE_TYPE_KIND_SHIFT;
        if !node.member_spans.is_empty() {
            member_spans.push(u32::try_from(node_idx).unwrap_or(u32::MAX));
            member_spans.push(u32::try_from(node.member_spans.len()).unwrap_or(u32::MAX));
            for member in &node.member_spans {
                member_spans.push(pool.intern(member.id));
                member_spans.push(pool.intern(member.file));
                member_spans.push(member.start_line);
                member_spans.push(member.end_line);
                member_spans.push(
                    encode_node_kind(member.kind)
                        | (u32::from(member.is_initializer) << 2_u32)
                        | (encode_type_kind(member.type_kind) << MEMBER_TYPE_KIND_SHIFT),
                );
            }
        }
        node_rows.push(DagNodeRow {
            id_str,
            name_str,
            qname_str,
            file_str,
            start_line: node.start_line,
            end_line: node.end_line,
            topo_layer: node.topo_layer,
            kind_flags,
            members_start,
            members_len,
        });
    }

    let mut ext_rows = Vec::with_capacity(dag.external_boundaries.len());
    for ext in &dag.external_boundaries {
        ext_rows.push(DagExtRow {
            id_str: pool.intern(ext.id),
            package_str: pool.intern(ext.origin),
            symbol_str: pool.intern(ext.target),
            kind: encode_ext_kind(ext.kind) | (ext.topo_layer << 4_u32),
        });
    }

    let mut call_lines =
        Vec::with_capacity(dag.edges.len().saturating_add(dag.intra_scc_edges.len()));
    let edge_rows = encode_borrowed_edges(&dag.edges, &mut pool, &mut call_lines);
    let intra_rows = encode_borrowed_edges(&dag.intra_scc_edges, &mut pool, &mut call_lines);

    let mut unres_rows = Vec::with_capacity(dag.unresolved_internal.len());
    for unres in dag.unresolved_internal {
        unres_rows.push(DagUnresolvedRow {
            file_str: pool.intern(&unres.file),
            line: unres.line,
            expression_str: pool.intern(&unres.expression),
            reason_str: pool.intern(&unres.reason),
        });
    }

    let mut opaque_words: Vec<u32> = Vec::with_capacity(
        dag.opaque_external_chains
            .len()
            .saturating_mul(OPAQUE_ROW_WORDS),
    );
    for chain in dag.opaque_external_chains {
        opaque_words.push(pool.intern(&chain.file));
        opaque_words.push(chain.line);
        opaque_words.push(pool.intern(&chain.expression));
        opaque_words.push(pool.intern(&chain.head));
        opaque_words.push(encode_ext_kind(chain.kind));
        opaque_words.push(chain.calls);
    }

    let stats_row = [DagStatsRow {
        files_indexed: u64::try_from(dag.stats.files_indexed).unwrap_or(u64::MAX),
        callables: u64::try_from(dag.stats.callables).unwrap_or(u64::MAX),
        edges: u64::try_from(dag.stats.edges).unwrap_or(u64::MAX),
        unresolved: u64::try_from(dag.stats.unresolved).unwrap_or(u64::MAX),
    }];

    let mut writer = FlatArchiveWriter::new();
    writer.push_slice(TAG_DAG_NODES, &node_rows);
    writer.push_slice(TAG_DAG_MEMBERS, &member_ids);
    writer.push_slice(TAG_DAG_EDGES, &edge_rows);
    writer.push_slice(TAG_DAG_LINES, &call_lines);
    writer.push_slice(TAG_DAG_EXTS, &ext_rows);
    writer.push_slice(TAG_DAG_INTRA, &intra_rows);
    writer.push_slice(TAG_DAG_UNRES, &unres_rows);
    writer.push_slice(TAG_DAG_STATS, &stats_row);
    if !member_spans.is_empty() {
        writer.push_slice(TAG_DAG_MEMBER_SPANS, &member_spans);
    }
    if !opaque_words.is_empty() {
        writer.push_slice(TAG_DAG_OPAQUE, &opaque_words);
    }
    writer.push_string_pool(TAG_STR_OFFSETS, TAG_STR_BYTES, &pool);
    if let Some(companion) = dag.companion_types_dag {
        let companion_borrowed = BorrowedDag::from_owned(companion);
        let companion_bytes = build_borrowed_dag_archive(&companion_borrowed).finish_to_vec();
        writer.push_bytes(TAG_COMPANION_DAG, &companion_bytes);
    }
    writer
}

/// Decodes flat [`DagEdgeRow`]s into owned [`DagEdge`]s.
#[expect(
    clippy::little_endian_bytes,
    reason = "explicit little-endian wire decoding for .uhdm POD rows"
)]
fn decode_owned_edges(
    rows: &[DagEdgeRow],
    lines: &[u32],
    pool: StringPoolView<'_>,
) -> Vec<DagEdge> {
    let mut out = Vec::with_capacity(rows.len());
    for row in rows {
        let [d_byte, c_byte, r_byte, _] = row.tags.to_le_bytes();
        let start = u32_to_usize(row.lines_start);
        let len = u32_to_usize(row.lines_len);
        let call_lines = lines
            .get(start..start.saturating_add(len))
            .unwrap_or(&[])
            .to_vec();
        out.push(DagEdge {
            from: pool.get(row.from_str).to_owned(),
            to: pool.get(row.to_str).to_owned(),
            dispatch: decode_dispatch(d_byte),
            call_lines,
            confidence: decode_confidence(c_byte),
            reason: decode_reason(r_byte),
            from_member: pool.get_opt(row.from_member_str).map(str::to_owned),
            to_member: pool.get_opt(row.to_member_str).map(str::to_owned),
        });
    }
    out
}

/// Fills [`DagNode::member_spans`] from a `TAG_DAG_MEMBER_SPANS` section.
fn decode_member_spans(
    spans: &[u32],
    pool: StringPoolView<'_>,
    nodes: &mut [DagNode],
) -> Option<()> {
    let mut iter = spans.iter().copied();
    while let Some(node_idx) = iter.next() {
        let count = u32_to_usize(iter.next()?);
        let node = nodes.get_mut(u32_to_usize(node_idx))?;
        node.member_spans.reserve(count.min(1024));
        for _ in 0..count {
            let id = pool.get(iter.next()?).to_owned();
            let file = pool.get(iter.next()?).to_owned();
            let start_line = iter.next()?;
            let end_line = iter.next()?;
            let flags = iter.next()?;
            node.member_spans.push(DagMember {
                id,
                kind: decode_node_kind(flags),
                file,
                start_line,
                end_line,
                is_initializer: (flags & (1_u32 << 2_u32)) != 0,
                type_kind: decode_type_kind(flags >> MEMBER_TYPE_KIND_SHIFT),
            });
        }
    }
    Some(())
}

/// Decodes the [`OpaqueChain`]s of a `TAG_DAG_OPAQUE` section (`words`), whose strings are in
/// `pool`. A trailing partial row is ignored.
fn decode_opaque_chains(words: &[u32], pool: StringPoolView<'_>) -> Vec<OpaqueChain> {
    words
        .as_chunks::<OPAQUE_ROW_WORDS>()
        .0
        .iter()
        .map(
            |&[file_str, line, expression_str, head_str, kind, calls]| OpaqueChain {
                file: pool.get(file_str).to_owned(),
                line,
                expression: pool.get(expression_str).to_owned(),
                head: pool.get(head_str).to_owned(),
                kind: decode_ext_kind(kind & 0xf_u32),
                calls,
            },
        )
        .collect()
}

/// The [`DagStats`] of a decoded archive: the counts its stats row stores, and the opaque
/// call counts of `chains` (not stored: derived from the chains, as when the DAG is built).
fn decode_stats(row: &DagStatsRow, chains: &[OpaqueChain]) -> DagStats {
    DagStats {
        files_indexed: usize::try_from(row.files_indexed).unwrap_or(usize::MAX),
        callables: usize::try_from(row.callables).unwrap_or(usize::MAX),
        edges: usize::try_from(row.edges).unwrap_or(usize::MAX),
        unresolved: usize::try_from(row.unresolved).unwrap_or(usize::MAX),
        opaque_external: 0,
        untyped_stdlib: 0,
        // The binary form does not carry the skipped-file list.
        skipped_files: 0,
    }
    .with_opaque_chains(chains)
}

/// Decodes a validated [`FlatArchive`] into an owned [`Dag`] with 100% lossless round-trip parity.
fn decode_dag_archive(archive: &FlatArchive) -> io::Result<Dag> {
    let invalid = |msg: &'static str| io::Error::new(io::ErrorKind::InvalidData, msg);
    let node_rows = archive
        .section_slice::<DagNodeRow>(TAG_DAG_NODES)
        .ok_or_else(|| invalid("missing DAG nodes section"))?;
    let member_ids = archive
        .section_slice::<u32>(TAG_DAG_MEMBERS)
        .ok_or_else(|| invalid("missing DAG members section"))?;
    let edge_rows = archive
        .section_slice::<DagEdgeRow>(TAG_DAG_EDGES)
        .ok_or_else(|| invalid("missing DAG edges section"))?;
    let call_lines = archive
        .section_slice::<u32>(TAG_DAG_LINES)
        .ok_or_else(|| invalid("missing DAG call lines section"))?;
    let ext_rows = archive
        .section_slice::<DagExtRow>(TAG_DAG_EXTS)
        .ok_or_else(|| invalid("missing DAG externals section"))?;
    let intra_rows = archive
        .section_slice::<DagEdgeRow>(TAG_DAG_INTRA)
        .ok_or_else(|| invalid("missing DAG intra-SCC edges section"))?;
    let unres_rows = archive
        .section_slice::<DagUnresolvedRow>(TAG_DAG_UNRES)
        .ok_or_else(|| invalid("missing DAG unresolved section"))?;
    let stats_row = archive
        .section_slice::<DagStatsRow>(TAG_DAG_STATS)
        .and_then(|slice| slice.first().copied())
        .ok_or_else(|| invalid("missing DAG stats section"))?;
    let pool = archive
        .string_pool(TAG_STR_OFFSETS, TAG_STR_BYTES)
        .ok_or_else(|| invalid("missing or invalid DAG string pool"))?;

    let mut nodes = Vec::with_capacity(node_rows.len());
    for row in node_rows {
        let start = u32_to_usize(row.members_start);
        let len = u32_to_usize(row.members_len);
        let members = member_ids
            .get(start..start.saturating_add(len))
            .unwrap_or(&[])
            .iter()
            .map(|&sid| pool.get(sid).to_owned())
            .collect();
        nodes.push(DagNode {
            id: pool.get(row.id_str).to_owned(),
            kind: decode_node_kind(row.kind_flags),
            name: pool.get(row.name_str).to_owned(),
            qualified_name: pool.get(row.qname_str).to_owned(),
            file: pool.get(row.file_str).to_owned(),
            start_line: row.start_line,
            end_line: row.end_line,
            topo_layer: row.topo_layer,
            is_test: (row.kind_flags & (1_u32 << 2_u32)) != 0,
            changed: (row.kind_flags & (1_u32 << 3_u32)) != 0,
            members,
            is_initializer: (row.kind_flags & NODE_INITIALIZER_BIT) != 0,
            member_spans: Vec::new(),
            type_kind: decode_type_kind(row.kind_flags >> NODE_TYPE_KIND_SHIFT),
        });
    }
    if let Some(spans) = archive.section_slice::<u32>(TAG_DAG_MEMBER_SPANS) {
        decode_member_spans(spans, pool, &mut nodes)
            .ok_or_else(|| invalid("malformed DAG member spans section"))?;
    }

    let edges = decode_owned_edges(edge_rows, call_lines, pool);
    let intra_scc_edges = decode_owned_edges(intra_rows, call_lines, pool);

    let mut external_boundaries = Vec::with_capacity(ext_rows.len());
    for row in ext_rows {
        external_boundaries.push(ExternalBoundary {
            id: pool.get(row.id_str).to_owned(),
            kind: decode_ext_kind(row.kind & 0xf_u32),
            origin: pool.get(row.package_str).to_owned(),
            target: pool.get(row.symbol_str).to_owned(),
            topo_layer: row.kind >> 4_u32,
        });
    }

    let mut unresolved_internal = Vec::with_capacity(unres_rows.len());
    for row in unres_rows {
        unresolved_internal.push(UnresolvedCall {
            file: pool.get(row.file_str).to_owned(),
            line: row.line,
            expression: pool.get(row.expression_str).to_owned(),
            reason: pool.get(row.reason_str).to_owned(),
        });
    }

    let opaque_external_chains = archive
        .section_slice::<u32>(TAG_DAG_OPAQUE)
        .map_or_else(Vec::new, |words| decode_opaque_chains(words, pool));

    let companion_types_dag = match archive.section_bytes(TAG_COMPANION_DAG) {
        Some(bytes) => Some(Box::new(Dag::read_binary(bytes)?)),
        None => None,
    };

    let stats = decode_stats(&stats_row, &opaque_external_chains);
    Ok(Dag {
        nodes,
        edges,
        external_boundaries,
        intra_scc_edges,
        unresolved_internal,
        opaque_external_chains,
        skipped_files: Vec::new(),
        stats,
        companion_types_dag,
    })
}

impl BorrowedDag<'_> {
    /// Streams this [`BorrowedDag`] in compact `.uhdm` flat binary format into `out`.
    ///
    /// # Errors
    ///
    /// Returns any I/O error reported by `out`.
    pub fn write_binary<W>(&self, out: &mut W) -> io::Result<()>
    where
        W: io::Write + ?Sized,
    {
        build_borrowed_dag_archive(self).write_to(out)
    }

    /// Encodes this [`BorrowedDag`] into a compact `.uhdm` flat binary byte vector.
    #[must_use]
    pub fn to_binary_vec(&self) -> Vec<u8> {
        build_borrowed_dag_archive(self).finish_to_vec()
    }
}

impl Dag {
    /// Streams this [`Dag`] in compact `.uhdm` flat binary format into `out`.
    ///
    /// # Errors
    ///
    /// Returns any I/O error reported by `out`.
    pub fn write_binary<W>(&self, out: &mut W) -> io::Result<()>
    where
        W: io::Write + ?Sized,
    {
        BorrowedDag::from_owned(self).write_binary(out)
    }

    /// Encodes this [`Dag`] into a compact `.uhdm` flat binary byte vector.
    #[must_use]
    pub fn to_binary_vec(&self) -> Vec<u8> {
        BorrowedDag::from_owned(self).to_binary_vec()
    }

    /// Decodes a compact `.uhdm` flat binary DAG from an in-memory byte slice.
    ///
    /// # Errors
    ///
    /// Returns [`io::Error`] with [`io::ErrorKind::InvalidData`] if the binary archive is corrupt
    /// or missing required DAG sections.
    pub fn read_binary(bytes: &[u8]) -> io::Result<Self> {
        let mapped = MappedFile::from_bytes(bytes);
        let archive = FlatArchive::from_mapped(mapped)?;
        decode_dag_archive(&archive)
    }

    /// Opens and decodes a compact `.uhdm` flat binary DAG directly from disk via `mmap`.
    ///
    /// # Errors
    ///
    /// Returns [`io::Error`] if the file cannot be mapped or fails `.uhdm` validation.
    pub fn open_binary(path: &Path) -> io::Result<Self> {
        let archive = FlatArchive::open(path)?;
        decode_dag_archive(&archive)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[expect(
        clippy::too_many_lines,
        reason = "constructs a representative synthetic DAG exercising all binary section variants"
    )]
    fn sample_dag(edge_count: usize) -> Dag {
        let nodes = vec![
            DagNode {
                id: "pkg/a.java::pkg.A.run".to_owned(),
                kind: DagNodeKind::Callable,
                name: "run".to_owned(),
                qualified_name: "pkg/a.java::pkg.A.run".to_owned(),
                file: "pkg/a.java".to_owned(),
                start_line: 10,
                end_line: 25,
                topo_layer: 2,
                is_test: false,
                changed: true,
                members: vec!["pkg/a.java::pkg.A.run".to_owned()],
                is_initializer: false,
                member_spans: Vec::new(),
                type_kind: None,
            },
            DagNode {
                id: "scc::pkg/b.java::pkg.B.ping".to_owned(),
                kind: DagNodeKind::RecursiveGroup,
                name: "ping +1".to_owned(),
                qualified_name: "pkg/b.java::pkg.B.ping".to_owned(),
                file: "pkg/b.java".to_owned(),
                start_line: 5,
                end_line: 40,
                topo_layer: 1,
                is_test: true,
                changed: false,
                members: vec![
                    "pkg/b.java::pkg.B.ping".to_owned(),
                    "pkg/b.java::pkg.B.pong".to_owned(),
                ],
                is_initializer: false,
                member_spans: vec![
                    DagMember {
                        id: "pkg/b.java::pkg.B.ping".to_owned(),
                        kind: DagNodeKind::Callable,
                        file: "pkg/b.java".to_owned(),
                        start_line: 5,
                        end_line: 9,
                        is_initializer: false,
                        type_kind: None,
                    },
                    DagMember {
                        id: "pkg/b.java::pkg.B.pong".to_owned(),
                        kind: DagNodeKind::Declaration,
                        file: "pkg/c.java".to_owned(),
                        start_line: 30,
                        end_line: 40,
                        is_initializer: true,
                        type_kind: None,
                    },
                ],
                type_kind: None,
            },
            DagNode {
                id: "pkg/i.java::pkg.I.exec".to_owned(),
                kind: DagNodeKind::Declaration,
                name: "exec".to_owned(),
                qualified_name: "pkg/i.java::pkg.I.exec".to_owned(),
                file: "pkg/i.java".to_owned(),
                start_line: 3,
                end_line: 3,
                topo_layer: 0,
                is_test: false,
                changed: false,
                members: vec!["pkg/i.java::pkg.I.exec".to_owned()],
                is_initializer: true,
                member_spans: Vec::new(),
                type_kind: None,
            },
        ];
        let mut edges = Vec::with_capacity(edge_count);
        for idx in 0..edge_count {
            let line = u32::try_from(idx.saturating_add(1)).unwrap_or(1);
            let rem = idx.checked_rem(3).unwrap_or(0);
            let edge = if rem == 0 {
                DagEdge::new(
                    "pkg/a.java::pkg.A.run".to_owned(),
                    "scc::pkg/b.java::pkg.B.ping".to_owned(),
                    DispatchKind::DynamicDispatch,
                    vec![line],
                )
                .with_members(None, Some("pkg/b.java::pkg.B.ping".to_owned()))
                .with_possible(Some(PossibleReason::DispatchNoEvidence))
            } else if rem == 1 {
                DagEdge::new(
                    "pkg/a.java::pkg.A.run".to_owned(),
                    "ext::java.util.List.add".to_owned(),
                    DispatchKind::Direct,
                    vec![line, line.saturating_add(1)],
                )
            } else {
                DagEdge::new(
                    "scc::pkg/b.java::pkg.B.ping".to_owned(),
                    "pkg/i.java::pkg.I.exec".to_owned(),
                    DispatchKind::Bridge,
                    Vec::new(),
                )
                .with_members(Some("pkg/b.java::pkg.B.pong".to_owned()), None)
            };
            edges.push(edge);
        }
        let external_boundaries = vec![ExternalBoundary {
            id: "ext::java.util.List.add".to_owned(),
            kind: ExternalKind::Stdlib,
            origin: "java.util".to_owned(),
            target: "java.util.List.add".to_owned(),
            topo_layer: 0,
        }];
        let intra_scc_edges = vec![DagEdge::new(
            "pkg/b.java::pkg.B.ping".to_owned(),
            "pkg/b.java::pkg.B.pong".to_owned(),
            DispatchKind::Direct,
            vec![12],
        )];
        let unresolved_internal = vec![UnresolvedCall {
            file: "pkg/a.java".to_owned(),
            line: 19,
            expression: "unknownFn()".to_owned(),
            reason: "unresolved".to_owned(),
        }];
        // The type graph carries each type's kind, on lone nodes and on group members.
        let mut lone_type = nodes[2].clone();
        lone_type.type_kind = Some(TypeKind::Enum);
        let mut type_group = nodes[1].clone();
        for (member, kind) in type_group
            .member_spans
            .iter_mut()
            .zip([TypeKind::Struct, TypeKind::Alias])
        {
            member.type_kind = Some(kind);
        }
        let companion = Dag {
            nodes: vec![lone_type, type_group],
            edges: Vec::new(),
            external_boundaries: Vec::new(),
            intra_scc_edges: Vec::new(),
            unresolved_internal: Vec::new(),
            opaque_external_chains: Vec::new(),
            skipped_files: Vec::new(),
            stats: DagStats {
                files_indexed: 1,
                callables: 1,
                edges: 0,
                unresolved: 0,
                opaque_external: 0,
                untyped_stdlib: 0,
                skipped_files: 0,
            },
            companion_types_dag: None,
        };
        let opaque_external_chains = vec![
            OpaqueChain {
                file: "pkg/a.java".to_owned(),
                line: 21,
                expression: "com/lib/Check.that().isEqualTo().isNotNull()".to_owned(),
                head: "ext::com.lib.Check.that".to_owned(),
                kind: ExternalKind::Dependency,
                calls: 2,
            },
            OpaqueChain {
                file: "pkg/a.java".to_owned(),
                line: 22,
                expression: "java/time/LocalDate.now().plusDays()".to_owned(),
                head: "ext::java.time.LocalDate.now".to_owned(),
                kind: ExternalKind::Stdlib,
                calls: 1,
            },
        ];
        Dag {
            nodes,
            edges,
            external_boundaries,
            intra_scc_edges,
            unresolved_internal,
            opaque_external_chains,
            skipped_files: Vec::new(),
            stats: DagStats {
                files_indexed: 3,
                callables: 4,
                edges: edge_count,
                unresolved: 1,
                opaque_external: 2,
                untyped_stdlib: 1,
                skipped_files: 0,
            },
            companion_types_dag: Some(Box::new(companion)),
        }
    }

    #[test]
    fn binary_roundtrip_small_and_parallel_edges() {
        for count in [3_usize, 5000_usize] {
            let dag = sample_dag(count);
            let mut buf = Vec::new();
            dag.write_binary(&mut buf).expect("write_binary");
            let decoded = Dag::read_binary(&buf).expect("read_binary");
            assert_eq!(decoded, dag);
        }
    }
}
