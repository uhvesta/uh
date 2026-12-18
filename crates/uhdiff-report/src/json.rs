//! Parallel chunked compact JSON serializer for [`Dag`] and [`BorrowedDag`].
//!
//! Emits compact JSON byte-for-byte identical to `serde_json::to_writer` while formatting large
//! node, edge, boundary, and unresolved arrays in parallel across CPU cores.

use core::num::NonZeroUsize;
use std::io;
use std::panic;
use std::thread;

use crate::{
    BorrowedDag, BorrowedDagEdge, BorrowedDagNode, BorrowedExternalBoundary, BorrowedLines,
    BorrowedMembers, Dag, DagEdge, DagNode, DagNodeKind, DagStats, ExternalBoundary,
};
use uhdiff_hir::edge::{
    Confidence, DispatchKind, ExternalKind, OpaqueChain, PossibleReason, UnresolvedCall,
};
use uhdiff_hir::hir::TypeKind;
use uhdiff_hir::parse::discover::SkippedSource;

/// Minimum slice length before spawning worker threads for an array.
const PARALLEL_THRESHOLD: usize = 2048;

/// Fixed JSON structural overhead per [`DagNode`] / [`BorrowedDagNode`] (keys, punctuation,
/// booleans, and up to three 5-digit line/layer integers).
const NODE_BASE_BYTES: usize = 176;

/// Fixed JSON structural overhead per [`DagEdge`] / [`BorrowedDagEdge`] (keys, dispatch kind,
/// punctuation, optional confidence/reason, and line numbers).
const EDGE_BASE_BYTES: usize = 128;

/// Fixed JSON structural overhead per [`ExternalBoundary`] / [`BorrowedExternalBoundary`].
const BOUNDARY_BASE_BYTES: usize = 96;

/// Fixed JSON structural overhead per [`UnresolvedCall`].
const UNRESOLVED_BASE_BYTES: usize = 72;

/// Fixed JSON structural overhead per [`OpaqueChain`].
const OPAQUE_CHAIN_BASE_BYTES: usize = 96;

/// Two-digit base-10 lookup table (`"00"`, `"01"`, ..., `"99"`).
const DIGITS2: [u8; 200] = *b"\
    0001020304050607080910111213141516171819\
    2021222324252627282930313233343536373839\
    4041424344454647484950515253545556575859\
    6061626364656667686970717273747576777879\
    8081828384858687888990919293949596979899";

#[expect(
    clippy::multiple_inherent_impl,
    reason = "JSON serialization lives in its own module alongside binary serialization"
)]
impl Dag {
    /// Writes this [`Dag`] as compact JSON matching `serde_json::to_writer` byte-for-byte.
    ///
    /// # Errors
    ///
    /// Returns any I/O error reported by `out`.
    pub fn write_compact_json<W>(&self, out: &mut W) -> io::Result<()>
    where
        W: io::Write + ?Sized,
    {
        out.write_all(br#"{"nodes":"#)?;
        write_json_array(&self.nodes, est_owned_node_bytes, out, push_owned_node)?;
        out.write_all(br#","edges":"#)?;
        write_json_array(&self.edges, est_owned_edge_bytes, out, push_owned_edge)?;
        out.write_all(br#","external_boundaries":"#)?;
        write_json_array(
            &self.external_boundaries,
            est_owned_boundary_bytes,
            out,
            push_owned_boundary,
        )?;
        if !self.intra_scc_edges.is_empty() {
            out.write_all(br#","intra_scc_edges":"#)?;
            write_json_array(
                &self.intra_scc_edges,
                est_owned_edge_bytes,
                out,
                push_owned_edge,
            )?;
        }
        out.write_all(br#","unresolved_internal":"#)?;
        write_json_array(
            &self.unresolved_internal,
            est_unresolved_bytes,
            out,
            push_unresolved_call,
        )?;
        out.write_all(br#","opaque_external_chains":"#)?;
        write_json_array(
            &self.opaque_external_chains,
            est_opaque_chain_bytes,
            out,
            push_opaque_chain,
        )?;
        if !self.skipped_files.is_empty() {
            out.write_all(br#","skipped_files":"#)?;
            write_json_array(
                &self.skipped_files,
                est_skipped_file_bytes,
                out,
                push_skipped_file,
            )?;
        }
        out.write_all(br#","stats":"#)?;
        write_stats(&self.stats, out)?;
        if let Some(companion) = self.companion_types_dag.as_deref() {
            out.write_all(br#","companion_types_dag":"#)?;
            companion.write_compact_json(out)?;
        }
        out.write_all(b"}")
    }
}

#[expect(
    clippy::multiple_inherent_impl,
    reason = "JSON serialization lives in its own module alongside binary serialization"
)]
impl BorrowedDag<'_> {
    /// Writes this [`BorrowedDag`] as compact JSON matching `serde_json::to_writer` byte-for-byte.
    ///
    /// # Errors
    ///
    /// Returns any I/O error reported by `out`.
    pub fn write_compact_json<W>(&self, out: &mut W) -> io::Result<()>
    where
        W: io::Write + ?Sized,
    {
        out.write_all(br#"{"nodes":"#)?;
        write_json_array(
            &self.nodes,
            est_borrowed_node_bytes,
            out,
            push_borrowed_node,
        )?;
        out.write_all(br#","edges":"#)?;
        write_json_array(
            &self.edges,
            est_borrowed_edge_bytes,
            out,
            push_borrowed_edge,
        )?;
        out.write_all(br#","external_boundaries":"#)?;
        write_json_array(
            &self.external_boundaries,
            est_borrowed_boundary_bytes,
            out,
            push_borrowed_boundary,
        )?;
        if !self.intra_scc_edges.is_empty() {
            out.write_all(br#","intra_scc_edges":"#)?;
            write_json_array(
                &self.intra_scc_edges,
                est_borrowed_edge_bytes,
                out,
                push_borrowed_edge,
            )?;
        }
        out.write_all(br#","unresolved_internal":"#)?;
        write_json_array(
            self.unresolved_internal,
            est_unresolved_bytes,
            out,
            push_unresolved_call,
        )?;
        out.write_all(br#","opaque_external_chains":"#)?;
        write_json_array(
            self.opaque_external_chains,
            est_opaque_chain_bytes,
            out,
            push_opaque_chain,
        )?;
        if !self.skipped_files.is_empty() {
            out.write_all(br#","skipped_files":"#)?;
            write_json_array(
                self.skipped_files,
                est_skipped_file_bytes,
                out,
                push_skipped_file,
            )?;
        }
        out.write_all(br#","stats":"#)?;
        write_stats(&self.stats, out)?;
        if let Some(companion) = self.companion_types_dag {
            out.write_all(br#","companion_types_dag":"#)?;
            companion.write_compact_json(out)?;
        }
        out.write_all(b"}")
    }
}

/// Estimates the serialized byte length of an owned [`DagNode`] without reading string contents.
#[inline]
fn est_owned_node_bytes(node: &DagNode) -> usize {
    let members_len: usize = node
        .members
        .iter()
        .map(|member| member.len().saturating_add(3))
        .sum();
    NODE_BASE_BYTES
        .saturating_add(node.id.len())
        .saturating_add(node.name.len())
        .saturating_add(node.qualified_name.len())
        .saturating_add(node.file.len())
        .saturating_add(members_len)
}

/// Estimates the serialized byte length of a [`BorrowedDagNode`] without reading string contents.
#[inline]
fn est_borrowed_node_bytes(node: &BorrowedDagNode<'_>) -> usize {
    let members_len = match &node.members {
        BorrowedMembers::Single([single]) => single.len().saturating_add(3),
        BorrowedMembers::Many(many) => many
            .iter()
            .map(|member| member.len().saturating_add(3))
            .sum(),
    };
    NODE_BASE_BYTES
        .saturating_add(node.id.len())
        .saturating_add(node.name.len())
        .saturating_add(node.qualified_name.len())
        .saturating_add(node.file.len())
        .saturating_add(members_len)
}

/// Estimates the serialized byte length of an owned [`DagEdge`] without reading string contents.
#[inline]
fn est_owned_edge_bytes(edge: &DagEdge) -> usize {
    EDGE_BASE_BYTES
        .saturating_add(edge.from.len())
        .saturating_add(edge.to.len())
        .saturating_add(edge.call_lines.len().saturating_mul(6))
        .saturating_add(
            edge.from_member
                .as_deref()
                .map_or(0, |member| member.len().saturating_add(17)),
        )
        .saturating_add(
            edge.to_member
                .as_deref()
                .map_or(0, |member| member.len().saturating_add(15)),
        )
}

/// Estimates the serialized byte length of a [`BorrowedDagEdge`] without reading string contents.
#[inline]
fn est_borrowed_edge_bytes(edge: &BorrowedDagEdge<'_>) -> usize {
    let lines_len = match &edge.call_lines {
        BorrowedLines::One(_) => 6,
        BorrowedLines::Many(many) => many.len().saturating_mul(6),
    };
    EDGE_BASE_BYTES
        .saturating_add(edge.from.len())
        .saturating_add(edge.to.len())
        .saturating_add(lines_len)
        .saturating_add(
            edge.from_member
                .map_or(0, |member| member.len().saturating_add(17)),
        )
        .saturating_add(
            edge.to_member
                .map_or(0, |member| member.len().saturating_add(15)),
        )
}

/// Estimates the serialized byte length of an owned [`ExternalBoundary`].
#[inline]
const fn est_owned_boundary_bytes(boundary: &ExternalBoundary) -> usize {
    BOUNDARY_BASE_BYTES
        .saturating_add(boundary.id.len())
        .saturating_add(boundary.origin.len())
        .saturating_add(boundary.target.len())
}

/// Estimates the serialized byte length of a [`BorrowedExternalBoundary`].
#[inline]
const fn est_borrowed_boundary_bytes(boundary: &BorrowedExternalBoundary<'_>) -> usize {
    BOUNDARY_BASE_BYTES
        .saturating_add(boundary.id.len())
        .saturating_add(boundary.origin.len())
        .saturating_add(boundary.target.len())
}

/// Estimates the serialized byte length of an [`UnresolvedCall`].
#[inline]
const fn est_unresolved_bytes(call: &UnresolvedCall) -> usize {
    UNRESOLVED_BASE_BYTES
        .saturating_add(call.file.len())
        .saturating_add(call.expression.len())
        .saturating_add(call.reason.len())
}

/// Estimates the serialized byte length of an [`OpaqueChain`].
#[inline]
const fn est_opaque_chain_bytes(chain: &OpaqueChain) -> usize {
    OPAQUE_CHAIN_BASE_BYTES
        .saturating_add(chain.file.len())
        .saturating_add(chain.expression.len())
        .saturating_add(chain.head.len())
}

/// Computes an accurate pre-allocation capacity for formatting `chunk` so the chunk buffer never
/// reallocates in the common unescaped case.
#[inline]
fn estimate_chunk_capacity<T>(chunk: &[T], estimate_item: fn(&T) -> usize) -> usize {
    let mut total = 2_usize;
    for item in chunk {
        total = total.saturating_add(estimate_item(item));
    }
    total
}

/// Writes a compact JSON array `[...]` of `items` to `out`, parallelizing large slices across
/// scoped worker threads.
fn write_json_array<T, W, F>(
    items: &[T],
    estimate_item: fn(&T) -> usize,
    out: &mut W,
    write_item: F,
) -> io::Result<()>
where
    T: Sync,
    W: io::Write + ?Sized,
    F: Fn(&mut Vec<u8>, &T) + Sync,
{
    if items.is_empty() {
        return out.write_all(b"[]");
    }

    let workers = if items.len() < PARALLEL_THRESHOLD {
        1
    } else {
        let available = thread::available_parallelism().map_or(1, NonZeroUsize::get);
        let max_useful = items
            .len()
            .checked_div(PARALLEL_THRESHOLD)
            .unwrap_or(1)
            .max(1);
        available.min(max_useful)
    };

    if workers <= 1 {
        let mut buf = Vec::with_capacity(estimate_chunk_capacity(items, estimate_item));
        buf.push(b'[');
        format_chunk_items(&mut buf, items, true, &write_item);
        buf.push(b']');
        return out.write_all(&buf);
    }

    let chunk_size = items.len().div_ceil(workers);
    let chunks: Vec<&[T]> = items.chunks(chunk_size).collect();
    let Some((first_chunk, rest_chunks)) = chunks.split_first() else {
        return out.write_all(b"[]");
    };
    let last_rest_idx = rest_chunks.len().checked_sub(1);

    thread::scope(|scope| {
        let mut handles = Vec::with_capacity(rest_chunks.len());
        let write_item_ref = &write_item;
        for (idx, chunk) in rest_chunks.iter().enumerate() {
            let is_last = last_rest_idx == Some(idx);
            let slice = *chunk;
            handles.push(scope.spawn(move || {
                let mut buf = Vec::with_capacity(estimate_chunk_capacity(slice, estimate_item));
                format_chunk_items(&mut buf, slice, false, write_item_ref);
                if is_last {
                    buf.push(b']');
                }
                buf
            }));
        }

        // Format chunk 0 on the calling thread and stream it immediately so I/O overlaps with
        // the remaining worker threads.
        let mut first_buf = Vec::with_capacity(estimate_chunk_capacity(first_chunk, estimate_item));
        first_buf.push(b'[');
        format_chunk_items(&mut first_buf, first_chunk, true, write_item_ref);
        if rest_chunks.is_empty() {
            first_buf.push(b']');
        }
        let mut write_result = out.write_all(&first_buf);
        drop(first_buf);

        for handle in handles {
            let chunk_buf = match handle.join() {
                Ok(buf) => buf,
                Err(payload) => panic::resume_unwind(payload),
            };
            if write_result.is_ok() {
                write_result = out.write_all(&chunk_buf);
            }
        }
        write_result
    })
}

/// Formats every element in `chunk` into `buf`, prepending `,` before every element except the
/// first element of the first chunk.
#[inline]
fn format_chunk_items<T, F>(buf: &mut Vec<u8>, chunk: &[T], is_first_chunk: bool, write_item: &F)
where
    F: Fn(&mut Vec<u8>, &T),
{
    let Some((first, rest)) = chunk.split_first() else {
        return;
    };
    if !is_first_chunk {
        buf.push(b',');
    }
    write_item(buf, first);
    for item in rest {
        buf.push(b',');
        write_item(buf, item);
    }
}

/// Writes [`DagStats`] as a compact JSON object.
fn write_stats<W>(stats: &DagStats, out: &mut W) -> io::Result<()>
where
    W: io::Write + ?Sized,
{
    let mut buf = Vec::with_capacity(160);
    buf.extend_from_slice(br#"{"files_indexed":"#);
    push_usize(&mut buf, stats.files_indexed);
    buf.extend_from_slice(br#","callables":"#);
    push_usize(&mut buf, stats.callables);
    buf.extend_from_slice(br#","edges":"#);
    push_usize(&mut buf, stats.edges);
    buf.extend_from_slice(br#","unresolved":"#);
    push_usize(&mut buf, stats.unresolved);
    buf.extend_from_slice(br#","opaque_external":"#);
    push_usize(&mut buf, stats.opaque_external);
    buf.extend_from_slice(br#","untyped_stdlib":"#);
    push_usize(&mut buf, stats.untyped_stdlib);
    if stats.skipped_files != 0 {
        buf.extend_from_slice(br#","skipped_files":"#);
        push_usize(&mut buf, stats.skipped_files);
    }
    buf.push(b'}');
    out.write_all(&buf)
}

/// Appends an owned [`DagNode`] as a compact JSON object.
fn push_owned_node(buf: &mut Vec<u8>, node: &DagNode) {
    push_node_prefix(
        buf,
        &node.id,
        node.kind,
        &node.name,
        &node.qualified_name,
        &node.file,
        node.start_line,
        node.end_line,
        node.topo_layer,
        node.is_test,
        node.changed,
    );
    if let Some((first, rest)) = node.members.split_first() {
        push_json_str(buf, first);
        for member in rest {
            buf.push(b',');
            push_json_str(buf, member);
        }
    }
    buf.push(b']');
    push_node_suffix(
        buf,
        node.is_initializer,
        node.type_kind,
        node.member_spans.iter().map(|member| {
            (
                member.id.as_str(),
                member.kind,
                member.file.as_str(),
                member.start_line,
                member.end_line,
                member.is_initializer,
                member.type_kind,
            )
        }),
    );
}

/// Appends a [`BorrowedDagNode`] as a compact JSON object.
fn push_borrowed_node(buf: &mut Vec<u8>, node: &BorrowedDagNode<'_>) {
    push_node_prefix(
        buf,
        node.id,
        node.kind,
        &node.name,
        &node.qualified_name,
        node.file,
        node.start_line,
        node.end_line,
        node.topo_layer,
        node.is_test,
        node.changed,
    );
    match &node.members {
        BorrowedMembers::Single([single]) => push_json_str(buf, single),
        BorrowedMembers::Many(many) => {
            if let Some((first, rest)) = many.split_first() {
                push_json_str(buf, first);
                for member in rest {
                    buf.push(b',');
                    push_json_str(buf, member);
                }
            }
        }
    }
    buf.push(b']');
    push_node_suffix(
        buf,
        node.is_initializer,
        node.type_kind,
        node.member_spans.iter().map(|member| {
            (
                member.id,
                member.kind,
                member.file,
                member.start_line,
                member.end_line,
                member.is_initializer,
                member.type_kind,
            )
        }),
    );
}

/// One `member_spans` entry: `(id, kind, file, start_line, end_line, is_initializer,
/// type_kind)`.
type MemberSpanFields<'item> = (
    &'item str,
    DagNodeKind,
    &'item str,
    u32,
    u32,
    bool,
    Option<TypeKind>,
);

/// Appends `,"type_kind":"..."` when `kind` is set.
fn push_type_kind(buf: &mut Vec<u8>, kind: Option<TypeKind>) {
    if let Some(found) = kind {
        buf.extend_from_slice(br#","type_kind":""#);
        buf.extend_from_slice(found.as_str().as_bytes());
        buf.push(b'"');
    }
}

/// Appends the optional `is_initializer`, `member_spans` and `type_kind` node fields and the
/// closing `}`.
fn push_node_suffix<'item, I>(
    buf: &mut Vec<u8>,
    is_initializer: bool,
    type_kind: Option<TypeKind>,
    member_spans: I,
) where
    I: ExactSizeIterator<Item = MemberSpanFields<'item>>,
{
    if is_initializer {
        buf.extend_from_slice(br#","is_initializer":true"#);
    }
    if member_spans.len() > 0 {
        buf.extend_from_slice(br#","member_spans":["#);
        for (idx, (id, kind, file, start_line, end_line, member_init, member_type)) in
            member_spans.enumerate()
        {
            if idx > 0 {
                buf.push(b',');
            }
            buf.extend_from_slice(br#"{"id":"#);
            push_json_str(buf, id);
            buf.extend_from_slice(dag_member_kind_and_file_key(kind));
            push_json_str(buf, file);
            buf.extend_from_slice(br#","start_line":"#);
            push_u32(buf, start_line);
            buf.extend_from_slice(br#","end_line":"#);
            push_u32(buf, end_line);
            if member_init {
                buf.extend_from_slice(br#","is_initializer":true"#);
            }
            push_type_kind(buf, member_type);
            buf.push(b'}');
        }
        buf.push(b']');
    }
    push_type_kind(buf, type_kind);
    buf.push(b'}');
}

/// Appends all [`DagNode`] fields up to and including `"members":[`.
#[expect(
    clippy::too_many_arguments,
    reason = "mirrors DagNode fields verbatim for zero-copy sharing with BorrowedDagNode"
)]
#[inline]
fn push_node_prefix(
    buf: &mut Vec<u8>,
    id: &str,
    kind: DagNodeKind,
    name: &str,
    qualified_name: &str,
    file: &str,
    start_line: u32,
    end_line: u32,
    topo_layer: u32,
    is_test: bool,
    changed: bool,
) {
    buf.extend_from_slice(br#"{"id":"#);
    push_json_str(buf, id);
    buf.extend_from_slice(dag_node_kind_and_name_key(kind));
    push_json_str(buf, name);
    buf.extend_from_slice(br#","qualified_name":"#);
    push_json_str(buf, qualified_name);
    buf.extend_from_slice(br#","file":"#);
    push_json_str(buf, file);
    buf.extend_from_slice(br#","start_line":"#);
    push_u32(buf, start_line);
    buf.extend_from_slice(br#","end_line":"#);
    push_u32(buf, end_line);
    buf.extend_from_slice(br#","topo_layer":"#);
    push_u32(buf, topo_layer);
    buf.extend_from_slice(node_flags_and_members_key(is_test, changed));
}

/// Appends an owned [`DagEdge`] as a compact JSON object.
fn push_owned_edge(buf: &mut Vec<u8>, edge: &DagEdge) {
    push_edge_fields(
        buf,
        &edge.from,
        &edge.to,
        edge.dispatch,
        &edge.call_lines,
        edge.confidence,
        edge.reason,
        edge.from_member.as_deref(),
        edge.to_member.as_deref(),
    );
}

/// Appends a [`BorrowedDagEdge`] as a compact JSON object.
fn push_borrowed_edge(buf: &mut Vec<u8>, edge: &BorrowedDagEdge<'_>) {
    let lines = match &edge.call_lines {
        BorrowedLines::One(single) => single.as_slice(),
        BorrowedLines::Many(many) => many.as_slice(),
    };
    push_edge_fields(
        buf,
        edge.from,
        edge.to,
        edge.dispatch,
        lines,
        edge.confidence,
        edge.reason,
        edge.from_member,
        edge.to_member,
    );
}

/// Appends all [`DagEdge`] fields as a compact JSON object.
#[expect(
    clippy::too_many_arguments,
    reason = "mirrors DagEdge fields verbatim for zero-copy sharing with BorrowedDagEdge"
)]
#[inline]
fn push_edge_fields(
    buf: &mut Vec<u8>,
    from: &str,
    to: &str,
    dispatch: DispatchKind,
    call_lines: &[u32],
    confidence: Confidence,
    reason: Option<PossibleReason>,
    from_member: Option<&str>,
    to_member: Option<&str>,
) {
    buf.extend_from_slice(br#"{"from":"#);
    push_json_str(buf, from);
    buf.extend_from_slice(br#","to":"#);
    push_json_str(buf, to);
    buf.extend_from_slice(dispatch_and_call_lines_key(dispatch));
    match call_lines {
        [] => {}
        [single] => push_u32(buf, *single),
        [first, rest @ ..] => {
            push_u32(buf, *first);
            for &line in rest {
                buf.push(b',');
                push_u32(buf, line);
            }
        }
    }
    buf.push(b']');
    if !confidence.is_certain() {
        buf.extend_from_slice(br#","confidence":"possible""#);
    }
    if let Some(why) = reason {
        buf.extend_from_slice(possible_reason_field(why));
    }
    if let Some(member) = from_member {
        buf.extend_from_slice(br#","from_member":"#);
        push_json_str(buf, member);
    }
    if let Some(member) = to_member {
        buf.extend_from_slice(br#","to_member":"#);
        push_json_str(buf, member);
    }
    buf.push(b'}');
}

/// Appends an owned [`ExternalBoundary`] as a compact JSON object.
fn push_owned_boundary(buf: &mut Vec<u8>, boundary: &ExternalBoundary) {
    push_boundary_fields(
        buf,
        &boundary.id,
        boundary.kind,
        &boundary.origin,
        &boundary.target,
        boundary.topo_layer,
    );
}

/// Appends a [`BorrowedExternalBoundary`] as a compact JSON object.
fn push_borrowed_boundary(buf: &mut Vec<u8>, boundary: &BorrowedExternalBoundary<'_>) {
    push_boundary_fields(
        buf,
        boundary.id,
        boundary.kind,
        boundary.origin,
        boundary.target,
        boundary.topo_layer,
    );
}

/// Appends all [`ExternalBoundary`] fields as a compact JSON object.
#[inline]
fn push_boundary_fields(
    buf: &mut Vec<u8>,
    id: &str,
    kind: ExternalKind,
    origin: &str,
    target: &str,
    topo_layer: u32,
) {
    buf.extend_from_slice(br#"{"id":"#);
    push_json_str(buf, id);
    buf.extend_from_slice(external_kind_and_origin_key(kind));
    push_json_str(buf, origin);
    buf.extend_from_slice(br#","target":"#);
    push_json_str(buf, target);
    buf.extend_from_slice(br#","topo_layer":"#);
    push_u32(buf, topo_layer);
    buf.push(b'}');
}

/// Appends an [`UnresolvedCall`] as a compact JSON object.
fn push_unresolved_call(buf: &mut Vec<u8>, call: &UnresolvedCall) {
    buf.extend_from_slice(br#"{"file":"#);
    push_json_str(buf, &call.file);
    buf.extend_from_slice(br#","line":"#);
    push_u32(buf, call.line);
    buf.extend_from_slice(br#","expression":"#);
    push_json_str(buf, &call.expression);
    buf.extend_from_slice(br#","reason":"#);
    push_json_str(buf, &call.reason);
    buf.push(b'}');
}

/// Estimated JSON bytes of one [`SkippedSource`].
const fn est_skipped_file_bytes(skipped: &SkippedSource) -> usize {
    32_usize
        .saturating_add(skipped.rel_path.len())
        .saturating_add(skipped.reason.len())
}

/// Appends a [`SkippedSource`] as a compact JSON object.
fn push_skipped_file(buf: &mut Vec<u8>, skipped: &SkippedSource) {
    buf.extend_from_slice(br#"{"file":"#);
    push_json_str(buf, &skipped.rel_path);
    buf.extend_from_slice(br#","reason":"#);
    push_json_str(buf, skipped.reason);
    buf.push(b'}');
}

/// Appends an [`OpaqueChain`] as a compact JSON object.
fn push_opaque_chain(buf: &mut Vec<u8>, chain: &OpaqueChain) {
    buf.extend_from_slice(br#"{"file":"#);
    push_json_str(buf, &chain.file);
    buf.extend_from_slice(br#","line":"#);
    push_u32(buf, chain.line);
    buf.extend_from_slice(br#","expression":"#);
    push_json_str(buf, &chain.expression);
    buf.extend_from_slice(br#","head":"#);
    push_json_str(buf, &chain.head);
    buf.extend_from_slice(match chain.kind {
        ExternalKind::Stdlib => br#","kind":"stdlib","calls":"#.as_slice(),
        ExternalKind::Dependency => br#","kind":"dependency","calls":"#.as_slice(),
        ExternalKind::Interface => br#","kind":"interface","calls":"#.as_slice(),
        ExternalKind::Generated => br#","kind":"generated","calls":"#.as_slice(),
    });
    push_u32(buf, chain.calls);
    buf.push(b'}');
}

/// Returns `,"kind":"...","name":` for [`DagNodeKind`].
#[inline]
const fn dag_node_kind_and_name_key(kind: DagNodeKind) -> &'static [u8] {
    match kind {
        DagNodeKind::Callable => br#","kind":"callable","name":"#,
        DagNodeKind::RecursiveGroup => br#","kind":"recursive_group","name":"#,
        DagNodeKind::Declaration => br#","kind":"declaration","name":"#,
    }
}

/// Returns `,"kind":"...","file":` for a [`crate::DagMember`] kind.
#[inline]
const fn dag_member_kind_and_file_key(kind: DagNodeKind) -> &'static [u8] {
    match kind {
        DagNodeKind::Callable => br#","kind":"callable","file":"#,
        DagNodeKind::RecursiveGroup => br#","kind":"recursive_group","file":"#,
        DagNodeKind::Declaration => br#","kind":"declaration","file":"#,
    }
}

/// Returns `,"is_test":...,"changed":...,"members":[` for `(is_test, changed)`.
#[inline]
const fn node_flags_and_members_key(is_test: bool, changed: bool) -> &'static [u8] {
    match (is_test, changed) {
        (false, false) => br#","is_test":false,"changed":false,"members":["#,
        (true, false) => br#","is_test":true,"changed":false,"members":["#,
        (false, true) => br#","is_test":false,"changed":true,"members":["#,
        (true, true) => br#","is_test":true,"changed":true,"members":["#,
    }
}

/// Returns `,"dispatch":"...","call_lines":[` for [`DispatchKind`].
#[inline]
const fn dispatch_and_call_lines_key(kind: DispatchKind) -> &'static [u8] {
    match kind {
        DispatchKind::Direct => br#","dispatch":"direct","call_lines":["#,
        DispatchKind::DynamicDispatch => br#","dispatch":"dynamic_dispatch","call_lines":["#,
        DispatchKind::NonVirtual => br#","dispatch":"non_virtual","call_lines":["#,
        DispatchKind::Override => br#","dispatch":"override","call_lines":["#,
        DispatchKind::Bridge => br#","dispatch":"bridge","call_lines":["#,
        DispatchKind::StructField => br#","dispatch":"struct_field","call_lines":["#,
        DispatchKind::Embeds => br#","dispatch":"embeds","call_lines":["#,
        DispatchKind::Implements => br#","dispatch":"implements","call_lines":["#,
        DispatchKind::TypeAlias => br#","dispatch":"type_alias","call_lines":["#,
        DispatchKind::Generated => br#","dispatch":"generated","call_lines":["#,
        DispatchKind::FunctionRef => br#","dispatch":"function_ref","call_lines":["#,
    }
}

/// Returns `,"kind":"...","origin":` for [`ExternalKind`].
#[inline]
const fn external_kind_and_origin_key(kind: ExternalKind) -> &'static [u8] {
    match kind {
        ExternalKind::Stdlib => br#","kind":"stdlib","origin":"#,
        ExternalKind::Dependency => br#","kind":"dependency","origin":"#,
        ExternalKind::Interface => br#","kind":"interface","origin":"#,
        ExternalKind::Generated => br#","kind":"generated","origin":"#,
    }
}

/// Returns `,"reason":"..."` for [`PossibleReason`].
#[inline]
const fn possible_reason_field(reason: PossibleReason) -> &'static [u8] {
    match reason {
        PossibleReason::AmbiguousOverload => br#","reason":"ambiguous-overload""#,
        PossibleReason::DispatchNoEvidence => br#","reason":"dispatch-no-evidence""#,
        PossibleReason::FallbackNameMatch => br#","reason":"fallback-name-match""#,
        PossibleReason::UnresolvedInclude => br#","reason":"unresolved-include""#,
        PossibleReason::AlternativeDefinition => br#","reason":"alternative-definition""#,
        PossibleReason::ReassignableBinding => br#","reason":"reassignable-binding""#,
        PossibleReason::DecoratorWrapped => br#","reason":"decorator-wrapped""#,
        PossibleReason::ExternalShadowing => br#","reason":"external-shadowing""#,
        PossibleReason::UnionMember => br#","reason":"union-member""#,
        PossibleReason::ExternalPassthrough => br#","reason":"external-passthrough""#,
    }
}

/// Appends a base-10 `u32` to `buf` using a 2-digit lookup table.
#[inline]
#[expect(
    clippy::integer_division,
    clippy::integer_division_remainder_used,
    reason = "base-10 decimal formatting"
)]
fn push_u32(buf: &mut Vec<u8>, mut value: u32) {
    if value < 10 {
        let digit = u8::try_from(value).unwrap_or(0);
        buf.push(b'0'.wrapping_add(digit));
        return;
    }
    if value < 100 {
        let pair = usize::try_from(value).unwrap_or(0).saturating_mul(2);
        if let Some(digits) = DIGITS2.get(pair..pair.saturating_add(2)) {
            buf.extend_from_slice(digits);
        }
        return;
    }
    if value < 10_000 {
        let hi = value / 100;
        let lo = usize::try_from(value % 100).unwrap_or(0).saturating_mul(2);
        if hi < 10 {
            let d0 = b'0'.wrapping_add(u8::try_from(hi).unwrap_or(0));
            if let Some(&[d1, d2]) = DIGITS2.get(lo..lo.saturating_add(2)) {
                buf.extend_from_slice(&[d0, d1, d2]);
            }
        } else {
            let hi_pair = usize::try_from(hi).unwrap_or(0).saturating_mul(2);
            if let (Some(&[d0, d1]), Some(&[d2, d3])) = (
                DIGITS2.get(hi_pair..hi_pair.saturating_add(2)),
                DIGITS2.get(lo..lo.saturating_add(2)),
            ) {
                buf.extend_from_slice(&[d0, d1, d2, d3]);
            }
        }
        return;
    }
    let mut tmp = [0_u8; 10];
    let mut pos = tmp.len();
    while value >= 100 {
        let rem = usize::try_from(value % 100).unwrap_or(0).saturating_mul(2);
        value /= 100;
        pos = pos.saturating_sub(2);
        if let (Some(dst), Some(src)) = (
            tmp.get_mut(pos..pos.saturating_add(2)),
            DIGITS2.get(rem..rem.saturating_add(2)),
        ) {
            dst.copy_from_slice(src);
        }
    }
    if value < 10 {
        pos = pos.saturating_sub(1);
        if let Some(slot) = tmp.get_mut(pos) {
            *slot = b'0'.wrapping_add(u8::try_from(value).unwrap_or(0));
        }
    } else {
        let pair = usize::try_from(value).unwrap_or(0).saturating_mul(2);
        pos = pos.saturating_sub(2);
        if let (Some(dst), Some(src)) = (
            tmp.get_mut(pos..pos.saturating_add(2)),
            DIGITS2.get(pair..pair.saturating_add(2)),
        ) {
            dst.copy_from_slice(src);
        }
    }
    if let Some(slice) = tmp.get(pos..) {
        buf.extend_from_slice(slice);
    }
}

/// Appends a base-10 `usize` to `buf`.
#[inline]
#[expect(
    clippy::integer_division,
    clippy::integer_division_remainder_used,
    reason = "base-10 decimal formatting"
)]
fn push_usize(buf: &mut Vec<u8>, mut value: usize) {
    if value < 10 {
        let digit = u8::try_from(value).unwrap_or(0);
        buf.push(b'0'.wrapping_add(digit));
        return;
    }
    let mut tmp = [0_u8; 20];
    let mut pos = tmp.len();
    while value > 0 {
        pos = pos.saturating_sub(1);
        let (quot, rem) = (value / 10, value % 10);
        if let Some(slot) = tmp.get_mut(pos) {
            let digit = u8::try_from(rem).unwrap_or(0);
            *slot = b'0'.wrapping_add(digit);
        }
        value = quot;
    }
    if let Some(slice) = tmp.get(pos..) {
        buf.extend_from_slice(slice);
    }
}

/// Returns `true` when `byte` requires escaping in a JSON string literal per `serde_json`.
#[inline]
const fn needs_escape(byte: u8) -> bool {
    byte < 0x20 || byte == b'"' || byte == b'\\'
}

/// SWAR test returning `true` iff any of the 8 bytes in `word` requires JSON escaping
/// (`byte < 0x20 || byte == b'"' || byte == b'\\'`).
#[inline]
const fn word_needs_escape(word: u64) -> bool {
    const LO: u64 = 0x0101_0101_0101_0101;
    const HI: u64 = 0x8080_8080_8080_8080;
    const SPACE: u64 = 0x2020_2020_2020_2020;
    const QUOTE: u64 = 0x2222_2222_2222_2222;
    const SLASH: u64 = 0x5C5C_5C5C_5C5C_5C5C;

    let lt_space = word.wrapping_sub(SPACE) & !word;
    let xq = word ^ QUOTE;
    let eq_quote = xq.wrapping_sub(LO) & !xq;
    let xs = word ^ SLASH;
    let eq_slash = xs.wrapping_sub(LO) & !xs;
    ((lt_space | eq_quote | eq_slash) & HI) != 0
}

/// Finds the first byte index in `bytes` that requires JSON escaping, scanning 8 bytes per step.
#[inline]
#[expect(
    clippy::little_endian_bytes,
    reason = "SWAR byte-lane scan is symmetric across all 8 lanes"
)]
fn find_first_escape(bytes: &[u8]) -> Option<usize> {
    let mut offset = 0_usize;
    let (chunks, remainder) = bytes.as_chunks::<8>();
    for chunk in chunks {
        if word_needs_escape(u64::from_le_bytes(*chunk)) {
            for (rel, &byte) in chunk.iter().enumerate() {
                if needs_escape(byte) {
                    return Some(offset.saturating_add(rel));
                }
            }
        }
        offset = offset.saturating_add(8);
    }
    for (rel, &byte) in remainder.iter().enumerate() {
        if needs_escape(byte) {
            return Some(offset.saturating_add(rel));
        }
    }
    None
}

/// Appends `value` as a quoted JSON string literal matching `serde_json` byte-for-byte.
#[inline]
fn push_json_str(buf: &mut Vec<u8>, value: &str) {
    let bytes = value.as_bytes();
    buf.push(b'"');
    if let Some(first) = find_first_escape(bytes) {
        push_json_str_escaped(buf, bytes, first);
    } else {
        buf.extend_from_slice(bytes);
        buf.push(b'"');
    }
}

/// Cold path for [`push_json_str`] when at least one byte requires JSON escaping.
#[cold]
fn push_json_str_escaped(buf: &mut Vec<u8>, bytes: &[u8], first: usize) {
    const HEX: [u8; 16] = *b"0123456789abcdef";
    let mut start = 0_usize;
    let mut idx = first;
    while let Some(&byte) = bytes.get(idx) {
        if !needs_escape(byte) {
            idx = idx.saturating_add(1);
            continue;
        }
        if let Some(plain) = bytes.get(start..idx) {
            buf.extend_from_slice(plain);
        }
        match byte {
            b'"' => buf.extend_from_slice(br#"\""#),
            b'\\' => buf.extend_from_slice(br"\\"),
            0x08 => buf.extend_from_slice(br"\b"),
            0x0C => buf.extend_from_slice(br"\f"),
            b'\n' => buf.extend_from_slice(br"\n"),
            b'\r' => buf.extend_from_slice(br"\r"),
            b'\t' => buf.extend_from_slice(br"\t"),
            ctrl => {
                let hi = HEX.get(usize::from(ctrl >> 4_u8)).copied().unwrap_or(b'0');
                let lo = HEX
                    .get(usize::from(ctrl & 0x0F_u8))
                    .copied()
                    .unwrap_or(b'0');
                buf.extend_from_slice(&[b'\\', b'u', b'0', b'0', hi, lo]);
            }
        }
        idx = idx.saturating_add(1);
        start = idx;
    }
    if let Some(tail) = bytes.get(start..) {
        buf.extend_from_slice(tail);
    }
    buf.push(b'"');
}

#[cfg(test)]
mod tests {
    use super::{push_json_str, push_u32, push_usize};

    #[test]
    fn escapes_control_chars_quotes_and_backslashes() {
        let mut buf = Vec::new();
        push_json_str(
            &mut buf,
            "plain \"quote\" \\slash\\ \x08\x0c\n\r\t \x00\x1b\x1f \x7f caf\u{e9} \u{1f680}",
        );
        assert_eq!(
            String::from_utf8(buf).expect("valid utf8"),
            "\"plain \\\"quote\\\" \\\\slash\\\\ \\b\\f\\n\\r\\t \\u0000\\u001b\\u001f \x7f caf\u{e9} \u{1f680}\""
        );
    }

    #[test]
    fn formats_integers_accurately() {
        for value in [
            0_u32,
            1,
            9,
            10,
            42,
            99,
            100,
            999,
            1000,
            9999,
            10_000,
            123_456,
            u32::MAX,
        ] {
            let mut buf = Vec::new();
            push_u32(&mut buf, value);
            assert_eq!(
                String::from_utf8(buf).expect("valid utf8"),
                value.to_string()
            );
        }
        for value in [0_usize, 1, 9, 10, 123_456_789, usize::MAX] {
            let mut buf = Vec::new();
            push_usize(&mut buf, value);
            assert_eq!(
                String::from_utf8(buf).expect("valid utf8"),
                value.to_string()
            );
        }
    }
}
