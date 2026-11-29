//! Lowering of [`seated_tree::SeatedTree`] into a compact, language-agnostic structural tree.

use alloc::vec::Vec;
use core::hash::{Hash, Hasher};

use seated_tree::{SeatedNode, SeatedTree};

/// Index into a [`SyntaxArena`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct NodeId(pub u32);

/// Byte span in the original scope source text.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ByteSpan {
    /// Inclusive UTF-8 start byte offset.
    pub start: u32,
    /// Exclusive UTF-8 end byte offset.
    pub end: u32,
}

/// Kind of structural node in a [`SyntaxArena`].
#[derive(Debug, Clone)]
pub(crate) enum NodeKind {
    /// Leaf syntax token (identifier, literal, keyword, operator, punctuation, comment).
    Atom {
        /// Byte span of the token in the scope source.
        span: ByteSpan,
    },
    /// Compound syntax node with matched open/close delimiter tokens and child list.
    List {
        /// Opening delimiter span (e.g. `{`, `(`, `[`).
        open_span: ByteSpan,
        /// Closing delimiter span (e.g. `}`, `)`, `]`).
        close_span: ByteSpan,
        /// First child in sibling-linked list, if non-empty.
        first_child: Option<NodeId>,
    },
}

/// One node stored in a [`SyntaxArena`].
#[derive(Debug, Clone)]
pub(crate) struct SyntaxNode {
    /// Next sibling in the parent's child list, if any.
    pub next_sibling: Option<NodeId>,
    /// Bottom-up structural content hash (whitespace- and position-invariant).
    pub hash: u64,
    /// Total token weight of this subtree (atoms + delimiter tokens, at least 1).
    pub subtree_size: u32,
    /// Node payload (`Atom` or `List`).
    pub kind: NodeKind,
}

/// Compact flat arena holding the lowered structural syntax tree for one side of a diff.
#[derive(Debug, Clone)]
pub(crate) struct SyntaxArena<'src> {
    /// Original scope source text.
    source: &'src str,
    /// Precomputed byte offsets of each line start (0-based index -> byte offset).
    line_starts: Vec<usize>,
    /// Arena of lowered structural nodes.
    nodes: Vec<SyntaxNode>,
    /// First top-level child node of the lowered root, if any.
    root_first_child: Option<NodeId>,
}

/// FNV-1a 64-bit offset basis.
const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
/// FNV-1a 64-bit prime.
const FNV_PRIME: u64 = 0x0100_0000_01b3;
/// Structural hash tag for atom nodes.
const TAG_ATOM: u8 = 1;
/// Structural hash tag for list nodes.
const TAG_LIST: u8 = 2;

/// Fast deterministic 64-bit FNV-1a hasher for structural subtree hashing.
#[derive(Debug, Clone, Copy)]
struct FnvHasher {
    /// Running hash state.
    state: u64,
}

impl FnvHasher {
    /// Creates a new FNV-1a hasher.
    const fn new() -> Self {
        Self { state: FNV_OFFSET }
    }
}

#[expect(
    clippy::missing_trait_methods,
    reason = "Hasher default methods delegate to write()"
)]
impl Hasher for FnvHasher {
    fn finish(&self) -> u64 {
        self.state
    }

    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.state ^= u64::from(byte);
            self.state = self.state.wrapping_mul(FNV_PRIME);
        }
    }
}

/// Returns `true` if `(open_text, close_text)` form a recognized balanced delimiter pair.
fn is_delimiter_pair(open_text: &str, close_text: &str) -> bool {
    matches!(
        (open_text, close_text),
        ("{" | "${" | "#{", "}")
            | ("(", ")")
            | ("[", "]")
            | ("<", ">")
            | ("|", "|")
            | ("\"", "\"")
            | ("'", "'")
            | ("`", "`")
    )
}

/// Computes the byte offsets of the start of each line in `source`.
fn compute_line_starts(source: &str) -> Vec<usize> {
    let mut starts = Vec::with_capacity(64);
    starts.push(0_usize);
    for (idx, byte) in source.bytes().enumerate() {
        if byte == b'\n' {
            starts.push(idx.saturating_add(1));
        }
    }
    starts
}

impl<'src> SyntaxArena<'src> {
    /// Lowers a parsed [`SeatedTree`] into a [`SyntaxArena`].
    pub(crate) fn from_seated_tree(source: &'src str, tree: &SeatedTree<'_>) -> Self {
        Self::from_seated_tree_window(source, tree, 0)
    }

    /// Lowers the portion of `tree` falling within `[byte_offset .. byte_offset + source.len()]`
    /// into a [`SyntaxArena`] backed by `source`.
    ///
    /// Used when a standalone member snippet is parsed inside a synthetic wrapper (e.g. a
    /// synthetic `class __scope__ { ... }` block) so wrapper tokens are excluded and all spans
    /// remain exact relative to `source`.
    pub(crate) fn from_seated_tree_window(
        source: &'src str,
        tree: &SeatedTree<'_>,
        byte_offset: usize,
    ) -> Self {
        let mut arena = Self {
            source,
            line_starts: compute_line_starts(source),
            nodes: Vec::with_capacity(tree.node_count().min(4096)),
            root_first_child: None,
        };
        let root = tree.root_node();
        let mut top_level: Vec<NodeId> = Vec::new();
        arena.lower_into(root, byte_offset, &mut top_level);
        arena.link_siblings(&top_level);
        arena.root_first_child = top_level.first().copied();
        arena
    }

    /// Returns the first top-level node of the lowered syntax tree, if non-empty.
    pub(crate) const fn root_first_child(&self) -> Option<NodeId> {
        self.root_first_child
    }

    /// Looks up a node by [`NodeId`].
    pub(crate) fn node(&self, id: NodeId) -> Option<&SyntaxNode> {
        let idx = usize::try_from(id.0).ok()?;
        self.nodes.get(idx)
    }

    /// Returns the source text slice covered by `span`, or `""` if out of bounds.
    pub(crate) fn span_text(&self, span: ByteSpan) -> &'src str {
        let start = usize::try_from(span.start).unwrap_or(usize::MAX);
        let end = usize::try_from(span.end).unwrap_or(usize::MAX);
        self.source.get(start..end).unwrap_or("")
    }

    /// Returns the `(open_text, close_text)` delimiter pair for a list node.
    pub(crate) fn list_delimiters(&self, id: NodeId) -> Option<(&'src str, &'src str)> {
        let node = self.node(id)?;
        match node.kind {
            NodeKind::List {
                open_span,
                close_span,
                first_child: _,
            } => Some((self.span_text(open_span), self.span_text(close_span))),
            NodeKind::Atom { span: _ } => None,
        }
    }

    /// Converts a UTF-8 byte offset in `self.source` to 1-based `(scope_line, utf16_col)`.
    pub(crate) fn byte_to_line_col(&self, byte_offset: usize) -> (u32, u32) {
        let clamped = byte_offset.min(self.source.len());
        let line_idx = self
            .line_starts
            .partition_point(|&start| start <= clamped)
            .saturating_sub(1);
        let line_start = self.line_starts.get(line_idx).copied().unwrap_or(0);
        let prefix = self.source.get(line_start..clamped).unwrap_or("");
        let utf16_col = prefix.encode_utf16().count().saturating_add(1);
        let line_num = u32::try_from(line_idx.saturating_add(1)).unwrap_or(u32::MAX);
        let col_num = u32::try_from(utf16_col).unwrap_or(u32::MAX);
        (line_num, col_num)
    }

    /// Returns the 1-based UTF-16 end column (exclusive) for `scope_line` (1-based).
    pub(crate) fn line_end_col(&self, scope_line: u32) -> u32 {
        let line_idx = usize::try_from(scope_line.saturating_sub(1)).unwrap_or(0);
        let start = self.line_starts.get(line_idx).copied().unwrap_or(0);
        let raw_end = self
            .line_starts
            .get(line_idx.saturating_add(1))
            .copied()
            .unwrap_or(self.source.len());
        let slice = self.source.get(start..raw_end).unwrap_or("");
        let trimmed = slice.trim_end_matches(['\n', '\r']);
        let utf16_len = trimmed.encode_utf16().count().saturating_add(1);
        u32::try_from(utf16_len).unwrap_or(u32::MAX)
    }

    /// Pushes a new [`SyntaxNode`] into the arena and returns its [`NodeId`].
    fn push_node(&mut self, node: SyntaxNode) -> Option<NodeId> {
        let raw_id = u32::try_from(self.nodes.len()).ok()?;
        self.nodes.push(node);
        Some(NodeId(raw_id))
    }

    /// Sets `next_sibling` on `node_id`.
    fn set_next_sibling(&mut self, node_id: NodeId, next: Option<NodeId>) {
        if let Ok(idx) = usize::try_from(node_id.0)
            && let Some(slot) = self.nodes.get_mut(idx)
        {
            slot.next_sibling = next;
        }
    }

    /// Links `children` in order via `next_sibling`, terminating the last with `None`.
    fn link_siblings(&mut self, children: &[NodeId]) {
        for window in children.windows(2) {
            if let (Some(&curr), Some(&next)) = (window.first(), window.get(1)) {
                self.set_next_sibling(curr, Some(next));
            }
        }
        if let Some(&last_id) = children.last() {
            self.set_next_sibling(last_id, None);
        }
    }

    /// Recursively lowers a [`SeatedNode`] into `out`, flattening non-delimited CST wrappers.
    ///
    /// Only CST nodes whose first and last leaf children form a balanced delimiter pair
    /// (`{...}`, `(...)`, `[...]`, `<...>`, quotes, etc.) emit a [`NodeKind::List`]. All other
    /// intermediate CST nodes inline their lowered children directly into `out`, keeping tree
    /// depth shallow and preventing state-space blowup during structural search.
    fn lower_into(&mut self, ts_node: SeatedNode<'_>, byte_offset: usize, out: &mut Vec<NodeId>) {
        let raw_start = ts_node.start_byte();
        let raw_end = ts_node.end_byte();
        if raw_end <= raw_start {
            return;
        }

        let win_start = byte_offset;
        let win_end = byte_offset.saturating_add(self.source.len());
        if raw_end <= win_start || raw_start >= win_end {
            return;
        }

        let raw_children: Vec<SeatedNode<'_>> = ts_node.children().collect();

        // If this node straddles the wrapper window boundary (e.g. a synthetic enclosing class or
        // class body), descend into its children without emitting a wrapper list or atom.
        if raw_start < win_start || raw_end > win_end {
            for &child in &raw_children {
                self.lower_into(child, byte_offset, out);
            }
            return;
        }

        let start_byte = raw_start.saturating_sub(byte_offset);
        let end_byte = raw_end.saturating_sub(byte_offset);
        if raw_children.is_empty() {
            if let Some(atom_id) = self.lower_atom(start_byte, end_byte) {
                out.push(atom_id);
            }
            return;
        }

        // Check if the first and last leaf children form a matched delimiter pair.
        if raw_children.len() >= 2
            && let (Some(first), Some(last)) = (raw_children.first(), raw_children.last())
            && first.children().next().is_none()
            && last.children().next().is_none()
            && first.start_byte() >= win_start
            && last.end_byte() <= win_end
        {
            let first_start = first.start_byte().saturating_sub(byte_offset);
            let first_end = first.end_byte().saturating_sub(byte_offset);
            let last_start = last.start_byte().saturating_sub(byte_offset);
            let last_end = last.end_byte().saturating_sub(byte_offset);
            let first_text = self.source.get(first_start..first_end).unwrap_or("");
            let last_text = self.source.get(last_start..last_end).unwrap_or("");
            if is_delimiter_pair(first_text, last_text)
                && let (Some(open_span), Some(close_span)) = (
                    make_byte_span(first_start, first_end),
                    make_byte_span(last_start, last_end),
                )
            {
                let inner_end = raw_children.len().saturating_sub(1);
                let inner_slice = raw_children.get(1..inner_end).unwrap_or(&[]);
                let mut lowered_children: Vec<NodeId> = Vec::with_capacity(inner_slice.len());
                for &child in inner_slice {
                    self.lower_into(child, byte_offset, &mut lowered_children);
                }
                self.link_siblings(&lowered_children);

                let mut hasher = FnvHasher::new();
                TAG_LIST.hash(&mut hasher);
                first_text.hash(&mut hasher);
                last_text.hash(&mut hasher);
                lowered_children.len().hash(&mut hasher);

                let mut total_size: u32 = 2;
                for &child_id in &lowered_children {
                    if let Some(child_node) = self.node(child_id) {
                        child_node.hash.hash(&mut hasher);
                        total_size = total_size.saturating_add(child_node.subtree_size);
                    }
                }

                let first_child = lowered_children.first().copied();
                if let Some(list_id) = self.push_node(SyntaxNode {
                    next_sibling: None,
                    hash: hasher.finish(),
                    subtree_size: total_size,
                    kind: NodeKind::List {
                        open_span,
                        close_span,
                        first_child,
                    },
                }) {
                    out.push(list_id);
                }
                return;
            }
        }

        // Non-delimited CST node: inline lowered children directly into `out`.
        let before_len = out.len();
        for &child in &raw_children {
            self.lower_into(child, byte_offset, out);
        }
        if out.len() == before_len {
            // Compound leaf-like node whose children were all empty/whitespace.
            if let Some(atom_id) = self.lower_atom(start_byte, end_byte) {
                out.push(atom_id);
            }
        }
    }

    /// Lowers a single leaf token into an [`NodeKind::Atom`], skipping pure whitespace tokens.
    fn lower_atom(&mut self, start_byte: usize, end_byte: usize) -> Option<NodeId> {
        let text = self.source.get(start_byte..end_byte)?;
        if text.trim().is_empty() {
            return None;
        }
        let span = make_byte_span(start_byte, end_byte)?;
        let mut hasher = FnvHasher::new();
        TAG_ATOM.hash(&mut hasher);
        text.hash(&mut hasher);
        self.push_node(SyntaxNode {
            next_sibling: None,
            hash: hasher.finish(),
            subtree_size: 1,
            kind: NodeKind::Atom { span },
        })
    }
}

/// Constructs a [`ByteSpan`] if both offsets fit in `u32`.
fn make_byte_span(start: usize, end: usize) -> Option<ByteSpan> {
    Some(ByteSpan {
        start: u32::try_from(start).ok()?,
        end: u32::try_from(end).ok()?,
    })
}

/// Checks deep structural equality between two nodes in potentially different arenas.
///
/// Called only after `left.hash == right.hash && left.subtree_size == right.subtree_size`
/// to guard against 64-bit hash collisions.
pub(crate) fn nodes_structurally_equal(
    left_arena: &SyntaxArena<'_>,
    left_id: NodeId,
    right_arena: &SyntaxArena<'_>,
    right_id: NodeId,
) -> bool {
    let (Some(left_node), Some(right_node)) =
        (left_arena.node(left_id), right_arena.node(right_id))
    else {
        return false;
    };
    if left_node.hash != right_node.hash || left_node.subtree_size != right_node.subtree_size {
        return false;
    }
    match (&left_node.kind, &right_node.kind) {
        (NodeKind::Atom { span: lspan }, NodeKind::Atom { span: rspan }) => {
            left_arena.span_text(*lspan) == right_arena.span_text(*rspan)
        }
        (
            NodeKind::List {
                open_span: lopen,
                close_span: lclose,
                first_child: lfirst,
            },
            NodeKind::List {
                open_span: ropen,
                close_span: rclose,
                first_child: rfirst,
            },
        ) => {
            let lopen_txt = left_arena.span_text(*lopen);
            let ropen_txt = right_arena.span_text(*ropen);
            let lclose_txt = left_arena.span_text(*lclose);
            let rclose_txt = right_arena.span_text(*rclose);
            if lopen_txt != ropen_txt || lclose_txt != rclose_txt {
                return false;
            }
            let mut lcur = *lfirst;
            let mut rcur = *rfirst;
            while let (Some(lid), Some(rid)) = (lcur, rcur) {
                if !nodes_structurally_equal(left_arena, lid, right_arena, rid) {
                    return false;
                }
                lcur = left_arena.node(lid).and_then(|node| node.next_sibling);
                rcur = right_arena.node(rid).and_then(|node| node.next_sibling);
            }
            lcur.is_none() && rcur.is_none()
        }
        (
            NodeKind::Atom { span: _ },
            NodeKind::List {
                open_span: _,
                close_span: _,
                first_child: _,
            },
        )
        | (
            NodeKind::List {
                open_span: _,
                close_span: _,
                first_child: _,
            },
            NodeKind::Atom { span: _ },
        ) => false,
    }
}
