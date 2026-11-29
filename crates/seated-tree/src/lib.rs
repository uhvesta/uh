//! Non-incremental flat-arena Tree-sitter runtime with SIMD line indexing and transparent
//! fallback to `tree_sitter::Parser` on syntax-error files.
//!
//! All `unsafe` code (C FFI into compiled `TSLanguage` tables / external scanners and platform
//! SIMD intrinsics) is encapsulated inside this crate behind a 100% safe public API.

#[cfg(all(feature = "tree-sitter-only", feature = "runtime-switch"))]
compile_error!("features `tree-sitter-only` and `runtime-switch` are mutually exclusive");

#[cfg(not(any(feature = "seated", feature = "tree-sitter-only")))]
compile_error!("enable either `seated` (default) or `tree-sitter-only`");

mod arena;
#[cfg(feature = "seated")]
mod ffi;
#[cfg(feature = "seated")]
mod lexer;
#[cfg(feature = "seated")]
mod parser;
mod simd;

use core::cell::{Cell, RefCell};
use core::fmt;
use core::num::NonZeroU16;
#[cfg(feature = "runtime-switch")]
use core::sync::atomic::{AtomicU8, Ordering};

#[cfg(feature = "seated")]
use crate::arena::FlatArena;
use crate::arena::{Materializer, NODE_NONE, SeatedNodeData};
#[cfg(feature = "seated")]
use crate::ffi::LangRef;
#[cfg(feature = "seated")]
use crate::parser::FastParser;

pub use crate::simd::LineIndex;

/// Parser backend selected at runtime when compiled with the `runtime-switch` feature.
#[cfg(feature = "runtime-switch")]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ParserBackend {
    /// Use the fast flat-arena runtime with transparent fallback on syntax errors.
    Seated,
    /// Route all parses through `tree_sitter::Parser`.
    TreeSitter,
}

#[cfg(feature = "runtime-switch")]
static RUNTIME_BACKEND: AtomicU8 = AtomicU8::new(0);

/// Selects the active [`ParserBackend`] for subsequent parses in this process.
#[cfg(feature = "runtime-switch")]
pub fn set_runtime_backend(backend: ParserBackend) {
    let code = match backend {
        ParserBackend::Seated => 1,
        ParserBackend::TreeSitter => 2,
    };
    RUNTIME_BACKEND.store(code, Ordering::Relaxed);
}

/// Returns the active [`ParserBackend`], initializing once from `UHDIFF_PARSER` if unset.
///
/// Accepts `UHDIFF_PARSER=tree-sitter` (or `ts`) to force the upstream `tree-sitter` runtime;
/// any other value defaults to [`ParserBackend::Seated`].
#[cfg(feature = "runtime-switch")]
#[must_use]
pub fn runtime_backend() -> ParserBackend {
    match RUNTIME_BACKEND.load(Ordering::Relaxed) {
        1 => ParserBackend::Seated,
        2 => ParserBackend::TreeSitter,
        _ => {
            let backend = match std::env::var("UHDIFF_PARSER") {
                Ok(val)
                    if val.eq_ignore_ascii_case("tree-sitter")
                        || val.eq_ignore_ascii_case("ts") =>
                {
                    ParserBackend::TreeSitter
                }
                _ => ParserBackend::Seated,
            };
            set_runtime_backend(backend);
            backend
        }
    }
}

/// Errors returned when initializing or running a [`SeatedParser`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ParseError {
    /// The grammar ABI version is incompatible with the linked `tree-sitter` runtime.
    LanguageVersionMismatch,
    /// Both the fast parser and the fallback `tree-sitter` parser failed to produce a tree.
    ParseFailed,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::LanguageVersionMismatch => {
                f.write_str("tree-sitter grammar ABI version mismatch")
            }
            Self::ParseFailed => f.write_str("failed to parse source file"),
        }
    }
}

impl std::error::Error for ParseError {}

/// Reusable per-thread non-incremental Tree-sitter parser with arena reuse and transparent
/// syntax-error fallback.
///
/// Keeping one [`SeatedParser`] per thread (e.g. in a `thread_local!`) reuses its internal node
/// arenas, GLR stack buffers, and SIMD [`LineIndex`] across files with zero per-file heap
/// allocations on the fast path.
pub struct SeatedParser {
    #[cfg(feature = "seated")]
    fast: FastParser,
    #[cfg(feature = "seated")]
    raw_arena: FlatArena,
    materializer: Materializer,
    visible_nodes: Vec<SeatedNodeData>,
    extra_fields: Vec<(u32, u16)>,
    line_index: RefCell<LineIndex>,
    fallback_parser: tree_sitter::Parser,
}

impl fmt::Debug for SeatedParser {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SeatedParser")
            .field("visible_nodes_capacity", &self.visible_nodes.capacity())
            .finish_non_exhaustive()
    }
}

impl SeatedParser {
    /// Creates a new [`SeatedParser`] configured for `language`.
    ///
    /// # Errors
    ///
    /// Returns [`ParseError::LanguageVersionMismatch`] if `language` is incompatible with the
    /// linked `tree-sitter` runtime.
    pub fn new(language: &tree_sitter::Language) -> Result<Self, ParseError> {
        let mut fallback_parser = tree_sitter::Parser::new();
        fallback_parser
            .set_language(language)
            .map_err(|_err| ParseError::LanguageVersionMismatch)?;
        #[cfg(feature = "seated")]
        let lang_ref = LangRef::from_ts_language(language);
        Ok(Self {
            #[cfg(feature = "seated")]
            fast: FastParser::new(lang_ref),
            #[cfg(feature = "seated")]
            raw_arena: FlatArena::new(),
            materializer: Materializer::new(),
            visible_nodes: Vec::with_capacity(4096),
            extra_fields: Vec::with_capacity(64),
            line_index: RefCell::new(LineIndex::new()),
            fallback_parser,
        })
    }

    /// Parses `source` into a [`SeatedTree`] borrowing this parser's reusable buffers.
    ///
    /// On clean files (no syntax errors), parsing runs on the flat-arena runtime without C tree
    /// allocation. On syntax-error files (or when `tree-sitter-only` / runtime `TreeSitter` mode
    /// is active), parsing routes through `tree_sitter::Parser` and materializes the resulting
    /// tree into the same flat node layout.
    ///
    /// # Errors
    ///
    /// Returns [`ParseError::ParseFailed`] if parsing fails even on the fallback parser.
    pub fn parse<'a>(&'a mut self, source: &'a str) -> Result<SeatedTree<'a>, ParseError> {
        let src_bytes = source.as_bytes();
        #[cfg(feature = "seated")]
        let force_ts = {
            #[cfg(feature = "runtime-switch")]
            {
                runtime_backend() == ParserBackend::TreeSitter
            }
            #[cfg(not(feature = "runtime-switch"))]
            {
                false
            }
        };

        #[cfg(feature = "seated")]
        let used_fallback = if !force_ts && self.fast.parse(src_bytes, &mut self.raw_arena).is_ok()
        {
            self.materializer.materialize_flat(
                &self.raw_arena,
                self.fast.language(),
                &mut self.visible_nodes,
                &mut self.extra_fields,
            );
            false
        } else {
            let ts_tree = self
                .fallback_parser
                .parse(source, None)
                .ok_or(ParseError::ParseFailed)?;
            self.materializer.materialize_ts_tree(
                &ts_tree,
                &mut self.visible_nodes,
                &mut self.extra_fields,
            );
            true
        };

        #[cfg(not(feature = "seated"))]
        let used_fallback = {
            let ts_tree = self
                .fallback_parser
                .parse(source, None)
                .ok_or(ParseError::ParseFailed)?;
            self.materializer.materialize_ts_tree(
                &ts_tree,
                &mut self.visible_nodes,
                &mut self.extra_fields,
            );
            true
        };

        if self.visible_nodes.is_empty() {
            return Err(ParseError::ParseFailed);
        }

        Ok(SeatedTree {
            nodes: &self.visible_nodes,
            extra_fields: &self.extra_fields,
            source: src_bytes,
            line_index: &self.line_index,
            line_index_ready: Cell::new(false),
            used_fallback,
        })
    }

    /// Parses `source` and invokes `visit` with the resulting [`SeatedTree`], reusing all arena
    /// buffers across calls.
    ///
    /// # Errors
    ///
    /// Returns [`ParseError::ParseFailed`] if parsing fails.
    pub fn parse_with<R>(
        &mut self,
        source: &str,
        visit: impl FnOnce(&SeatedTree<'_>) -> R,
    ) -> Result<R, ParseError> {
        let tree = self.parse(source)?;
        Ok(visit(&tree))
    }
}

/// A parsed syntax tree backed by a flat contiguous node array and a lazy SIMD [`LineIndex`].
pub struct SeatedTree<'a> {
    nodes: &'a [SeatedNodeData],
    extra_fields: &'a [(u32, u16)],
    source: &'a [u8],
    line_index: &'a RefCell<LineIndex>,
    line_index_ready: Cell<bool>,
    used_fallback: bool,
}

impl fmt::Debug for SeatedTree<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SeatedTree")
            .field("node_count", &self.nodes.len())
            .field("used_fallback", &self.used_fallback)
            .finish_non_exhaustive()
    }
}

impl SeatedTree<'_> {
    /// Returns the root [`SeatedNode`] of the syntax tree.
    #[inline]
    #[must_use]
    pub fn root_node(&self) -> SeatedNode<'_> {
        SeatedNode { tree: self, id: 0 }
    }

    /// Returns `true` if this tree was produced via the `tree_sitter::Parser` fallback path
    /// (typically because the source contained syntax errors).
    #[inline]
    #[must_use]
    pub fn used_fallback(&self) -> bool {
        self.used_fallback
    }

    /// Returns the total number of visible nodes in this tree.
    #[inline]
    #[must_use]
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    /// Returns the 1-based line number for `byte_offset`, lazily building the SIMD [`LineIndex`]
    /// on first use.
    #[inline]
    #[must_use]
    pub fn line_at_byte(&self, byte_offset: u32) -> u32 {
        self.ensure_line_index();
        self.line_index.borrow().byte_to_line(byte_offset)
    }

    /// Returns the 0-based `(row, byte_col)` position for `byte_offset`, lazily building the SIMD
    /// [`LineIndex`] on first use.
    #[inline]
    #[must_use]
    pub fn point_at_byte(&self, byte_offset: u32) -> (u32, u32) {
        self.ensure_line_index();
        self.line_index.borrow().byte_to_point(byte_offset)
    }

    #[inline]
    fn ensure_line_index(&self) {
        if !self.line_index_ready.get() {
            self.line_index.borrow_mut().build(self.source);
            self.line_index_ready.set(true);
        }
    }

    #[inline(always)]
    fn node_data(&self, id: u32) -> SeatedNodeData {
        self.nodes[id as usize]
    }

    #[inline]
    fn has_extra_field(&self, id: u32, field_id: u16) -> bool {
        self.extra_fields
            .iter()
            .any(|&(nid, fid)| nid == id && fid == field_id)
    }
}

/// A lightweight `Copy` handle to a visible node in a [`SeatedTree`].
#[derive(Clone, Copy)]
pub struct SeatedNode<'tree> {
    tree: &'tree SeatedTree<'tree>,
    id: u32,
}

impl fmt::Debug for SeatedNode<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let d = self.data();
        f.debug_struct("SeatedNode")
            .field("id", &self.id)
            .field("kind_id", &d.kind_id)
            .field("field_id", &d.field_id)
            .field("start_byte", &d.start_byte)
            .field("end_byte", &d.end_byte)
            .field("is_named", &d.is_named())
            .finish()
    }
}

impl PartialEq for SeatedNode<'_> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id && core::ptr::eq(self.tree, other.tree)
    }
}

impl Eq for SeatedNode<'_> {}

impl<'tree> SeatedNode<'tree> {
    #[inline(always)]
    fn data(self) -> SeatedNodeData {
        self.tree.node_data(self.id)
    }

    /// Returns the grammar's numeric public symbol ID for this node.
    #[inline(always)]
    #[must_use]
    pub fn kind_id(self) -> u16 {
        self.data().kind_id
    }

    /// Returns `true` if this is a named grammar node.
    #[inline(always)]
    #[must_use]
    pub fn is_named(self) -> bool {
        self.data().is_named()
    }

    /// Returns `true` if this node is a Tree-sitter `ERROR` node.
    #[inline(always)]
    #[must_use]
    pub fn is_error(self) -> bool {
        self.data().is_error()
    }

    /// Returns `true` if this node or any of its descendants contains a syntax error.
    #[inline(always)]
    #[must_use]
    pub fn has_error(self) -> bool {
        self.data().has_error()
    }

    /// Returns the 0-based start byte offset of this node.
    #[inline(always)]
    #[must_use]
    pub fn start_byte(self) -> usize {
        self.data().start_byte as usize
    }

    /// Returns the 0-based end byte offset of this node.
    #[inline(always)]
    #[must_use]
    pub fn end_byte(self) -> usize {
        self.data().end_byte as usize
    }

    /// Returns the 1-based start line number of this node (via the lazy SIMD [`LineIndex`]).
    #[inline]
    #[must_use]
    pub fn start_line(self) -> u32 {
        self.tree.line_at_byte(self.data().start_byte)
    }

    /// Returns the 1-based end line number of this node (via the lazy SIMD [`LineIndex`]).
    #[inline]
    #[must_use]
    pub fn end_line(self) -> u32 {
        self.tree.line_at_byte(self.data().end_byte)
    }

    /// Returns the 0-based `(row, byte_col)` start position of this node.
    #[inline]
    #[must_use]
    pub fn start_point(self) -> (u32, u32) {
        self.tree.point_at_byte(self.data().start_byte)
    }

    /// Returns the 0-based `(row, byte_col)` end position of this node.
    #[inline]
    #[must_use]
    pub fn end_point(self) -> (u32, u32) {
        self.tree.point_at_byte(self.data().end_byte)
    }

    /// Returns the numeric grammar field ID of this node relative to its parent (`0` if none).
    #[inline(always)]
    #[must_use]
    pub fn field_id(self) -> u16 {
        self.data().field_id
    }

    /// Returns the first direct child associated with `field_id`, if any.
    #[inline]
    #[must_use]
    pub fn child_by_field_id(self, field_id: u16) -> Option<Self> {
        if field_id == 0 {
            return None;
        }
        let mut cur = self.data().first_child;
        while cur != NODE_NONE {
            let child = self.tree.node_data(cur);
            if child.field_id == field_id
                || (child.has_extra_field() && self.tree.has_extra_field(cur, field_id))
            {
                return Some(Self {
                    tree: self.tree,
                    id: cur,
                });
            }
            cur = child.next_sibling;
        }
        None
    }

    /// Returns the `index`-th named child of this node, if it exists.
    #[inline]
    #[must_use]
    pub fn named_child(self, index: usize) -> Option<Self> {
        let mut cur = self.data().first_child;
        let mut seen = 0usize;
        while cur != NODE_NONE {
            let child = self.tree.node_data(cur);
            if child.is_named() {
                if seen == index {
                    return Some(Self {
                        tree: self.tree,
                        id: cur,
                    });
                }
                seen += 1;
            }
            cur = child.next_sibling;
        }
        None
    }

    /// Returns the number of named children of this node.
    #[inline]
    #[must_use]
    pub fn named_child_count(self) -> usize {
        let stored = self.data().named_count;
        if stored < u16::MAX {
            return usize::from(stored);
        }
        let mut cur = self.data().first_child;
        let mut count = 0usize;
        while cur != NODE_NONE {
            let child = self.tree.node_data(cur);
            if child.is_named() {
                count += 1;
            }
            cur = child.next_sibling;
        }
        count
    }

    /// Returns an iterator over all direct visible children of this node.
    #[inline]
    #[must_use]
    pub fn children(self) -> SeatedChildren<'tree> {
        SeatedChildren {
            tree: self.tree,
            next_id: self.data().first_child,
        }
    }

    /// Returns an iterator over all direct named children of this node.
    #[inline]
    #[must_use]
    pub fn named_children(self) -> SeatedNamedChildren<'tree> {
        SeatedNamedChildren {
            tree: self.tree,
            next_id: self.data().first_child,
        }
    }

    /// Returns the parent of this node, or `None` if this is the root node.
    #[inline(always)]
    #[must_use]
    pub fn parent(self) -> Option<Self> {
        let parent = self.data().parent;
        (parent != NODE_NONE).then_some(Self {
            tree: self.tree,
            id: parent,
        })
    }

    /// Returns the next sibling of this node (named or anonymous), if any.
    #[inline(always)]
    #[must_use]
    pub fn next_sibling(self) -> Option<Self> {
        let next = self.data().next_sibling;
        (next != NODE_NONE).then_some(Self {
            tree: self.tree,
            id: next,
        })
    }

    /// Returns the next named sibling of this node, if any.
    #[inline]
    #[must_use]
    pub fn next_named_sibling(self) -> Option<Self> {
        let mut cur = self.data().next_sibling;
        while cur != NODE_NONE {
            let sib = self.tree.node_data(cur);
            if sib.is_named() {
                return Some(Self {
                    tree: self.tree,
                    id: cur,
                });
            }
            cur = sib.next_sibling;
        }
        None
    }

    /// Creates a pure-Rust [`SeatedCursor`] rooted at this node (zero allocations, zero C FFI).
    #[inline(always)]
    #[must_use]
    pub fn walk(self) -> SeatedCursor<'tree> {
        SeatedCursor {
            tree: self.tree,
            root_id: self.id,
            node_id: self.id,
        }
    }
}

/// Iterator over all direct visible children of a [`SeatedNode`].
#[derive(Clone, Debug)]
pub struct SeatedChildren<'tree> {
    tree: &'tree SeatedTree<'tree>,
    next_id: u32,
}

impl<'tree> Iterator for SeatedChildren<'tree> {
    type Item = SeatedNode<'tree>;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        if self.next_id == NODE_NONE {
            return None;
        }
        let id = self.next_id;
        self.next_id = self.tree.node_data(id).next_sibling;
        Some(SeatedNode {
            tree: self.tree,
            id,
        })
    }
}

/// Iterator over all direct named children of a [`SeatedNode`].
#[derive(Clone, Debug)]
pub struct SeatedNamedChildren<'tree> {
    tree: &'tree SeatedTree<'tree>,
    next_id: u32,
}

impl<'tree> Iterator for SeatedNamedChildren<'tree> {
    type Item = SeatedNode<'tree>;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        while self.next_id != NODE_NONE {
            let id = self.next_id;
            let data = self.tree.node_data(id);
            self.next_id = data.next_sibling;
            if data.is_named() {
                return Some(SeatedNode {
                    tree: self.tree,
                    id,
                });
            }
        }
        None
    }
}

/// Pure-Rust zero-allocation cursor for traversing a [`SeatedTree`] subtree.
///
/// Mirrors `tree_sitter::TreeCursor` scoping semantics: navigation never escapes above or beside
/// the root node passed to [`SeatedNode::walk`] or [`SeatedCursor::reset`].
#[derive(Clone)]
pub struct SeatedCursor<'tree> {
    tree: &'tree SeatedTree<'tree>,
    root_id: u32,
    node_id: u32,
}

impl fmt::Debug for SeatedCursor<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SeatedCursor")
            .field("node", &self.node())
            .finish()
    }
}

impl<'tree> SeatedCursor<'tree> {
    /// Returns the [`SeatedNode`] currently focused by this cursor.
    #[inline(always)]
    #[must_use]
    pub fn node(&self) -> SeatedNode<'tree> {
        SeatedNode {
            tree: self.tree,
            id: self.node_id,
        }
    }

    /// Returns the non-zero grammar field ID of the current node, or `None` if it has no field.
    #[inline(always)]
    #[must_use]
    pub fn field_id(&self) -> Option<NonZeroU16> {
        NonZeroU16::new(self.tree.node_data(self.node_id).field_id)
    }

    /// Moves the cursor to the first child of the current node, returning `true` if one exists.
    #[inline(always)]
    pub fn goto_first_child(&mut self) -> bool {
        let first = self.tree.node_data(self.node_id).first_child;
        if first == NODE_NONE {
            false
        } else {
            self.node_id = first;
            true
        }
    }

    /// Moves the cursor to the next sibling of the current node, returning `true` if one exists.
    ///
    /// Returns `false` when positioned at the cursor's root node, matching `tree_sitter::TreeCursor`.
    #[inline(always)]
    pub fn goto_next_sibling(&mut self) -> bool {
        if self.node_id == self.root_id {
            return false;
        }
        let next = self.tree.node_data(self.node_id).next_sibling;
        if next == NODE_NONE {
            false
        } else {
            self.node_id = next;
            true
        }
    }

    /// Moves the cursor to the parent of the current node, returning `true` if one exists.
    ///
    /// Returns `false` when positioned at the cursor's root node, matching `tree_sitter::TreeCursor`.
    #[inline(always)]
    pub fn goto_parent(&mut self) -> bool {
        if self.node_id == self.root_id {
            return false;
        }
        let parent = self.tree.node_data(self.node_id).parent;
        if parent == NODE_NONE {
            false
        } else {
            self.node_id = parent;
            true
        }
    }

    /// Resets the cursor to be rooted at and focus `node`.
    #[inline(always)]
    pub fn reset(&mut self, node: SeatedNode<'tree>) {
        self.tree = node.tree;
        self.root_id = node.id;
        self.node_id = node.id;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arena::VIS_NAMED;

    #[test]
    fn line_index_matches_scalar_across_lengths() {
        let mut src = String::new();
        for i in 0..300 {
            src.push_str("line ");
            src.push_str(&i.to_string());
            src.push('\n');
        }
        src.push_str("trailing without newline");

        let bytes = src.as_bytes();
        let mut idx = LineIndex::new();
        idx.build(bytes);

        let expected: Vec<u32> = bytes
            .iter()
            .enumerate()
            .filter_map(|(i, &b)| (b == b'\n').then_some(i as u32))
            .collect();
        assert_eq!(idx.newline_offsets(), expected.as_slice());

        assert_eq!(idx.byte_to_point(0), (0, 0));
        assert_eq!(idx.byte_to_line(0), 1);
        let first_nl = expected[0];
        assert_eq!(idx.byte_to_point(first_nl), (0, first_nl));
        assert_eq!(idx.byte_to_line(first_nl), 1);
        assert_eq!(idx.byte_to_point(first_nl + 1), (1, 0));
        assert_eq!(idx.byte_to_line(first_nl + 1), 2);
    }

    #[cfg(feature = "seated")]
    #[test]
    fn simd_contains_u16_matches_slice_contains() {
        for len in 0..35 {
            let data: Vec<u16> = (0..len).map(|i| (i as u16) * 3 + 1).collect();
            for probe in 0..110u16 {
                assert_eq!(
                    simd::simd_contains_u16(&data, probe),
                    data.contains(&probe),
                    "mismatch for len={len}, probe={probe}"
                );
            }
        }
    }

    #[cfg(feature = "seated")]
    #[test]
    fn find_line_start_handles_short_and_long_buffers() {
        let text = b"first line\nsecond line with more than sixteen bytes here\nthird";
        assert_eq!(simd::find_line_start(text, 0), 0);
        assert_eq!(simd::find_line_start(text, 5), 0);
        assert_eq!(simd::find_line_start(text, 11), 11);
        assert_eq!(simd::find_line_start(text, 56), 11);
        assert_eq!(simd::find_line_start(text, 57), 57);
        assert_eq!(simd::find_line_start(text, text.len()), 57);
    }

    #[test]
    fn seated_tree_cursor_and_field_navigation() {
        let nodes = vec![
            SeatedNodeData {
                kind_id: 10,
                field_id: 0,
                flags: VIS_NAMED,
                named_count: 2,
                start_byte: 0,
                end_byte: 15,
                parent: NODE_NONE,
                first_child: 1,
                next_sibling: NODE_NONE,
            },
            SeatedNodeData {
                kind_id: 20,
                field_id: 3,
                flags: VIS_NAMED,
                named_count: 0,
                start_byte: 0,
                end_byte: 5,
                parent: 0,
                first_child: NODE_NONE,
                next_sibling: 2,
            },
            SeatedNodeData {
                kind_id: 21,
                field_id: 0,
                flags: 0,
                named_count: 0,
                start_byte: 6,
                end_byte: 7,
                parent: 0,
                first_child: NODE_NONE,
                next_sibling: 3,
            },
            SeatedNodeData {
                kind_id: 22,
                field_id: 5,
                flags: VIS_NAMED,
                named_count: 0,
                start_byte: 8,
                end_byte: 15,
                parent: 0,
                first_child: NODE_NONE,
                next_sibling: NODE_NONE,
            },
        ];
        let line_index = RefCell::new(LineIndex::new());
        let tree = SeatedTree {
            nodes: &nodes,
            extra_fields: &[],
            source: b"alpha\n=\nbeta123",
            line_index: &line_index,
            line_index_ready: Cell::new(false),
            used_fallback: false,
        };

        let root = tree.root_node();
        assert_eq!(root.kind_id(), 10);
        assert_eq!(root.named_child_count(), 2);
        assert_eq!(root.named_child(0).map(SeatedNode::kind_id), Some(20));
        assert_eq!(root.named_child(1).map(SeatedNode::kind_id), Some(22));
        assert_eq!(root.named_child(2), None);
        assert_eq!(root.child_by_field_id(5).map(SeatedNode::kind_id), Some(22));
        assert_eq!(root.child_by_field_id(0), None);
        assert_eq!(root.start_line(), 1);
        assert_eq!(root.end_line(), 3);

        let mut cursor = root.walk();
        assert!(cursor.goto_first_child());
        assert_eq!(cursor.node().kind_id(), 20);
        assert_eq!(cursor.field_id(), NonZeroU16::new(3));
        assert!(cursor.goto_next_sibling());
        assert!(!cursor.node().is_named());
        assert_eq!(cursor.field_id(), None);
        assert!(cursor.goto_next_sibling());
        assert_eq!(cursor.node().kind_id(), 22);
        assert!(!cursor.goto_next_sibling());
        assert!(cursor.goto_parent());
        assert_eq!(cursor.node(), root);
        assert!(!cursor.goto_parent());

        // Subtree cursor must never escape to siblings or parent of its root node.
        let first_child = root.named_child(0).expect("first child");
        let second_child = root.named_child(1).expect("second child");
        assert_eq!(root.parent(), None);
        assert_eq!(root.next_sibling(), None);
        assert_eq!(root.next_named_sibling(), None);
        assert_eq!(first_child.parent(), Some(root));
        assert_eq!(
            first_child.next_sibling().map(SeatedNode::kind_id),
            Some(21)
        );
        assert_eq!(first_child.next_named_sibling(), Some(second_child));
        assert_eq!(second_child.next_sibling(), None);
        assert_eq!(second_child.next_named_sibling(), None);

        let mut sub = first_child.walk();
        assert!(!sub.goto_next_sibling());
        assert!(!sub.goto_parent());
        assert_eq!(sub.node(), first_child);
        sub.reset(second_child);
        assert!(!sub.goto_next_sibling());
        assert!(!sub.goto_parent());
    }

    #[cfg(feature = "seated")]
    fn dump_seated_node(node: SeatedNode<'_>, lang: &tree_sitter::Language, out: &mut String) {
        use core::fmt::Write as _;
        let kind = lang.node_kind_for_id(node.kind_id()).unwrap_or("?");
        let _ = write!(
            out,
            "({kind}[{}..{}]{}{}",
            node.start_byte(),
            node.end_byte(),
            if node.is_named() { "N" } else { "A" },
            if node.is_error() { "E" } else { "" },
        );
        let mut cursor = node.walk();
        if cursor.goto_first_child() {
            loop {
                out.push(' ');
                if let Some(fid) = cursor.field_id()
                    && let Some(fname) = lang.field_name_for_id(fid.get())
                {
                    let _ = write!(out, "{fname}:");
                }
                dump_seated_node(cursor.node(), lang, out);
                if !cursor.goto_next_sibling() {
                    break;
                }
            }
        }
        out.push(')');
    }

    #[cfg(feature = "seated")]
    fn assert_parity_with(parser: &mut SeatedParser, lang: &tree_sitter::Language, src: &str) {
        let seated_dump = {
            let tree = parser.parse(src).expect("seated parse");
            let mut s = String::new();
            dump_seated_node(tree.root_node(), lang, &mut s);
            s
        };
        let mut ts_parser = tree_sitter::Parser::new();
        ts_parser.set_language(lang).expect("set lang");
        let ts_tree = ts_parser.parse(src, None).expect("ts parse");
        let mut mat = Materializer::new();
        let mut nodes = Vec::new();
        let mut extra_fields = Vec::new();
        mat.materialize_ts_tree(&ts_tree, &mut nodes, &mut extra_fields);
        let line_index = RefCell::new(LineIndex::new());
        let ts_seated = SeatedTree {
            nodes: &nodes,
            extra_fields: &extra_fields,
            source: src.as_bytes(),
            line_index: &line_index,
            line_index_ready: Cell::new(false),
            used_fallback: true,
        };
        let mut ts_dump = String::new();
        dump_seated_node(ts_seated.root_node(), lang, &mut ts_dump);
        assert_eq!(seated_dump, ts_dump, "parity mismatch for:\n{src}");
    }

    #[cfg(feature = "seated")]
    fn assert_parity(lang: &tree_sitter::Language, src: &str) {
        let mut parser = SeatedParser::new(lang).expect("init parser");
        assert_parity_with(&mut parser, lang, src);
    }

    #[cfg(feature = "seated")]
    #[test]
    fn glr_pop_order_and_fifo_links_parity() {
        let lang: tree_sitter::Language = tree_sitter_python::LANGUAGE.into();
        for src in [
            "def f():\n    return [*a.x]\n",
            "def f():\n    return [*a.x()]\n",
            "def f():\n    return [*a.x, *b.y]\n",
            "def f():\n    return [*a.x, *b.y()]\n",
            "def f():\n    return g(x, *b.y())\n",
        ] {
            assert_parity(&lang, src);
        }
    }

    #[cfg(feature = "seated")]
    #[test]
    fn external_scanner_reset_between_sequential_parses() {
        let lang: tree_sitter::Language = tree_sitter_python::LANGUAGE.into();
        let mut parser = SeatedParser::new(&lang).expect("init parser");
        // Parse an unterminated interpolated string that leaves scanner state dirty.
        let _ = parser.parse("x = f\"unterminated {a + ");
        // Subsequent clean parse on the same parser must match a fresh upstream parse.
        let clean = "def alpha():\n    x = 1\n    return x\n\ndef beta():\n    return alpha()\n";
        assert_parity_with(&mut parser, &lang, clean);
    }

    #[cfg(feature = "seated")]
    #[test]
    fn error_recovery_cost_and_summary_bfs_parity() {
        let py_lang: tree_sitter::Language = tree_sitter_python::LANGUAGE.into();
        assert_parity(&py_lang, "def foo(a, **kwargs={'b': 1, 'c': 2}): ...\n");
        assert_parity(
            &py_lang,
            "def r[*Ts = (yield 1)](): ...\ndef s[**Ts = (yield 1)](): ...\n",
        );

        let rs_lang: tree_sitter::Language = tree_sitter_rust::LANGUAGE.into();
        let rs_src = concat!(
            "fn before() -> i32 { 1 }\n",
            "pub macro sample($x:expr $(, $k:ident : $v:expr)*) {\n",
            "    { let _y = helper!($x $(, $k: $v)*)?; }\n",
            "}\n",
            "pub fn after(v: i32) -> i32 { v + 1 }\n",
        );
        assert_parity(&rs_lang, rs_src);
    }
}
