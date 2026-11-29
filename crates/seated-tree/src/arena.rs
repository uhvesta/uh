//! Flat bump arenas for raw CST construction and materialized visible trees.

use core::num::NonZeroU16;

#[cfg(feature = "seated")]
use crate::ffi::{LangRef, TS_BUILTIN_SYM_ERROR, TSFieldId, TSSymbol};

#[cfg(not(feature = "seated"))]
type TSFieldId = u16;

pub(crate) const NODE_NONE: u32 = u32::MAX;

#[cfg(feature = "seated")]
pub(crate) const FLAG_VISIBLE: u16 = 1 << 0;
#[cfg(feature = "seated")]
pub(crate) const FLAG_NAMED: u16 = 1 << 1;
#[cfg(feature = "seated")]
pub(crate) const FLAG_EXTRA: u16 = 1 << 2;
#[cfg(feature = "seated")]
pub(crate) const FLAG_IS_KEYWORD: u16 = 1 << 3;
#[cfg(feature = "seated")]
pub(crate) const FLAG_HAS_EXTERNAL: u16 = 1 << 4;
#[cfg(feature = "seated")]
pub(crate) const FLAG_MISSING: u16 = 1 << 5;
#[cfg(feature = "seated")]
pub(crate) const FLAG_HAS_ERROR: u16 = 1 << 6;
#[cfg(feature = "seated")]
pub(crate) const FLAG_EXT_STATE_CHANGED: u16 = 1 << 7;

pub(crate) const VIS_NAMED: u16 = 1 << 0;
pub(crate) const VIS_ERROR: u16 = 1 << 1;
pub(crate) const VIS_HAS_ERROR: u16 = 1 << 2;
pub(crate) const VIS_HAS_EXTRA_FIELD: u16 = 1 << 3;

/// Compact 32-byte raw CST node stored in a flat contiguous `Vec<FlatNode>` bump arena.
#[cfg(feature = "seated")]
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(crate) struct FlatNode {
    /// Raw grammar symbol (internal `TSSymbol` before alias/`public_symbol_map`).
    pub(crate) raw_symbol: TSSymbol,
    /// Production ID (used to resolve `alias_sequences` and `field_map_slices`).
    pub(crate) production_id: u16,
    /// Bitflags: visible, named, extra, keyword, external, missing, `has_error`, `ext_state_changed`.
    pub(crate) flags: u16,
    /// Number of direct children in `arena.children[children_start..children_start+child_count]`.
    pub(crate) child_count: u16,
    /// Start byte offset (excluding leading whitespace padding).
    pub(crate) start_byte: u32,
    /// End byte offset.
    pub(crate) end_byte: u32,
    /// Index into `FlatArena::children` (`0` for leaf nodes).
    pub(crate) children_start: u32,
    /// Accumulated dynamic precedence for GLR disambiguation.
    pub(crate) dynamic_precedence: i32,
    /// Accumulated error cost for Tree-sitter minimum-cost error recovery (`0` on clean subtrees).
    pub(crate) error_cost: u32,
    /// Number of visible descendants (used for `node_count_since_error` during error recovery).
    pub(crate) visible_descendant_count: u32,
}

#[cfg(feature = "seated")]
const _: () = assert!(size_of::<FlatNode>() == 32);

#[cfg(feature = "seated")]
impl FlatNode {
    #[inline(always)]
    pub(crate) fn is_visible(self) -> bool {
        (self.flags & FLAG_VISIBLE) != 0
    }

    #[inline(always)]
    pub(crate) fn is_named(self) -> bool {
        (self.flags & FLAG_NAMED) != 0
    }

    #[inline(always)]
    pub(crate) fn is_extra(self) -> bool {
        (self.flags & FLAG_EXTRA) != 0
    }

    #[inline(always)]
    pub(crate) fn is_keyword(self) -> bool {
        (self.flags & FLAG_IS_KEYWORD) != 0
    }

    #[inline(always)]
    pub(crate) fn has_external(self) -> bool {
        (self.flags & FLAG_HAS_EXTERNAL) != 0
    }

    #[inline(always)]
    pub(crate) fn has_error(self) -> bool {
        (self.flags & FLAG_HAS_ERROR) != 0
    }

    #[inline(always)]
    pub(crate) fn ext_state_changed(self) -> bool {
        (self.flags & FLAG_EXT_STATE_CHANGED) != 0
    }

    #[inline(always)]
    pub(crate) fn is_error(self) -> bool {
        self.raw_symbol == TS_BUILTIN_SYM_ERROR
    }
}

/// Reusable per-thread flat bump arena for raw CST nodes.
///
/// Resetting between files is `O(1)` (`clear()` resets vector lengths without deallocating).
#[cfg(feature = "seated")]
#[derive(Debug)]
pub(crate) struct FlatArena {
    pub(crate) nodes: Vec<FlatNode>,
    pub(crate) children: Vec<u32>,
    /// Packed external scanner serialized states.
    /// `ext_state_slices[0]` is always the empty initial state `(0, 0)`.
    pub(crate) ext_state_bytes: Vec<u8>,
    pub(crate) ext_state_slices: Vec<(u32, u16)>,
    pub(crate) root: u32,
}

#[cfg(feature = "seated")]
impl FlatArena {
    pub(crate) fn new() -> Self {
        let mut ext_state_slices = Vec::with_capacity(256);
        ext_state_slices.push((0, 0));
        Self {
            nodes: Vec::with_capacity(8192),
            children: Vec::with_capacity(8192),
            ext_state_bytes: Vec::with_capacity(1024),
            ext_state_slices,
            root: NODE_NONE,
        }
    }

    #[inline]
    pub(crate) fn clear(&mut self) {
        self.nodes.clear();
        self.children.clear();
        self.ext_state_bytes.clear();
        self.ext_state_slices.clear();
        self.ext_state_slices.push((0, 0));
        self.root = NODE_NONE;
    }

    #[inline(always)]
    pub(crate) fn push_node(&mut self, node: FlatNode) -> u32 {
        let id = self.nodes.len() as u32;
        self.nodes.push(node);
        id
    }

    #[inline(always)]
    pub(crate) fn push_ext_state(&mut self, bytes: &[u8]) -> u32 {
        if bytes.is_empty() {
            return 0;
        }
        let start = self.ext_state_bytes.len() as u32;
        self.ext_state_bytes.extend_from_slice(bytes);
        let id = self.ext_state_slices.len() as u32;
        self.ext_state_slices.push((start, bytes.len() as u16));
        id
    }

    #[inline(always)]
    pub(crate) fn ext_state(&self, id: u32) -> &[u8] {
        let (start, len) = self.ext_state_slices[id as usize];
        &self.ext_state_bytes[start as usize..start as usize + usize::from(len)]
    }

    #[inline(always)]
    pub(crate) fn ext_states_eq(&self, a: u32, b: u32) -> bool {
        if a == b {
            return true;
        }
        self.ext_state(a) == self.ext_state(b)
    }
}

/// Compact 28-byte materialized visible node stored in a flat `Vec<SeatedNodeData>`.
///
/// Uses left-child / right-sibling links so cursors and child traversals need zero heap
/// allocations and zero C FFI calls.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(crate) struct SeatedNodeData {
    pub(crate) kind_id: u16,
    pub(crate) field_id: u16,
    pub(crate) flags: u16,
    pub(crate) named_count: u16,
    pub(crate) start_byte: u32,
    pub(crate) end_byte: u32,
    pub(crate) parent: u32,
    pub(crate) first_child: u32,
    pub(crate) next_sibling: u32,
}

const _: () = assert!(size_of::<SeatedNodeData>() == 28);

impl SeatedNodeData {
    #[inline(always)]
    pub(crate) fn is_named(self) -> bool {
        (self.flags & VIS_NAMED) != 0
    }

    #[inline(always)]
    pub(crate) fn is_error(self) -> bool {
        (self.flags & VIS_ERROR) != 0
    }

    #[inline(always)]
    pub(crate) fn has_error(self) -> bool {
        (self.flags & VIS_HAS_ERROR) != 0
    }

    #[inline(always)]
    pub(crate) fn has_extra_field(self) -> bool {
        (self.flags & VIS_HAS_EXTRA_FIELD) != 0
    }
}

#[cfg(feature = "seated")]
#[derive(Clone, Copy, Debug)]
pub(crate) struct MatFrame {
    next_child_pos: u32,
    children_end: u32,
    production_id: u16,
    structural_idx: u16,
    fmap_start: u16,
    fmap_len: u16,
    is_visible: bool,
}

/// Reusable scratch buffers for materializing a visible tree into `Vec<SeatedNodeData>`.
#[derive(Debug)]
pub(crate) struct Materializer {
    #[cfg(feature = "seated")]
    walk_stack: Vec<MatFrame>,
    /// `(visible_node_id, last_child_id, inherited_fields_base)`
    vis_ancestors: Vec<(u32, u32, usize)>,
    /// `(walk_stack_depth, field_id)` for fields inherited through invisible ancestors.
    #[cfg(feature = "seated")]
    inherited_fields: Vec<(usize, TSFieldId)>,
}

impl Materializer {
    pub(crate) fn new() -> Self {
        Self {
            #[cfg(feature = "seated")]
            walk_stack: Vec::with_capacity(256),
            vis_ancestors: Vec::with_capacity(128),
            #[cfg(feature = "seated")]
            inherited_fields: Vec::with_capacity(32),
        }
    }

    /// Materializes every visible node in `arena` into `out` in exact `TSTreeCursor` order.
    #[cfg(feature = "seated")]
    pub(crate) fn materialize_flat(
        &mut self,
        arena: &FlatArena,
        lang: LangRef,
        out: &mut Vec<SeatedNodeData>,
        extra_fields: &mut Vec<(u32, TSFieldId)>,
    ) {
        out.clear();
        extra_fields.clear();
        if arena.root == NODE_NONE {
            return;
        }
        self.walk_stack.clear();
        self.vis_ancestors.clear();
        self.inherited_fields.clear();

        let nodes = arena.nodes.as_slice();
        let children = arena.children.as_slice();
        out.reserve(nodes.len() / 2 + 64);

        let raw_lang = lang.raw();
        let public_symbol_map = raw_lang.public_symbol_map;
        let symbol_metadata = raw_lang.symbol_metadata;
        let alias_sequences = raw_lang.alias_sequences;
        let max_alias_stride = usize::from(raw_lang.max_alias_sequence_length);
        let has_fields = raw_lang.field_count != 0;
        let field_map_slices = raw_lang.field_map_slices;
        let field_map_entries = raw_lang.field_map_entries;

        let root_node = nodes[arena.root as usize];
        let tree_has_error = root_node.is_error() || root_node.has_error();
        let root_meta = lang.symbol_metadata(root_node.raw_symbol);
        let root_public = lang.public_symbol(root_node.raw_symbol);
        let mut root_flags = if root_meta.named { VIS_NAMED } else { 0 };
        if root_node.is_error() {
            root_flags |= VIS_ERROR | VIS_HAS_ERROR;
        } else if root_node.has_error() {
            root_flags |= VIS_HAS_ERROR;
        }
        out.push(SeatedNodeData {
            kind_id: root_public,
            field_id: 0,
            flags: root_flags,
            named_count: 0,
            start_byte: root_node.start_byte,
            end_byte: root_node.end_byte,
            parent: NODE_NONE,
            first_child: NODE_NONE,
            next_sibling: NODE_NONE,
        });

        if root_node.child_count == 0 {
            return;
        }

        let (mut fmap_start, mut fmap_len) = if has_fields && root_node.production_id != 0 {
            // SAFETY: `production_id < production_id_count` in the static grammar table.
            let s = unsafe { *field_map_slices.add(usize::from(root_node.production_id)) };
            (s.index, s.length)
        } else {
            (0, 0)
        };
        let mut next_child_pos = root_node.children_start;
        let mut children_end = root_node.children_start + u32::from(root_node.child_count);
        let mut production_id = root_node.production_id;
        let mut structural_idx = 0u16;
        let mut frame_is_visible = true;

        let mut vp_id = 0u32;
        let mut last_child = NODE_NONE;
        let mut inherited_base = 0usize;
        let mut vp_named_delta = 0u16;

        loop {
            while next_child_pos < children_end {
                let child_id = children[next_child_pos as usize];
                next_child_pos += 1;
                let child = nodes[child_id as usize];

                let is_extra = child.is_extra();
                let struct_idx = structural_idx;
                if !is_extra {
                    structural_idx = struct_idx + 1;
                }

                let mut alias = 0u16;
                let mut direct_field_id: TSFieldId = 0;
                if !is_extra && production_id != 0 {
                    let sidx = usize::from(struct_idx);
                    if sidx < max_alias_stride {
                        // SAFETY: `production_id < production_id_count` and
                        // `sidx < max_alias_sequence_length`.
                        alias = unsafe {
                            *alias_sequences
                                .add(usize::from(production_id) * max_alias_stride + sidx)
                        };
                    }
                    if fmap_len != 0 {
                        // SAFETY: `fmap_start..fmap_start + fmap_len` is a valid slice from
                        // `field_map_slices[production_id]` into `field_map_entries`.
                        let fmap = unsafe {
                            std::slice::from_raw_parts(
                                field_map_entries.add(usize::from(fmap_start)),
                                usize::from(fmap_len),
                            )
                        };
                        for entry in fmap {
                            if !entry.inherited && u16::from(entry.child_index) == struct_idx {
                                direct_field_id = entry.field_id;
                                break;
                            }
                        }
                    }
                }

                let visible = alias != 0 || child.is_visible();
                if visible {
                    let effective_sym = if alias != 0 { alias } else { child.raw_symbol };
                    let is_named = if alias != 0 {
                        // SAFETY: `alias` is a valid symbol index in `symbol_metadata`.
                        unsafe { (*symbol_metadata.add(usize::from(alias))).named }
                    } else {
                        child.is_named()
                    };
                    let public_kind = if tree_has_error && effective_sym == TS_BUILTIN_SYM_ERROR {
                        TS_BUILTIN_SYM_ERROR
                    } else {
                        // SAFETY: `effective_sym` is a valid non-ERROR symbol in `public_symbol_map`.
                        unsafe { *public_symbol_map.add(usize::from(effective_sym)) }
                    };

                    let new_id = out.len() as u32;
                    let mut flags = if is_named { VIS_NAMED } else { 0 };
                    if tree_has_error {
                        if effective_sym == TS_BUILTIN_SYM_ERROR {
                            flags |= VIS_ERROR | VIS_HAS_ERROR;
                        } else if child.has_error() {
                            flags |= VIS_HAS_ERROR;
                        }
                    }

                    let field_id = if inherited_base == self.inherited_fields.len() {
                        direct_field_id
                    } else {
                        let inherited_slice = &self.inherited_fields[inherited_base..];
                        let fid = if direct_field_id != 0 {
                            direct_field_id
                        } else {
                            inherited_slice.last().map_or(0, |&(_, f)| f)
                        };
                        for &(_, outer_field) in inherited_slice {
                            if outer_field != fid {
                                extra_fields.push((new_id, outer_field));
                                flags |= VIS_HAS_EXTRA_FIELD;
                            }
                        }
                        fid
                    };

                    if last_child == NODE_NONE {
                        out[vp_id as usize].first_child = new_id;
                    } else {
                        out[last_child as usize].next_sibling = new_id;
                    }
                    last_child = new_id;
                    if is_named {
                        vp_named_delta = vp_named_delta.saturating_add(1);
                    }

                    out.push(SeatedNodeData {
                        kind_id: public_kind,
                        field_id,
                        flags,
                        named_count: 0,
                        start_byte: child.start_byte,
                        end_byte: child.end_byte,
                        parent: vp_id,
                        first_child: NODE_NONE,
                        next_sibling: NODE_NONE,
                    });

                    if child.child_count > 0 {
                        if vp_named_delta != 0 {
                            let nc = &mut out[vp_id as usize].named_count;
                            *nc = nc.saturating_add(vp_named_delta);
                            vp_named_delta = 0;
                        }
                        self.walk_stack.push(MatFrame {
                            next_child_pos,
                            children_end,
                            production_id,
                            structural_idx,
                            fmap_start,
                            fmap_len,
                            is_visible: frame_is_visible,
                        });
                        self.vis_ancestors.push((vp_id, last_child, inherited_base));

                        vp_id = new_id;
                        last_child = NODE_NONE;
                        inherited_base = self.inherited_fields.len();

                        next_child_pos = child.children_start;
                        children_end = child.children_start + u32::from(child.child_count);
                        production_id = child.production_id;
                        structural_idx = 0;
                        frame_is_visible = true;
                        if has_fields && production_id != 0 {
                            // SAFETY: `production_id < production_id_count`.
                            let s = unsafe { *field_map_slices.add(usize::from(production_id)) };
                            fmap_start = s.index;
                            fmap_len = s.length;
                        } else {
                            fmap_start = 0;
                            fmap_len = 0;
                        }
                    }
                } else if child.child_count > 0 {
                    self.walk_stack.push(MatFrame {
                        next_child_pos,
                        children_end,
                        production_id,
                        structural_idx,
                        fmap_start,
                        fmap_len,
                        is_visible: frame_is_visible,
                    });
                    if direct_field_id != 0 {
                        self.inherited_fields
                            .push((self.walk_stack.len(), direct_field_id));
                    }

                    next_child_pos = child.children_start;
                    children_end = child.children_start + u32::from(child.child_count);
                    production_id = child.production_id;
                    structural_idx = 0;
                    frame_is_visible = false;
                    if has_fields && production_id != 0 {
                        // SAFETY: `production_id < production_id_count`.
                        let s = unsafe { *field_map_slices.add(usize::from(production_id)) };
                        fmap_start = s.index;
                        fmap_len = s.length;
                    } else {
                        fmap_start = 0;
                        fmap_len = 0;
                    }
                }
            }

            let finished_depth = self.walk_stack.len();
            if !self.inherited_fields.is_empty() {
                while self
                    .inherited_fields
                    .last()
                    .is_some_and(|&(d, _)| d >= finished_depth)
                {
                    let _ = self.inherited_fields.pop();
                }
            }
            if frame_is_visible {
                if vp_named_delta != 0 {
                    let nc = &mut out[vp_id as usize].named_count;
                    *nc = nc.saturating_add(vp_named_delta);
                    vp_named_delta = 0;
                }
                if let Some((prev_vp, prev_last, prev_base)) = self.vis_ancestors.pop() {
                    vp_id = prev_vp;
                    last_child = prev_last;
                    inherited_base = prev_base;
                }
            }

            let Some(parent_frame) = self.walk_stack.pop() else {
                break;
            };
            next_child_pos = parent_frame.next_child_pos;
            children_end = parent_frame.children_end;
            production_id = parent_frame.production_id;
            structural_idx = parent_frame.structural_idx;
            fmap_start = parent_frame.fmap_start;
            fmap_len = parent_frame.fmap_len;
            frame_is_visible = parent_frame.is_visible;
        }
    }

    /// Materializes a fallback `tree_sitter::Tree` (e.g. a file with syntax errors) into `out`.
    pub(crate) fn materialize_ts_tree(
        &mut self,
        tree: &tree_sitter::Tree,
        out: &mut Vec<SeatedNodeData>,
        extra_fields: &mut Vec<(u32, TSFieldId)>,
    ) {
        out.clear();
        extra_fields.clear();
        self.vis_ancestors.clear();

        let mut cursor = tree.walk();
        let root = cursor.node();
        out.push(Self::node_from_ts(root, 0, NODE_NONE));
        self.vis_ancestors.push((0, NODE_NONE, 0));

        if !cursor.goto_first_child() {
            return;
        }

        loop {
            let node = cursor.node();
            let field_id = cursor.field_id().map_or(0, NonZeroU16::get);
            let is_named = node.is_named();
            let new_id = out.len() as u32;
            let vis_parent = if let Some((vp, last_child, _)) = self.vis_ancestors.last_mut() {
                let vp_id = *vp;
                if *last_child == NODE_NONE {
                    out[vp_id as usize].first_child = new_id;
                } else {
                    out[*last_child as usize].next_sibling = new_id;
                }
                *last_child = new_id;
                if is_named {
                    out[vp_id as usize].named_count =
                        out[vp_id as usize].named_count.saturating_add(1);
                }
                vp_id
            } else {
                NODE_NONE
            };

            out.push(Self::node_from_ts(node, field_id, vis_parent));

            if cursor.goto_first_child() {
                self.vis_ancestors.push((new_id, NODE_NONE, 0));
                continue;
            }

            while !cursor.goto_next_sibling() {
                if !cursor.goto_parent() {
                    return;
                }
                let _ = self.vis_ancestors.pop();
            }
        }
    }

    #[inline]
    fn node_from_ts(node: tree_sitter::Node<'_>, field_id: u16, parent: u32) -> SeatedNodeData {
        let mut flags = 0u16;
        if node.is_named() {
            flags |= VIS_NAMED;
        }
        if node.is_error() {
            flags |= VIS_ERROR;
        }
        if node.has_error() {
            flags |= VIS_HAS_ERROR;
        }
        SeatedNodeData {
            kind_id: node.kind_id(),
            field_id,
            flags,
            named_count: 0,
            start_byte: u32::try_from(node.start_byte()).unwrap_or(u32::MAX),
            end_byte: u32::try_from(node.end_byte()).unwrap_or(u32::MAX),
            parent,
            first_child: NODE_NONE,
            next_sibling: NODE_NONE,
        }
    }
}
