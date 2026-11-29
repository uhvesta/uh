//! Direct `seated-tree` node, reusable cursor, and cached integer `kind_id` / `field_id`
//! helpers for fast Swift AST traversal without per-node UTF-8 conversion, string field
//! lookups, or O(n^2) indexed child scans.

#![expect(
    clippy::field_scoped_visibility_modifiers,
    reason = "crate-private cached tree-sitter kind and field IDs shared across extractor modules"
)]

use core::cell::RefCell;
use core::num::NonZeroU16;
use std::sync::OnceLock;

pub(crate) use seated_tree::SeatedCursor as TreeCursor;
use seated_tree::{ParseError as SeatedParseError, SeatedNode, SeatedParser, SeatedTree};
use uhdiff_hir::parse::treesitter::{ParseError, Span};

use crate::language;

thread_local! {
    /// Per-thread reusable `seated-tree` parser configured for Swift.
    static SWIFT_PARSER: RefCell<Option<SeatedParser>> = const { RefCell::new(None) };
}

/// Parses Swift source text into a [`SeatedTree`] using a thread-local [`SeatedParser`] and
/// passes it to `visit`, reusing all internal arena buffers across calls.
///
/// # Errors
///
/// Returns [`ParseError::LanguageVersionMismatch`] if the grammar ABI is incompatible, or
/// [`ParseError::ParseFailed`] if parsing fails.
pub(crate) fn parse_with<R>(
    source: &str,
    visit: impl FnOnce(&SeatedTree<'_>) -> R,
) -> Result<R, ParseError> {
    SWIFT_PARSER.with(|cell| {
        let mut guard = cell.borrow_mut();
        let parser = if let Some(existing) = guard.as_mut() {
            existing
        } else {
            let created = SeatedParser::new(&language()).map_err(|err| match err {
                SeatedParseError::LanguageVersionMismatch => ParseError::LanguageVersionMismatch,
                SeatedParseError::ParseFailed => ParseError::ParseFailed,
            })?;
            guard.insert(created)
        };
        parser
            .parse_with(source, visit)
            .map_err(|_err| ParseError::ParseFailed)
    })
}

/// Unique identity of a node within its [`SeatedTree`], usable as a map key.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct NodeId {
    /// 0-based start byte offset.
    start_byte: usize,
    /// 0-based exclusive end byte offset.
    end_byte: usize,
    /// Grammar symbol ID.
    kind_id: u16,
    /// Ancestor depth from the root node.
    depth: u16,
}

/// Borrowed `seated-tree` node with integer `kind_id()` / `child_by_field_id()` access and cursor
/// helpers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct AstNode<'tree>(SeatedNode<'tree>);

impl<'tree> AstNode<'tree> {
    /// Wraps a raw [`SeatedNode`].
    #[must_use]
    pub(crate) const fn new(node: SeatedNode<'tree>) -> Self {
        Self(node)
    }

    /// Returns the unique identity of this node within its tree.
    #[must_use]
    pub(crate) fn id(self) -> NodeId {
        let mut depth = 0_u16;
        let mut cur = self.0;
        while let Some(parent) = cur.parent() {
            depth = depth.saturating_add(1);
            cur = parent;
        }
        NodeId {
            start_byte: self.0.start_byte(),
            end_byte: self.0.end_byte(),
            kind_id: self.0.kind_id(),
            depth,
        }
    }

    /// Returns the grammar's numeric symbol ID for this node (avoids `from_utf8`).
    #[must_use]
    pub(crate) fn kind_id(self) -> u16 {
        self.0.kind_id()
    }

    /// Returns `true` if this node is a named grammar node.
    #[must_use]
    pub(crate) fn is_named(self) -> bool {
        self.0.is_named()
    }

    /// Returns `true` if this node is a Tree-sitter `ERROR` node.
    #[must_use]
    pub(crate) fn is_error(self) -> bool {
        self.0.is_error()
    }

    /// Returns `true` if this node or any descendant contains a syntax error.
    #[must_use]
    pub(crate) fn has_error(self) -> bool {
        self.0.has_error()
    }

    /// Creates a [`TreeCursor`] rooted at this node.
    #[must_use]
    pub(crate) fn walk(self) -> TreeCursor<'tree> {
        self.0.walk()
    }

    /// Returns the parent node, if any.
    #[must_use]
    pub(crate) fn parent(self) -> Option<Self> {
        self.0.parent().map(Self)
    }

    /// Returns the next sibling node (named or anonymous), if any.
    #[must_use]
    pub(crate) fn next_sibling(self) -> Option<Self> {
        self.0.next_sibling().map(Self)
    }

    /// Returns the previous sibling node (named or anonymous), if any.
    #[must_use]
    pub(crate) fn prev_sibling(self) -> Option<Self> {
        let parent = self.parent()?;
        let mut prev = None;
        let mut cursor = parent.walk();
        if cursor.goto_first_child() {
            loop {
                let current = Self(cursor.node());
                if current == self {
                    return prev;
                }
                prev = Some(current);
                if !cursor.goto_next_sibling() {
                    break;
                }
            }
        }
        None
    }

    /// Returns the next named sibling node, if any.
    #[must_use]
    pub(crate) fn next_named_sibling(self) -> Option<Self> {
        self.0.next_named_sibling().map(Self)
    }

    /// Returns the child associated with the given cached grammar field ID.
    #[must_use]
    pub(crate) fn child_by_field_id(self, field_id: u16) -> Option<Self> {
        self.0.child_by_field_id(field_id).map(Self)
    }

    /// Returns the `index`-th child (named or anonymous), if it exists.
    #[must_use]
    pub(crate) fn child(self, index: u32) -> Option<Self> {
        let idx = usize::try_from(index).ok()?;
        self.0.children().nth(idx).map(Self)
    }

    /// Returns the `index`-th named child, if it exists.
    #[must_use]
    pub(crate) fn named_child(self, index: usize) -> Option<Self> {
        self.0.named_child(index).map(Self)
    }

    /// Returns the number of named children of this node.
    #[must_use]
    pub(crate) fn named_child_count(self) -> usize {
        self.0.named_child_count()
    }

    /// Returns the 0-based start byte offset of this node.
    #[must_use]
    pub(crate) fn start_byte(self) -> usize {
        self.0.start_byte()
    }

    /// Returns the 0-based exclusive end byte offset of this node.
    #[must_use]
    pub(crate) fn end_byte(self) -> usize {
        self.0.end_byte()
    }

    /// Returns the 1-based line and 0-based byte [`Span`] of this node.
    #[must_use]
    pub(crate) fn span(self) -> Span {
        span_between(self, self)
    }

    /// Returns the source slice covered by this node, or `""` if out of bounds.
    #[must_use]
    pub(crate) fn text(self, source: &str) -> &str {
        source
            .get(self.0.start_byte()..self.0.end_byte())
            .unwrap_or("")
    }
}

/// Returns the [`Span`] from the start of `from` to the end of `to` (1-based lines).
#[must_use]
pub(crate) fn span_between(from: AstNode<'_>, to: AstNode<'_>) -> Span {
    let byte = |offset: usize| u32::try_from(offset).unwrap_or(u32::MAX);
    Span::new(
        from.0.start_line(),
        to.0.end_line(),
        byte(from.0.start_byte()),
        byte(to.0.end_byte()),
    )
}

/// Visits every named child of `node` in order using a single [`TreeCursor`].
pub(crate) fn for_each_named_child<'tree>(
    node: AstNode<'tree>,
    mut visit: impl FnMut(AstNode<'tree>),
) {
    let mut cursor = node.walk();
    if cursor.goto_first_child() {
        loop {
            let child = cursor.node();
            if child.is_named() {
                visit(AstNode(child));
            }
            if !cursor.goto_next_sibling() {
                break;
            }
        }
    }
}

/// Visits every named child of the node currently focused by `cursor`, restoring `cursor`
/// to that parent node before returning.
pub(crate) fn for_each_named_child_cursor<'tree>(
    cursor: &mut TreeCursor<'tree>,
    mut visit: impl FnMut(&mut TreeCursor<'tree>),
) {
    if cursor.goto_first_child() {
        loop {
            if cursor.node().is_named() {
                visit(cursor);
            }
            if !cursor.goto_next_sibling() {
                break;
            }
        }
        let _: bool = cursor.goto_parent();
    }
}

/// Visits every child (named or anonymous) of `node` paired with its numeric field ID
/// (`0` if unfielded) using a single [`TreeCursor`].
pub(crate) fn for_each_fielded_child<'tree>(
    node: AstNode<'tree>,
    mut visit: impl FnMut(u16, AstNode<'tree>),
) {
    let mut cursor = node.walk();
    if cursor.goto_first_child() {
        loop {
            let fid = cursor.field_id().map_or(0, NonZeroU16::get);
            visit(fid, AstNode(cursor.node()));
            if !cursor.goto_next_sibling() {
                break;
            }
        }
    }
}

/// Returns the first named child of `node`, if any.
#[must_use]
pub(crate) fn first_named_child(node: AstNode<'_>) -> Option<AstNode<'_>> {
    node.named_child(0)
}

/// Returns the last named child of `node`, if any.
#[must_use]
pub(crate) fn last_named_child(node: AstNode<'_>) -> Option<AstNode<'_>> {
    let idx = node.named_child_count().checked_sub(1)?;
    node.named_child(idx)
}

/// Returns the first named child of `node` matching `pred`, using a single [`TreeCursor`].
pub(crate) fn find_named_child<'tree>(
    node: AstNode<'tree>,
    mut pred: impl FnMut(AstNode<'tree>) -> bool,
) -> Option<AstNode<'tree>> {
    let mut cursor = node.walk();
    if cursor.goto_first_child() {
        loop {
            let child = cursor.node();
            if child.is_named() {
                let wrapped = AstNode(child);
                if pred(wrapped) {
                    return Some(wrapped);
                }
            }
            if !cursor.goto_next_sibling() {
                break;
            }
        }
    }
    None
}

/// Returns the last named child of `node` matching `pred`, using a single [`TreeCursor`].
pub(crate) fn find_last_named_child<'tree>(
    node: AstNode<'tree>,
    mut pred: impl FnMut(AstNode<'tree>) -> bool,
) -> Option<AstNode<'tree>> {
    let mut found = None;
    for_each_named_child(node, |child| {
        if pred(child) {
            found = Some(child);
        }
    });
    found
}

/// Returns `true` if any direct named child of `node` satisfies `pred`.
pub(crate) fn any_named_child<'tree>(
    node: AstNode<'tree>,
    pred: impl FnMut(AstNode<'tree>) -> bool,
) -> bool {
    find_named_child(node, pred).is_some()
}

/// Returns `true` if any direct child (named or anonymous) of `node` satisfies `pred`.
pub(crate) fn any_fielded_child<'tree>(
    node: AstNode<'tree>,
    mut pred: impl FnMut(u16, AstNode<'tree>) -> bool,
) -> bool {
    let mut cursor = node.walk();
    if cursor.goto_first_child() {
        loop {
            let fid = cursor.field_id().map_or(0, NonZeroU16::get);
            if pred(fid, AstNode(cursor.node())) {
                return true;
            }
            if !cursor.goto_next_sibling() {
                break;
            }
        }
    }
    false
}

/// Extracts `(field_a, field_b)` from `node` in a single [`TreeCursor`] pass.
#[must_use]
pub(crate) fn two_fields(
    node: AstNode<'_>,
    field_a: u16,
    field_b: u16,
) -> (Option<AstNode<'_>>, Option<AstNode<'_>>) {
    let mut first = None;
    let mut second = None;
    let mut cursor = node.walk();
    if cursor.goto_first_child() {
        loop {
            let fid = cursor.field_id().map_or(0, NonZeroU16::get);
            if fid == field_a && first.is_none() {
                first = Some(AstNode(cursor.node()));
                if second.is_some() {
                    break;
                }
            } else if fid == field_b && second.is_none() {
                second = Some(AstNode(cursor.node()));
                if first.is_some() {
                    break;
                }
            } else {
                // Other child or punctuation.
            }
            if !cursor.goto_next_sibling() {
                break;
            }
        }
    }
    (first, second)
}

/// Cached numeric `tree-sitter-swift` symbol IDs for hot-loop dispatch and leaf pruning.
#[derive(Debug, Clone, Copy)]
pub(crate) struct SwiftKindIds {
    /// Cached `additive_expression` kind ID.
    pub(crate) additive_expression: u16,
    /// Cached `array_literal` kind ID.
    pub(crate) array_literal: u16,
    /// Cached `array_type` kind ID.
    pub(crate) array_type: u16,
    /// Cached `as_expression` kind ID.
    pub(crate) as_expression: u16,
    /// Cached `assignment` kind ID.
    pub(crate) assignment: u16,
    /// Cached `associatedtype_declaration` kind ID.
    pub(crate) associatedtype_declaration: u16,
    /// Cached `attribute` kind ID.
    pub(crate) attribute: u16,
    /// Cached `await_expression` kind ID.
    pub(crate) await_expression: u16,
    /// Cached `bin_literal` kind ID.
    pub(crate) bin_literal: u16,
    /// Cached `bitwise_operation` kind ID.
    pub(crate) bitwise_operation: u16,
    /// Cached `boolean_literal` kind ID.
    pub(crate) boolean_literal: u16,
    /// Cached `bracket_qualified_type` kind ID (optional, `u16::MAX` if absent).
    pub(crate) bracket_qualified_type: u16,
    /// Cached `call_expression` kind ID.
    pub(crate) call_expression: u16,
    /// Cached `call_suffix` kind ID.
    pub(crate) call_suffix: u16,
    /// Cached `capture_list` kind ID.
    pub(crate) capture_list: u16,
    /// Cached `capture_list_item` kind ID.
    pub(crate) capture_list_item: u16,
    /// Cached `catch_block` kind ID.
    pub(crate) catch_block: u16,
    /// Cached `catch_keyword` kind ID.
    pub(crate) catch_keyword: u16,
    /// Cached `class_declaration` kind ID.
    pub(crate) class_declaration: u16,
    /// Cached `comment` kind ID.
    pub(crate) comment: u16,
    /// Cached `comparison_expression` kind ID.
    pub(crate) comparison_expression: u16,
    /// Cached `computed_getter` kind ID.
    pub(crate) computed_getter: u16,
    /// Cached `computed_property` kind ID.
    pub(crate) computed_property: u16,
    /// Cached `conjunction_expression` kind ID.
    pub(crate) conjunction_expression: u16,
    /// Cached `constructor_expression` kind ID.
    pub(crate) constructor_expression: u16,
    /// Cached `constructor_suffix` kind ID.
    pub(crate) constructor_suffix: u16,
    /// Cached `consume_expression` kind ID (optional, `u16::MAX` if absent).
    pub(crate) consume_expression: u16,
    /// Cached `control_transfer_statement` kind ID.
    pub(crate) control_transfer_statement: u16,
    /// Cached `deinit_declaration` kind ID.
    pub(crate) deinit_declaration: u16,
    /// Cached `dictionary_literal` kind ID.
    pub(crate) dictionary_literal: u16,
    /// Cached `dictionary_type` kind ID.
    pub(crate) dictionary_type: u16,
    /// Cached `disjunction_expression` kind ID.
    pub(crate) disjunction_expression: u16,
    /// Cached `else` kind ID (optional named, `u16::MAX` if absent).
    pub(crate) else_branch: u16,
    /// Cached `enum_entry` kind ID.
    pub(crate) enum_entry: u16,
    /// Cached `equality_constraint` kind ID.
    pub(crate) equality_constraint: u16,
    /// Cached `equality_expression` kind ID.
    pub(crate) equality_expression: u16,
    /// Cached `existential_type` kind ID.
    pub(crate) existential_type: u16,
    /// Cached `for_statement` kind ID.
    pub(crate) for_statement: u16,
    /// Cached `fully_open_range` kind ID.
    pub(crate) fully_open_range: u16,
    /// Cached `function_body` kind ID.
    pub(crate) function_body: u16,
    /// Cached `function_declaration` kind ID.
    pub(crate) function_declaration: u16,
    /// Cached `function_type` kind ID.
    pub(crate) function_type: u16,
    /// Cached `guard_statement` kind ID.
    pub(crate) guard_statement: u16,
    /// Cached `hex_literal` kind ID.
    pub(crate) hex_literal: u16,
    /// Cached `identifier` kind ID.
    pub(crate) identifier: u16,
    /// Cached `if_statement` kind ID.
    pub(crate) if_statement: u16,
    /// Cached `import_declaration` kind ID.
    pub(crate) import_declaration: u16,
    /// Cached `infix_expression` kind ID.
    pub(crate) infix_expression: u16,
    /// Cached `inheritance_constraint` kind ID.
    pub(crate) inheritance_constraint: u16,
    /// Cached `inheritance_modifier` kind ID.
    pub(crate) inheritance_modifier: u16,
    /// Cached `inheritance_specifier` kind ID.
    pub(crate) inheritance_specifier: u16,
    /// Cached `init_declaration` kind ID.
    pub(crate) init_declaration: u16,
    /// Cached `integer_literal` kind ID.
    pub(crate) integer_literal: u16,
    /// Cached `interpolated_expression` kind ID.
    pub(crate) interpolated_expression: u16,
    /// Cached `key_path_expression` kind ID.
    pub(crate) key_path_expression: u16,
    /// Cached `lambda_function_type` kind ID.
    pub(crate) lambda_function_type: u16,
    /// Cached `lambda_function_type_parameters` kind ID.
    pub(crate) lambda_function_type_parameters: u16,
    /// Cached `lambda_literal` kind ID.
    pub(crate) lambda_literal: u16,
    /// Cached `lambda_parameter` kind ID.
    pub(crate) lambda_parameter: u16,
    /// Cached `line_str_text` kind ID.
    pub(crate) line_str_text: u16,
    /// Cached `line_string_literal` kind ID.
    pub(crate) line_string_literal: u16,
    /// Cached `metatype` kind ID.
    pub(crate) metatype: u16,
    /// Cached `modifiers` kind ID.
    pub(crate) modifiers: u16,
    /// Cached `multi_line_str_text` kind ID.
    pub(crate) multi_line_str_text: u16,
    /// Cached `multi_line_string_literal` kind ID.
    pub(crate) multi_line_string_literal: u16,
    /// Cached `multiline_comment` kind ID.
    pub(crate) multiline_comment: u16,
    /// Cached `multiplicative_expression` kind ID.
    pub(crate) multiplicative_expression: u16,
    /// Cached `navigation_expression` kind ID.
    pub(crate) navigation_expression: u16,
    /// Cached `navigation_suffix` kind ID.
    pub(crate) navigation_suffix: u16,
    /// Cached `nil` kind ID.
    pub(crate) nil_kw: u16,
    /// Cached `nil_coalescing_expression` kind ID.
    pub(crate) nil_coalescing_expression: u16,
    /// Cached `oct_literal` kind ID.
    pub(crate) oct_literal: u16,
    /// Cached `opaque_type` kind ID.
    pub(crate) opaque_type: u16,
    /// Cached `open_end_range_expression` kind ID.
    pub(crate) open_end_range_expression: u16,
    /// Cached `open_start_range_expression` kind ID.
    pub(crate) open_start_range_expression: u16,
    /// Cached `optional_type` kind ID.
    pub(crate) optional_type: u16,
    /// Cached `ownership_modifier` kind ID.
    pub(crate) ownership_modifier: u16,
    /// Cached `parameter` kind ID.
    pub(crate) parameter: u16,
    /// Cached `parenthesized_expression` kind ID.
    pub(crate) parenthesized_expression: u16,
    /// Cached `pattern` kind ID.
    pub(crate) pattern: u16,
    /// Cached `postfix_expression` kind ID.
    pub(crate) postfix_expression: u16,
    /// Cached `prefix_expression` kind ID.
    pub(crate) prefix_expression: u16,
    /// Cached `property_declaration` kind ID.
    pub(crate) property_declaration: u16,
    /// Cached `property_modifier` kind ID.
    pub(crate) property_modifier: u16,
    /// Cached `protocol_composition_type` kind ID.
    pub(crate) protocol_composition_type: u16,
    /// Cached `protocol_declaration` kind ID.
    pub(crate) protocol_declaration: u16,
    /// Cached `protocol_function_declaration` kind ID.
    pub(crate) protocol_function_declaration: u16,
    /// Cached `protocol_property_declaration` kind ID.
    pub(crate) protocol_property_declaration: u16,
    /// Cached `range_expression` kind ID.
    pub(crate) range_expression: u16,
    /// Cached `raw_str_part` kind ID.
    pub(crate) raw_str_part: u16,
    /// Cached `raw_string_literal` kind ID.
    pub(crate) raw_string_literal: u16,
    /// Cached `real_literal` kind ID.
    pub(crate) real_literal: u16,
    /// Cached `self_expression` kind ID.
    pub(crate) self_expression: u16,
    /// Cached `simple_identifier` kind ID.
    pub(crate) simple_identifier: u16,
    /// Cached `statements` kind ID.
    pub(crate) statements: u16,
    /// Cached `str_escaped_char` kind ID.
    pub(crate) str_escaped_char: u16,
    /// Cached `subscript_declaration` kind ID.
    pub(crate) subscript_declaration: u16,
    /// Cached `super_expression` kind ID.
    pub(crate) super_expression: u16,
    /// Cached `suppressed_constraint` kind ID (optional, `u16::MAX` if absent).
    pub(crate) suppressed_constraint: u16,
    /// Cached `switch_entry` kind ID.
    pub(crate) switch_entry: u16,
    /// Cached `switch_expression` kind ID (optional, `u16::MAX` if absent).
    pub(crate) switch_expression: u16,
    /// Cached `switch_pattern` kind ID.
    pub(crate) switch_pattern: u16,
    /// Cached `switch_statement` kind ID.
    pub(crate) switch_statement: u16,
    /// Cached `ternary_expression` kind ID.
    pub(crate) ternary_expression: u16,
    /// Cached `try_expression` kind ID.
    pub(crate) try_expression: u16,
    /// Cached `tuple_expression` kind ID.
    pub(crate) tuple_expression: u16,
    /// Cached `tuple_pattern` kind ID.
    pub(crate) tuple_pattern: u16,
    /// Cached `tuple_type` kind ID.
    pub(crate) tuple_type: u16,
    /// Cached `tuple_type_item` kind ID.
    pub(crate) tuple_type_item: u16,
    /// Cached `type_annotation` kind ID.
    pub(crate) type_annotation: u16,
    /// Cached `type_arguments` kind ID.
    pub(crate) type_arguments: u16,
    /// Cached `type_constraints` kind ID.
    pub(crate) type_constraints: u16,
    /// Cached `type_identifier` kind ID.
    pub(crate) type_identifier: u16,
    /// Cached `type_modifiers` kind ID.
    pub(crate) type_modifiers: u16,
    /// Cached `type_pack_expansion` kind ID (optional, `u16::MAX` if absent).
    pub(crate) type_pack_expansion: u16,
    /// Cached `type_parameter` kind ID.
    pub(crate) type_parameter: u16,
    /// Cached `type_parameter_pack` kind ID (optional, `u16::MAX` if absent).
    pub(crate) type_parameter_pack: u16,
    /// Cached `type_parameters` kind ID.
    pub(crate) type_parameters: u16,
    /// Cached `typealias_declaration` kind ID.
    pub(crate) typealias_declaration: u16,
    /// Cached `unsafe_expression` kind ID (optional, `u16::MAX` if absent).
    pub(crate) unsafe_expression: u16,
    /// Cached `user_type` kind ID.
    pub(crate) user_type: u16,
    /// Cached `value_argument` kind ID.
    pub(crate) value_argument: u16,
    /// Cached `value_argument_label` kind ID.
    pub(crate) value_argument_label: u16,
    /// Cached `value_arguments` kind ID.
    pub(crate) value_arguments: u16,
    /// Cached `value_binding_pattern` kind ID.
    pub(crate) value_binding_pattern: u16,
    /// Cached `visibility_modifier` kind ID.
    pub(crate) visibility_modifier: u16,
    /// Cached `while_statement` kind ID.
    pub(crate) while_statement: u16,
    // Anonymous token kind IDs.
    /// Cached anonymous `[` token kind ID.
    pub(crate) tok_lbracket: u16,
    /// Cached anonymous `...` token kind ID.
    pub(crate) tok_ellipsis: u16,
    /// Cached anonymous `async` token kind ID.
    pub(crate) tok_async: u16,
    /// Cached anonymous `=` token kind ID.
    pub(crate) tok_eq: u16,
    /// Cached anonymous `.` token kind ID.
    pub(crate) tok_dot: u16,
    /// Cached anonymous `?` token kind ID.
    pub(crate) tok_question: u16,
    /// Cached anonymous `:` token kind ID.
    pub(crate) tok_colon: u16,
    /// Cached anonymous `struct` keyword token kind ID.
    pub(crate) tok_struct: u16,
    /// Cached anonymous `class` keyword token kind ID.
    pub(crate) tok_class: u16,
    /// Cached anonymous `enum` keyword token kind ID.
    pub(crate) tok_enum: u16,
    /// Cached anonymous `protocol` keyword token kind ID.
    pub(crate) tok_protocol: u16,
    /// Cached anonymous `func` keyword token kind ID.
    pub(crate) tok_func: u16,
    /// Cached anonymous `var` keyword token kind ID.
    pub(crate) tok_var: u16,
    /// Cached anonymous `let` keyword token kind ID.
    pub(crate) tok_let: u16,
    /// Cached anonymous `typealias` keyword token kind ID.
    pub(crate) tok_typealias: u16,
}

impl SwiftKindIds {
    /// Resolves every symbol ID against `tree-sitter-swift`.
    #[expect(
        clippy::too_many_lines,
        reason = "flat table initializer for cached tree-sitter-swift kind IDs"
    )]
    fn init() -> Self {
        let lang = language();
        let id = |name: &str| lang.id_for_node_kind(name, true);
        let tok = |name: &str| lang.id_for_node_kind(name, false);
        let opt_id = |name: &str| {
            let raw = lang.id_for_node_kind(name, true);
            if raw == 0 { u16::MAX } else { raw }
        };
        Self {
            additive_expression: id("additive_expression"),
            array_literal: id("array_literal"),
            array_type: id("array_type"),
            as_expression: id("as_expression"),
            assignment: id("assignment"),
            associatedtype_declaration: id("associatedtype_declaration"),
            attribute: id("attribute"),
            await_expression: id("await_expression"),
            bin_literal: id("bin_literal"),
            bitwise_operation: id("bitwise_operation"),
            boolean_literal: id("boolean_literal"),
            bracket_qualified_type: opt_id("bracket_qualified_type"),
            call_expression: id("call_expression"),
            call_suffix: id("call_suffix"),
            capture_list: id("capture_list"),
            capture_list_item: id("capture_list_item"),
            catch_block: id("catch_block"),
            catch_keyword: id("catch_keyword"),
            class_declaration: id("class_declaration"),
            comment: id("comment"),
            comparison_expression: id("comparison_expression"),
            computed_getter: id("computed_getter"),
            computed_property: id("computed_property"),
            conjunction_expression: id("conjunction_expression"),
            constructor_expression: id("constructor_expression"),
            constructor_suffix: id("constructor_suffix"),
            consume_expression: opt_id("consume_expression"),
            control_transfer_statement: id("control_transfer_statement"),
            deinit_declaration: id("deinit_declaration"),
            dictionary_literal: id("dictionary_literal"),
            dictionary_type: id("dictionary_type"),
            disjunction_expression: id("disjunction_expression"),
            else_branch: opt_id("else"),
            enum_entry: id("enum_entry"),
            equality_constraint: id("equality_constraint"),
            equality_expression: id("equality_expression"),
            existential_type: id("existential_type"),
            for_statement: id("for_statement"),
            fully_open_range: id("fully_open_range"),
            function_body: id("function_body"),
            function_declaration: id("function_declaration"),
            function_type: id("function_type"),
            guard_statement: id("guard_statement"),
            hex_literal: id("hex_literal"),
            identifier: id("identifier"),
            if_statement: id("if_statement"),
            import_declaration: id("import_declaration"),
            infix_expression: id("infix_expression"),
            inheritance_constraint: id("inheritance_constraint"),
            inheritance_modifier: id("inheritance_modifier"),
            inheritance_specifier: id("inheritance_specifier"),
            init_declaration: id("init_declaration"),
            integer_literal: id("integer_literal"),
            interpolated_expression: id("interpolated_expression"),
            key_path_expression: id("key_path_expression"),
            lambda_function_type: id("lambda_function_type"),
            lambda_function_type_parameters: id("lambda_function_type_parameters"),
            lambda_literal: id("lambda_literal"),
            lambda_parameter: id("lambda_parameter"),
            line_str_text: id("line_str_text"),
            line_string_literal: id("line_string_literal"),
            metatype: id("metatype"),
            modifiers: id("modifiers"),
            multi_line_str_text: id("multi_line_str_text"),
            multi_line_string_literal: id("multi_line_string_literal"),
            multiline_comment: id("multiline_comment"),
            multiplicative_expression: id("multiplicative_expression"),
            navigation_expression: id("navigation_expression"),
            navigation_suffix: id("navigation_suffix"),
            nil_kw: opt_id("nil"),
            nil_coalescing_expression: id("nil_coalescing_expression"),
            oct_literal: id("oct_literal"),
            opaque_type: id("opaque_type"),
            open_end_range_expression: id("open_end_range_expression"),
            open_start_range_expression: id("open_start_range_expression"),
            optional_type: id("optional_type"),
            ownership_modifier: id("ownership_modifier"),
            parameter: id("parameter"),
            parenthesized_expression: opt_id("parenthesized_expression"),
            pattern: id("pattern"),
            postfix_expression: id("postfix_expression"),
            prefix_expression: id("prefix_expression"),
            property_declaration: id("property_declaration"),
            property_modifier: id("property_modifier"),
            protocol_composition_type: id("protocol_composition_type"),
            protocol_declaration: id("protocol_declaration"),
            protocol_function_declaration: id("protocol_function_declaration"),
            protocol_property_declaration: id("protocol_property_declaration"),
            range_expression: id("range_expression"),
            raw_str_part: id("raw_str_part"),
            raw_string_literal: id("raw_string_literal"),
            real_literal: id("real_literal"),
            self_expression: id("self_expression"),
            simple_identifier: id("simple_identifier"),
            statements: id("statements"),
            str_escaped_char: id("str_escaped_char"),
            subscript_declaration: id("subscript_declaration"),
            super_expression: id("super_expression"),
            suppressed_constraint: opt_id("suppressed_constraint"),
            switch_entry: id("switch_entry"),
            switch_expression: opt_id("switch_expression"),
            switch_pattern: id("switch_pattern"),
            switch_statement: id("switch_statement"),
            ternary_expression: id("ternary_expression"),
            try_expression: id("try_expression"),
            tuple_expression: id("tuple_expression"),
            tuple_pattern: opt_id("tuple_pattern"),
            tuple_type: id("tuple_type"),
            tuple_type_item: id("tuple_type_item"),
            type_annotation: id("type_annotation"),
            type_arguments: id("type_arguments"),
            type_constraints: id("type_constraints"),
            type_identifier: id("type_identifier"),
            type_modifiers: id("type_modifiers"),
            type_pack_expansion: opt_id("type_pack_expansion"),
            type_parameter: id("type_parameter"),
            type_parameter_pack: opt_id("type_parameter_pack"),
            type_parameters: id("type_parameters"),
            typealias_declaration: id("typealias_declaration"),
            unsafe_expression: opt_id("unsafe_expression"),
            user_type: id("user_type"),
            value_argument: id("value_argument"),
            value_argument_label: id("value_argument_label"),
            value_arguments: id("value_arguments"),
            value_binding_pattern: id("value_binding_pattern"),
            visibility_modifier: id("visibility_modifier"),
            while_statement: id("while_statement"),
            tok_lbracket: tok("["),
            tok_ellipsis: tok("..."),
            tok_async: tok("async"),
            tok_eq: tok("="),
            tok_dot: tok("."),
            tok_question: tok("?"),
            tok_colon: tok(":"),
            tok_struct: tok("struct"),
            tok_class: tok("class"),
            tok_enum: tok("enum"),
            tok_protocol: tok("protocol"),
            tok_func: tok("func"),
            tok_var: tok("var"),
            tok_let: tok("let"),
            tok_typealias: tok("typealias"),
        }
    }

    /// Returns `true` if `kind_id` is a Tree-sitter Swift type node kind.
    #[must_use]
    pub(crate) const fn is_type_kind(&self, kind_id: u16) -> bool {
        kind_id == self.user_type
            || kind_id == self.optional_type
            || kind_id == self.array_type
            || kind_id == self.dictionary_type
            || kind_id == self.function_type
            || kind_id == self.tuple_type
            || kind_id == self.opaque_type
            || kind_id == self.existential_type
            || kind_id == self.metatype
            || kind_id == self.protocol_composition_type
            || kind_id == self.type_annotation
            || kind_id == self.suppressed_constraint
            || kind_id == self.bracket_qualified_type
            || kind_id == self.type_pack_expansion
            || kind_id == self.type_parameter_pack
    }

    /// Returns `true` if `kind_id` is an import declaration kind keyword token
    /// (`struct`, `class`, `enum`, `protocol`, `func`, `var`, `let`, `typealias`).
    #[must_use]
    pub(crate) const fn is_import_kind_keyword(&self, kind_id: u16) -> bool {
        kind_id == self.tok_struct
            || kind_id == self.tok_class
            || kind_id == self.tok_enum
            || kind_id == self.tok_protocol
            || kind_id == self.tok_func
            || kind_id == self.tok_var
            || kind_id == self.tok_let
            || kind_id == self.tok_typealias
    }

    /// Returns `true` if `kind_id` is a Swift literal or `nil` expression.
    #[must_use]
    pub(crate) const fn is_literal_or_nil(&self, kind_id: u16) -> bool {
        kind_id == self.integer_literal
            || kind_id == self.hex_literal
            || kind_id == self.oct_literal
            || kind_id == self.bin_literal
            || kind_id == self.real_literal
            || kind_id == self.boolean_literal
            || kind_id == self.line_string_literal
            || kind_id == self.multi_line_string_literal
            || kind_id == self.raw_string_literal
            || kind_id == self.nil_kw
            || kind_id == self.array_literal
            || kind_id == self.dictionary_literal
    }

    /// Returns the standard library type of a literal node kind, if any.
    #[must_use]
    pub(crate) const fn literal_type(&self, kind_id: u16) -> Option<&'static str> {
        if kind_id == self.line_string_literal
            || kind_id == self.multi_line_string_literal
            || kind_id == self.raw_string_literal
        {
            Some("String")
        } else if kind_id == self.integer_literal
            || kind_id == self.hex_literal
            || kind_id == self.oct_literal
            || kind_id == self.bin_literal
        {
            Some("Int")
        } else if kind_id == self.real_literal {
            Some("Double")
        } else if kind_id == self.boolean_literal {
            Some("Bool")
        } else {
            None
        }
    }

    /// Returns `true` if `kind_id` is a leaf/comment/literal/label node pruned during body walks.
    #[must_use]
    pub(crate) const fn is_walk_leaf(&self, kind_id: u16) -> bool {
        kind_id == self.comment
            || kind_id == self.multiline_comment
            || kind_id == self.integer_literal
            || kind_id == self.hex_literal
            || kind_id == self.oct_literal
            || kind_id == self.bin_literal
            || kind_id == self.real_literal
            || kind_id == self.boolean_literal
            || kind_id == self.nil_kw
            || kind_id == self.self_expression
            || kind_id == self.super_expression
            || kind_id == self.line_str_text
            || kind_id == self.multi_line_str_text
            || kind_id == self.raw_str_part
            || kind_id == self.str_escaped_char
            || kind_id == self.type_identifier
            || kind_id == self.value_argument_label
            || kind_id == self.navigation_suffix
            || kind_id == self.modifiers
            || kind_id == self.visibility_modifier
            || kind_id == self.property_modifier
            || kind_id == self.inheritance_modifier
            || kind_id == self.ownership_modifier
            || kind_id == self.class_declaration
            || kind_id == self.protocol_declaration
    }
}

/// Returns the lazily initialized [`SwiftKindIds`] table.
#[must_use]
pub(crate) fn kinds() -> &'static SwiftKindIds {
    static KINDS: OnceLock<SwiftKindIds> = OnceLock::new();
    KINDS.get_or_init(SwiftKindIds::init)
}

/// Cached numeric `tree-sitter-swift` field IDs for fast traversal.
#[derive(Debug, Clone, Copy)]
pub(crate) struct SwiftFieldIds {
    /// Cached `body` field ID.
    pub(crate) body: u16,
    /// Cached `bound_identifier` field ID.
    pub(crate) bound_identifier: u16,
    /// Cached `collection` field ID.
    pub(crate) collection: u16,
    /// Cached `computed_value` field ID.
    pub(crate) computed_value: u16,
    /// Cached `condition` field ID.
    pub(crate) condition: u16,
    /// Cached `constrained_type` field ID.
    pub(crate) constrained_type: u16,
    /// Cached `constructed_type` field ID.
    pub(crate) constructed_type: u16,
    /// Cached `data_contents` field ID.
    pub(crate) data_contents: u16,
    /// Cached `declaration_kind` field ID.
    pub(crate) declaration_kind: u16,
    /// Cached `default_value` field ID.
    pub(crate) default_value: u16,
    /// Cached `element` field ID.
    pub(crate) element: u16,
    /// Cached `error` field ID.
    pub(crate) error: u16,
    /// Cached `expr` field ID.
    pub(crate) expr: u16,
    /// Cached `external_name` field ID.
    pub(crate) external_name: u16,
    /// Cached `if_false` field ID.
    pub(crate) if_false: u16,
    /// Cached `if_true` field ID.
    pub(crate) if_true: u16,
    /// Cached `inherits_from` field ID.
    pub(crate) inherits_from: u16,
    /// Cached `item` field ID.
    pub(crate) item: u16,
    /// Cached `key` field ID.
    pub(crate) key: u16,
    /// Cached `lhs` field ID.
    pub(crate) lhs: u16,
    /// Cached `name` field ID.
    pub(crate) name: u16,
    /// Cached `op` field ID.
    pub(crate) op: u16,
    /// Cached `params` field ID.
    pub(crate) params: u16,
    /// Cached `reference_specifier` field ID.
    pub(crate) reference_specifier: u16,
    /// Cached `result` field ID.
    pub(crate) result: u16,
    /// Cached `return_type` field ID.
    pub(crate) return_type: u16,
    /// Cached `rhs` field ID.
    pub(crate) rhs: u16,
    /// Cached `suffix` field ID.
    pub(crate) suffix: u16,
    /// Cached `target` field ID.
    pub(crate) target: u16,
    /// Cached `type` field ID.
    pub(crate) type_: u16,
    /// Cached `value` field ID.
    pub(crate) value: u16,
    /// Cached `wrapped` field ID.
    pub(crate) wrapped: u16,
}

impl SwiftFieldIds {
    /// Resolves every grammar field ID against `tree-sitter-swift`.
    fn init() -> Self {
        let lang = language();
        let field = |name: &str| lang.field_id_for_name(name).map_or(0, NonZeroU16::get);
        Self {
            body: field("body"),
            bound_identifier: field("bound_identifier"),
            collection: field("collection"),
            computed_value: field("computed_value"),
            condition: field("condition"),
            constrained_type: field("constrained_type"),
            constructed_type: field("constructed_type"),
            data_contents: field("data_contents"),
            declaration_kind: field("declaration_kind"),
            default_value: field("default_value"),
            element: field("element"),
            error: field("error"),
            expr: field("expr"),
            external_name: field("external_name"),
            if_false: field("if_false"),
            if_true: field("if_true"),
            inherits_from: field("inherits_from"),
            item: field("item"),
            key: field("key"),
            lhs: field("lhs"),
            name: field("name"),
            op: field("op"),
            params: field("params"),
            reference_specifier: field("reference_specifier"),
            result: field("result"),
            return_type: field("return_type"),
            rhs: field("rhs"),
            suffix: field("suffix"),
            target: field("target"),
            type_: field("type"),
            value: field("value"),
            wrapped: field("wrapped"),
        }
    }
}

/// Returns the lazily initialized [`SwiftFieldIds`] table.
#[must_use]
pub(crate) fn fields() -> &'static SwiftFieldIds {
    static FIELDS: OnceLock<SwiftFieldIds> = OnceLock::new();
    FIELDS.get_or_init(SwiftFieldIds::init)
}

#[cfg(test)]
mod tests {
    use core::num::NonZeroU16;

    use super::{fields, kinds, parse_with};
    use crate::language;

    fn assert_nonzero(label: &str, ids: &[(&str, u16)]) {
        let zeros: Vec<&str> = ids
            .iter()
            .filter_map(|&(name, id)| (id == 0).then_some(name))
            .collect();
        assert!(
            zeros.is_empty(),
            "tree-sitter-swift returned 0 for {label}: {zeros:?}"
        );
    }

    #[test]
    fn all_cached_kind_ids_part1_are_nonzero() {
        let ks = kinds();
        assert_nonzero(
            "kind_ids (1)",
            &[
                ("additive_expression", ks.additive_expression),
                ("array_literal", ks.array_literal),
                ("array_type", ks.array_type),
                ("as_expression", ks.as_expression),
                ("assignment", ks.assignment),
                ("associatedtype_declaration", ks.associatedtype_declaration),
                ("attribute", ks.attribute),
                ("await_expression", ks.await_expression),
                ("bin_literal", ks.bin_literal),
                ("bitwise_operation", ks.bitwise_operation),
                ("boolean_literal", ks.boolean_literal),
                ("call_expression", ks.call_expression),
                ("call_suffix", ks.call_suffix),
                ("capture_list", ks.capture_list),
                ("capture_list_item", ks.capture_list_item),
                ("catch_block", ks.catch_block),
                ("catch_keyword", ks.catch_keyword),
                ("class_declaration", ks.class_declaration),
                ("comment", ks.comment),
                ("comparison_expression", ks.comparison_expression),
                ("computed_getter", ks.computed_getter),
                ("computed_property", ks.computed_property),
                ("conjunction_expression", ks.conjunction_expression),
                ("constructor_expression", ks.constructor_expression),
                ("constructor_suffix", ks.constructor_suffix),
                ("control_transfer_statement", ks.control_transfer_statement),
                ("deinit_declaration", ks.deinit_declaration),
                ("dictionary_literal", ks.dictionary_literal),
                ("dictionary_type", ks.dictionary_type),
                ("disjunction_expression", ks.disjunction_expression),
                ("enum_entry", ks.enum_entry),
                ("equality_constraint", ks.equality_constraint),
                ("equality_expression", ks.equality_expression),
                ("existential_type", ks.existential_type),
                ("for_statement", ks.for_statement),
                ("fully_open_range", ks.fully_open_range),
                ("function_body", ks.function_body),
                ("function_declaration", ks.function_declaration),
                ("function_type", ks.function_type),
                ("guard_statement", ks.guard_statement),
                ("hex_literal", ks.hex_literal),
                ("identifier", ks.identifier),
                ("if_statement", ks.if_statement),
                ("import_declaration", ks.import_declaration),
                ("infix_expression", ks.infix_expression),
                ("inheritance_constraint", ks.inheritance_constraint),
                ("inheritance_modifier", ks.inheritance_modifier),
                ("inheritance_specifier", ks.inheritance_specifier),
                ("init_declaration", ks.init_declaration),
                ("integer_literal", ks.integer_literal),
                ("interpolated_expression", ks.interpolated_expression),
                ("key_path_expression", ks.key_path_expression),
                ("lambda_function_type", ks.lambda_function_type),
                (
                    "lambda_function_type_parameters",
                    ks.lambda_function_type_parameters,
                ),
                ("lambda_literal", ks.lambda_literal),
                ("lambda_parameter", ks.lambda_parameter),
                ("line_str_text", ks.line_str_text),
                ("line_string_literal", ks.line_string_literal),
            ],
        );
    }

    #[test]
    fn all_cached_kind_ids_part2_are_nonzero() {
        let ks = kinds();
        assert_nonzero(
            "kind_ids (2)",
            &[
                ("metatype", ks.metatype),
                ("modifiers", ks.modifiers),
                ("multi_line_str_text", ks.multi_line_str_text),
                ("multi_line_string_literal", ks.multi_line_string_literal),
                ("multiline_comment", ks.multiline_comment),
                ("multiplicative_expression", ks.multiplicative_expression),
                ("navigation_expression", ks.navigation_expression),
                ("navigation_suffix", ks.navigation_suffix),
                ("nil", ks.nil_kw),
                ("nil_coalescing_expression", ks.nil_coalescing_expression),
                ("oct_literal", ks.oct_literal),
                ("opaque_type", ks.opaque_type),
                ("open_end_range_expression", ks.open_end_range_expression),
                (
                    "open_start_range_expression",
                    ks.open_start_range_expression,
                ),
                ("optional_type", ks.optional_type),
                ("ownership_modifier", ks.ownership_modifier),
                ("parameter", ks.parameter),
                ("pattern", ks.pattern),
                ("postfix_expression", ks.postfix_expression),
                ("prefix_expression", ks.prefix_expression),
                ("property_declaration", ks.property_declaration),
                ("property_modifier", ks.property_modifier),
                ("protocol_composition_type", ks.protocol_composition_type),
                ("protocol_declaration", ks.protocol_declaration),
                (
                    "protocol_function_declaration",
                    ks.protocol_function_declaration,
                ),
                (
                    "protocol_property_declaration",
                    ks.protocol_property_declaration,
                ),
                ("range_expression", ks.range_expression),
                ("raw_str_part", ks.raw_str_part),
                ("raw_string_literal", ks.raw_string_literal),
                ("real_literal", ks.real_literal),
                ("self_expression", ks.self_expression),
                ("simple_identifier", ks.simple_identifier),
                ("statements", ks.statements),
                ("str_escaped_char", ks.str_escaped_char),
                ("subscript_declaration", ks.subscript_declaration),
                ("super_expression", ks.super_expression),
                ("switch_entry", ks.switch_entry),
                ("switch_pattern", ks.switch_pattern),
                ("switch_statement", ks.switch_statement),
                ("ternary_expression", ks.ternary_expression),
                ("try_expression", ks.try_expression),
                ("tuple_expression", ks.tuple_expression),
                ("tuple_type", ks.tuple_type),
                ("tuple_type_item", ks.tuple_type_item),
                ("type_annotation", ks.type_annotation),
                ("type_arguments", ks.type_arguments),
                ("type_constraints", ks.type_constraints),
                ("type_identifier", ks.type_identifier),
                ("type_modifiers", ks.type_modifiers),
                ("type_parameter", ks.type_parameter),
                ("type_parameters", ks.type_parameters),
                ("typealias_declaration", ks.typealias_declaration),
                ("user_type", ks.user_type),
                ("value_argument", ks.value_argument),
                ("value_argument_label", ks.value_argument_label),
                ("value_arguments", ks.value_arguments),
                ("value_binding_pattern", ks.value_binding_pattern),
                ("visibility_modifier", ks.visibility_modifier),
                ("while_statement", ks.while_statement),
                ("[", ks.tok_lbracket),
                ("...", ks.tok_ellipsis),
                ("async", ks.tok_async),
                ("=", ks.tok_eq),
                (".", ks.tok_dot),
                ("?", ks.tok_question),
                (":", ks.tok_colon),
                ("struct", ks.tok_struct),
                ("class", ks.tok_class),
                ("enum", ks.tok_enum),
                ("protocol", ks.tok_protocol),
                ("func", ks.tok_func),
                ("var", ks.tok_var),
                ("let", ks.tok_let),
                ("typealias", ks.tok_typealias),
            ],
        );
    }

    #[test]
    fn all_cached_field_ids_are_nonzero() {
        let fs = fields();
        assert_nonzero(
            "field_ids",
            &[
                ("body", fs.body),
                ("bound_identifier", fs.bound_identifier),
                ("collection", fs.collection),
                ("computed_value", fs.computed_value),
                ("condition", fs.condition),
                ("constrained_type", fs.constrained_type),
                ("constructed_type", fs.constructed_type),
                ("data_contents", fs.data_contents),
                ("declaration_kind", fs.declaration_kind),
                ("default_value", fs.default_value),
                ("element", fs.element),
                ("error", fs.error),
                ("expr", fs.expr),
                ("external_name", fs.external_name),
                ("if_false", fs.if_false),
                ("if_true", fs.if_true),
                ("inherits_from", fs.inherits_from),
                ("item", fs.item),
                ("key", fs.key),
                ("lhs", fs.lhs),
                ("name", fs.name),
                ("op", fs.op),
                ("params", fs.params),
                ("reference_specifier", fs.reference_specifier),
                ("result", fs.result),
                ("return_type", fs.return_type),
                ("rhs", fs.rhs),
                ("suffix", fs.suffix),
                ("target", fs.target),
                ("type", fs.type_),
                ("value", fs.value),
                ("wrapped", fs.wrapped),
            ],
        );
    }

    type Snapshot = (u16, u16, usize, usize, u32, u32, bool, bool, bool, usize);

    fn collect_ts(source: &str) -> Vec<Snapshot> {
        let mut parser = tree_sitter::Parser::new();
        let Ok(()) = parser.set_language(&language()) else {
            return Vec::new();
        };
        let Some(tree) = parser.parse(source, None) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        let mut cursor = tree.walk();
        loop {
            let node = cursor.node();
            out.push((
                node.kind_id(),
                cursor.field_id().map_or(0, NonZeroU16::get),
                node.start_byte(),
                node.end_byte(),
                u32::try_from(node.start_position().row)
                    .unwrap_or(u32::MAX)
                    .saturating_add(1),
                u32::try_from(node.end_position().row)
                    .unwrap_or(u32::MAX)
                    .saturating_add(1),
                node.is_named(),
                node.is_error(),
                node.has_error(),
                node.named_child_count(),
            ));
            if cursor.goto_first_child() {
                continue;
            }
            while !cursor.goto_next_sibling() {
                if !cursor.goto_parent() {
                    return out;
                }
            }
        }
    }

    fn collect_seated(source: &str) -> (bool, Vec<Snapshot>) {
        let Ok(result) = parse_with(source, |tree| {
            let mut out = Vec::new();
            let mut cursor = tree.root_node().walk();
            loop {
                let node = cursor.node();
                out.push((
                    node.kind_id(),
                    cursor.field_id().map_or(0, NonZeroU16::get),
                    node.start_byte(),
                    node.end_byte(),
                    node.start_line(),
                    node.end_line(),
                    node.is_named(),
                    node.is_error(),
                    node.has_error(),
                    node.named_child_count(),
                ));
                if cursor.goto_first_child() {
                    continue;
                }
                while !cursor.goto_next_sibling() {
                    if !cursor.goto_parent() {
                        return (tree.used_fallback(), out);
                    }
                }
            }
        }) else {
            return (false, Vec::new());
        };
        result
    }

    #[test]
    fn seated_tree_matches_tree_sitter_node_for_node_and_handles_syntax_errors() {
        let valid_swift = "
import Foundation

/// Sample Swift struct with generics, closures, and control flow.
public struct Sample<T: Comparable> {
    private let items: [T]

    public init(items: [T]) {
        self.items = items
    }

    public func countMatching(limit: T) -> Int {
        var total = 0
        for item in items where item < limit {
            total += 1
        }
        return total
    }
}
";
        let (used_fallback, seated_nodes) = collect_seated(valid_swift);
        assert!(
            !used_fallback,
            "valid Swift should use fast seated-tree path"
        );
        assert_eq!(seated_nodes, collect_ts(valid_swift));

        let broken_swift = "struct Broken { func f( { let x = ; } }";
        let (used_fallback_err, seated_err_nodes) = collect_seated(broken_swift);
        assert!(
            !used_fallback_err,
            "syntax-error Swift should recover natively in seated-tree"
        );
        assert_eq!(seated_err_nodes, collect_ts(broken_swift));
        assert!(
            seated_err_nodes.first().is_some_and(|root| root.8),
            "root should report has_error() == true on broken Swift"
        );
    }
}
