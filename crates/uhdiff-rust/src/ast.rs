//! Direct `seated-tree` node, reusable cursor, and cached integer `kind_id` / `field_id`
//! helpers for fast Rust AST traversal without per-node UTF-8 conversion or cursor allocation.

#![expect(
    clippy::field_scoped_visibility_modifiers,
    reason = "crate-private cached tree-sitter kind IDs shared across extractor modules"
)]

use core::cell::RefCell;
use core::num::NonZeroU16;
use std::sync::OnceLock;

pub(crate) use seated_tree::SeatedCursor as TreeCursor;
use seated_tree::{ParseError as SeatedParseError, SeatedNode, SeatedParser, SeatedTree};
use uhdiff_hir::parse::treesitter::{ParseError, Span};

use crate::language;

thread_local! {
    /// Per-thread pool of reusable `seated-tree` parsers configured for Rust.
    ///
    /// Pooling parsers allows nested [`parse_with`] calls (such as `macro_rules!` and macro
    /// token-tree re-parses while walking an outer [`SeatedTree`]) without double-borrowing
    /// `RefCell`, while still reusing all internal arena buffers across calls.
    static RUST_PARSERS: RefCell<Vec<SeatedParser>> = const { RefCell::new(Vec::new()) };
}

/// RAII guard that returns a checked-out [`SeatedParser`] to [`RUST_PARSERS`] on drop.
struct ParserGuard(Option<SeatedParser>);

impl Drop for ParserGuard {
    fn drop(&mut self) {
        if let Some(parser) = self.0.take() {
            let _returned = RUST_PARSERS.try_with(|cell| {
                if let Ok(mut pool) = cell.try_borrow_mut() {
                    pool.push(parser);
                }
            });
        }
    }
}

/// Parses Rust source text into a [`SeatedTree`] using a pooled thread-local [`SeatedParser`]
/// and passes it to `visit`, reusing all internal arena buffers across calls and supporting
/// nested re-parses.
///
/// # Errors
///
/// Returns [`ParseError::LanguageVersionMismatch`] if the grammar ABI is incompatible, or
/// [`ParseError::ParseFailed`] if parsing fails.
pub(crate) fn parse_with<R>(
    source: &str,
    visit: impl FnOnce(&SeatedTree<'_>) -> R,
) -> Result<R, ParseError> {
    let existing = RUST_PARSERS.with(|cell| cell.borrow_mut().pop());
    let parser = match existing {
        Some(parser) => parser,
        None => SeatedParser::new(&language()).map_err(|err| match err {
            SeatedParseError::LanguageVersionMismatch => ParseError::LanguageVersionMismatch,
            SeatedParseError::ParseFailed => ParseError::ParseFailed,
        })?,
    };
    let mut guard = ParserGuard(Some(parser));
    guard
        .0
        .as_mut()
        .ok_or(ParseError::ParseFailed)?
        .parse_with(source, visit)
        .map_err(|_err| ParseError::ParseFailed)
}

/// Borrowed `seated-tree` node with integer `kind_id()` / `child_by_field_id()` access and
/// cursor helpers.
#[derive(Debug, Clone, Copy)]
pub(crate) struct AstNode<'tree>(SeatedNode<'tree>);

impl<'tree> AstNode<'tree> {
    /// Wraps a raw [`SeatedNode`].
    #[must_use]
    pub(crate) const fn new(node: SeatedNode<'tree>) -> Self {
        Self(node)
    }

    /// Returns the grammar's numeric symbol ID for this node (avoids `from_utf8`).
    #[must_use]
    pub(crate) fn kind_id(self) -> u16 {
        self.0.kind_id()
    }

    /// Creates a [`TreeCursor`] rooted at this node.
    #[must_use]
    pub(crate) fn walk(self) -> TreeCursor<'tree> {
        self.0.walk()
    }

    /// Returns the child associated with the given cached grammar field ID (avoids `strncmp`).
    #[must_use]
    pub(crate) fn child_by_field_id(self, field_id: u16) -> Option<Self> {
        self.0.child_by_field_id(field_id).map(Self)
    }

    /// Returns `true` if this node is a syntax error node.
    #[inline]
    pub(crate) fn is_error(self) -> bool {
        self.0.is_error()
    }

    /// Returns `true` if this node or any descendant contains a syntax error.
    #[must_use]
    pub(crate) fn has_error(self) -> bool {
        self.0.has_error()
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

    /// Iterates the named children of this node in order.
    pub(crate) fn named_children(self) -> impl Iterator<Item = Self> {
        self.0.named_children().map(Self)
    }

    /// Returns the 0-based start byte offset of this node.
    #[must_use]
    pub(crate) fn start_byte(self) -> u32 {
        u32::try_from(self.0.start_byte()).unwrap_or(u32::MAX)
    }

    /// Returns the 0-based end byte offset of this node.
    #[must_use]
    pub(crate) fn end_byte(self) -> u32 {
        u32::try_from(self.0.end_byte()).unwrap_or(u32::MAX)
    }

    /// Returns the node this one is a child of, if any.
    #[must_use]
    pub(crate) fn parent(self) -> Option<Self> {
        self.0.parent().map(Self)
    }

    /// Returns the 1-based line and 0-based byte [`Span`] of this node.
    #[must_use]
    pub(crate) fn span(self) -> Span {
        Span::new(
            self.0.start_line(),
            self.0.end_line(),
            u32::try_from(self.0.start_byte()).unwrap_or(u32::MAX),
            u32::try_from(self.0.end_byte()).unwrap_or(u32::MAX),
        )
    }

    /// Returns the source slice covered by this node, or `""` if out of bounds.
    #[must_use]
    pub(crate) fn text(self, source: &str) -> &str {
        source
            .get(self.0.start_byte()..self.0.end_byte())
            .unwrap_or("")
    }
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

/// Extracts `(field_a, field_b, field_c)` from `node` in a single [`TreeCursor`] pass.
#[must_use]
pub(crate) fn three_fields(
    node: AstNode<'_>,
    field_a: u16,
    field_b: u16,
    field_c: u16,
) -> (
    Option<AstNode<'_>>,
    Option<AstNode<'_>>,
    Option<AstNode<'_>>,
) {
    let mut first = None;
    let mut second = None;
    let mut third = None;
    let mut cursor = node.walk();
    if cursor.goto_first_child() {
        loop {
            let fid = cursor.field_id().map_or(0, NonZeroU16::get);
            if fid == field_a && first.is_none() {
                first = Some(AstNode(cursor.node()));
                if second.is_some() && third.is_some() {
                    break;
                }
            } else if fid == field_b && second.is_none() {
                second = Some(AstNode(cursor.node()));
                if first.is_some() && third.is_some() {
                    break;
                }
            } else if fid == field_c && third.is_none() {
                third = Some(AstNode(cursor.node()));
                if first.is_some() && second.is_some() {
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
    (first, second, third)
}

/// Extracts `(field_a, field_b, field_c, field_d)` from `node` in a single [`TreeCursor`] pass.
#[must_use]
pub(crate) fn four_fields(
    node: AstNode<'_>,
    field_a: u16,
    field_b: u16,
    field_c: u16,
    field_d: u16,
) -> (
    Option<AstNode<'_>>,
    Option<AstNode<'_>>,
    Option<AstNode<'_>>,
    Option<AstNode<'_>>,
) {
    let mut first = None;
    let mut second = None;
    let mut third = None;
    let mut fourth = None;
    let mut cursor = node.walk();
    if cursor.goto_first_child() {
        loop {
            let fid = cursor.field_id().map_or(0, NonZeroU16::get);
            if fid == field_a && first.is_none() {
                first = Some(AstNode(cursor.node()));
                if second.is_some() && third.is_some() && fourth.is_some() {
                    break;
                }
            } else if fid == field_b && second.is_none() {
                second = Some(AstNode(cursor.node()));
                if first.is_some() && third.is_some() && fourth.is_some() {
                    break;
                }
            } else if fid == field_c && third.is_none() {
                third = Some(AstNode(cursor.node()));
                if first.is_some() && second.is_some() && fourth.is_some() {
                    break;
                }
            } else if fid == field_d && fourth.is_none() {
                fourth = Some(AstNode(cursor.node()));
                if first.is_some() && second.is_some() && third.is_some() {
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
    (first, second, third, fourth)
}

/// Cached numeric `tree-sitter-rust` symbol IDs for hot-loop dispatch without `from_utf8`.
#[derive(Debug, Clone)]
pub(crate) struct RustKindIds {
    /// Cached `abstract_type` kind ID.
    pub(crate) abstract_type: u16,
    /// Cached `arguments` kind ID.
    pub(crate) arguments: u16,
    /// Cached `array_type` kind ID.
    pub(crate) array_type: u16,
    /// Cached `assignment_expression` kind ID.
    pub(crate) assignment_expression: u16,
    /// Cached `associated_type` kind ID.
    pub(crate) associated_type: u16,
    /// Cached `attribute_item` kind ID.
    pub(crate) attribute_item: u16,
    /// Cached `await_expression` kind ID.
    pub(crate) await_expression: u16,
    /// Cached `block` kind ID.
    pub(crate) block: u16,
    /// Cached `block_comment` kind ID.
    pub(crate) block_comment: u16,
    /// Cached `boolean_literal` kind ID.
    pub(crate) boolean_literal: u16,
    /// Cached `bounded_type` kind ID.
    pub(crate) bounded_type: u16,
    /// Cached `bracketed_type` kind ID.
    pub(crate) bracketed_type: u16,
    /// Cached `call_expression` kind ID.
    pub(crate) call_expression: u16,
    /// Cached `captured_pattern` kind ID.
    pub(crate) captured_pattern: u16,
    /// Cached `char_literal` kind ID.
    pub(crate) char_literal: u16,
    /// Cached `closure_expression` kind ID.
    pub(crate) closure_expression: u16,
    /// Cached `closure_parameters` kind ID.
    pub(crate) closure_parameters: u16,
    /// Cached `const_item` kind ID.
    pub(crate) const_item: u16,
    /// Cached `constrained_type_parameter` kind ID.
    pub(crate) constrained_type_parameter: u16,
    /// Cached `crate_kw` kind ID.
    pub(crate) crate_kw: u16,
    /// Cached `declaration_list` kind ID.
    pub(crate) declaration_list: u16,
    /// Cached `dynamic_type` kind ID.
    pub(crate) dynamic_type: u16,
    /// Cached `enum_item` kind ID.
    pub(crate) enum_item: u16,
    /// Cached `enum_variant` kind ID.
    pub(crate) enum_variant: u16,
    /// Cached `expression_statement` kind ID.
    pub(crate) expression_statement: u16,
    /// Cached `extern_crate_declaration` kind ID.
    pub(crate) extern_crate_declaration: u16,
    /// Cached `extern_modifier` kind ID.
    pub(crate) extern_modifier: u16,
    /// Cached `field_declaration` kind ID.
    pub(crate) field_declaration: u16,
    /// Cached `field_expression` kind ID.
    pub(crate) field_expression: u16,
    /// Cached `field_identifier` kind ID.
    pub(crate) field_identifier: u16,
    /// Cached `base_field_initializer` kind ID.
    pub(crate) base_field_initializer: u16,
    /// Cached `field_initializer` kind ID.
    pub(crate) field_initializer: u16,
    /// Cached `field_pattern` kind ID.
    pub(crate) field_pattern: u16,
    /// Cached `float_literal` kind ID.
    pub(crate) float_literal: u16,
    /// Cached `for_expression` kind ID.
    pub(crate) for_expression: u16,
    /// Cached `foreign_mod_item` kind ID.
    pub(crate) foreign_mod_item: u16,
    /// Cached `function_item` kind ID.
    pub(crate) function_item: u16,
    /// Cached `function_signature_item` kind ID.
    pub(crate) function_signature_item: u16,
    /// Cached `function_type` kind ID.
    pub(crate) function_type: u16,
    /// Cached `generic_function` kind ID.
    pub(crate) generic_function: u16,
    /// Cached `generic_type` kind ID.
    pub(crate) generic_type: u16,
    /// Cached `higher_ranked_trait_bound` kind ID.
    pub(crate) higher_ranked_trait_bound: u16,
    /// Cached `identifier` kind ID.
    pub(crate) identifier: u16,
    /// Cached `if_expression` kind ID.
    pub(crate) if_expression: u16,
    /// Cached `impl_item` kind ID.
    pub(crate) impl_item: u16,
    /// Cached `binary_expression` kind ID.
    pub(crate) binary_expression: u16,
    /// Cached `index_expression` kind ID.
    pub(crate) index_expression: u16,
    /// Cached `compound_assignment_expr` kind ID.
    pub(crate) compound_assignment_expr: u16,
    /// Cached `inner_attribute_item` kind ID.
    pub(crate) inner_attribute_item: u16,
    /// Cached `integer_literal` kind ID.
    pub(crate) integer_literal: u16,
    /// Cached `let_chain` kind ID.
    pub(crate) let_chain: u16,
    /// Cached `let_condition` kind ID.
    pub(crate) let_condition: u16,
    /// Cached `let_declaration` kind ID.
    pub(crate) let_declaration: u16,
    /// Cached `lifetime` kind ID.
    pub(crate) lifetime: u16,
    /// Cached `line_comment` kind ID.
    pub(crate) line_comment: u16,
    /// Cached `macro_definition` kind ID.
    pub(crate) macro_definition: u16,
    /// Cached `macro_invocation` kind ID.
    pub(crate) macro_invocation: u16,
    /// Cached `macro_rule` kind ID.
    pub(crate) macro_rule: u16,
    /// Cached `match_arm` kind ID.
    pub(crate) match_arm: u16,
    /// Cached `match_expression` kind ID.
    pub(crate) match_expression: u16,
    /// Cached `match_pattern` kind ID.
    pub(crate) match_pattern: u16,
    /// Cached `mod_item` kind ID.
    pub(crate) mod_item: u16,
    /// Cached `mut_pattern` kind ID.
    pub(crate) mut_pattern: u16,
    /// Cached `mutable_specifier` kind ID.
    pub(crate) mutable_specifier: u16,
    /// Cached `or_pattern` kind ID.
    pub(crate) or_pattern: u16,
    /// Cached `parameter` kind ID.
    pub(crate) parameter: u16,
    /// Cached `parenthesized_expression` kind ID.
    pub(crate) parenthesized_expression: u16,
    /// Cached `pointer_type` kind ID.
    pub(crate) pointer_type: u16,
    /// Cached `primitive_type` kind ID.
    pub(crate) primitive_type: u16,
    /// Cached `qualified_type` kind ID.
    pub(crate) qualified_type: u16,
    /// Cached `range_expression` kind ID.
    pub(crate) range_expression: u16,
    /// Cached `raw_string_literal` kind ID.
    pub(crate) raw_string_literal: u16,
    /// Cached `ref_pattern` kind ID.
    pub(crate) ref_pattern: u16,
    /// Cached `reference_expression` kind ID.
    pub(crate) reference_expression: u16,
    /// Cached `reference_pattern` kind ID.
    pub(crate) reference_pattern: u16,
    /// Cached `reference_type` kind ID.
    pub(crate) reference_type: u16,
    /// Cached `remaining_field_pattern` kind ID.
    pub(crate) remaining_field_pattern: u16,
    /// Cached `removed_trait_bound` kind ID.
    pub(crate) removed_trait_bound: u16,
    /// Cached `scoped_identifier` kind ID.
    pub(crate) scoped_identifier: u16,
    /// Cached `scoped_type_identifier` kind ID.
    pub(crate) scoped_type_identifier: u16,
    /// Cached `scoped_use_list` kind ID.
    pub(crate) scoped_use_list: u16,
    /// Cached `self_kw` kind ID.
    pub(crate) self_kw: u16,
    /// Cached `self_parameter` kind ID.
    pub(crate) self_parameter: u16,
    /// Cached `shorthand_field_identifier` kind ID.
    pub(crate) shorthand_field_identifier: u16,
    /// Cached `slice_pattern` kind ID.
    pub(crate) slice_pattern: u16,
    /// Cached `static_item` kind ID.
    pub(crate) static_item: u16,
    /// Cached `string_literal` kind ID.
    pub(crate) string_literal: u16,
    /// Cached `array_expression` kind ID.
    pub(crate) array_expression: u16,
    /// Cached `struct_expression` kind ID.
    pub(crate) struct_expression: u16,
    /// Cached `struct_item` kind ID.
    pub(crate) struct_item: u16,
    /// Cached `struct_pattern` kind ID.
    pub(crate) struct_pattern: u16,
    /// Cached `super_kw` kind ID.
    pub(crate) super_kw: u16,
    /// Cached `token_tree` kind ID.
    pub(crate) token_tree: u16,
    /// Cached `trait_bounds` kind ID.
    pub(crate) trait_bounds: u16,
    /// Cached `trait_item` kind ID.
    pub(crate) trait_item: u16,
    /// Cached `try_expression` kind ID.
    pub(crate) try_expression: u16,
    /// Cached `tuple_expression` kind ID.
    pub(crate) tuple_expression: u16,
    /// Cached `tuple_pattern` kind ID.
    pub(crate) tuple_pattern: u16,
    /// Cached `tuple_struct_pattern` kind ID.
    pub(crate) tuple_struct_pattern: u16,
    /// Cached `tuple_type` kind ID.
    pub(crate) tuple_type: u16,
    /// Cached `type_arguments` kind ID.
    pub(crate) type_arguments: u16,
    /// Cached `type_binding` kind ID.
    pub(crate) type_binding: u16,
    /// Cached `type_cast_expression` kind ID.
    pub(crate) type_cast_expression: u16,
    /// Cached `type_identifier` kind ID.
    pub(crate) type_identifier: u16,
    /// Cached `type_item` kind ID.
    pub(crate) type_item: u16,
    /// Cached `type_parameter` kind ID.
    pub(crate) type_parameter: u16,
    /// Cached `type_parameters` kind ID.
    pub(crate) type_parameters: u16,
    /// Cached `unary_expression` kind ID.
    pub(crate) unary_expression: u16,
    /// Cached `union_item` kind ID.
    pub(crate) union_item: u16,
    /// Cached `unsafe_block` kind ID.
    pub(crate) unsafe_block: u16,
    /// Cached `use_as_clause` kind ID.
    pub(crate) use_as_clause: u16,
    /// Cached `use_declaration` kind ID.
    pub(crate) use_declaration: u16,
    /// Cached `use_list` kind ID.
    pub(crate) use_list: u16,
    /// Cached `use_wildcard` kind ID.
    pub(crate) use_wildcard: u16,
    /// Cached `visibility_modifier` kind ID.
    pub(crate) visibility_modifier: u16,
    /// Cached `where_clause` kind ID.
    pub(crate) where_clause: u16,
    /// Cached `while_expression` kind ID.
    pub(crate) while_expression: u16,
    /// Lookup table indexed by `kind_id`: `true` if the grammar node kind ends with
    /// `_statement` or `_item`.
    statement_or_item_kinds: Box<[bool]>,
    /// Lookup table indexed by `kind_id`: `true` if `BodyWalker::walk_cursor` can immediately
    /// return without descending into children (pure leaves, literals, comments, attributes,
    /// and skipped items).
    walk_skip_kinds: Box<[bool]>,
}

impl RustKindIds {
    /// Resolves every named node kind ID against `tree-sitter-rust`.
    #[expect(
        clippy::too_many_lines,
        reason = "flat table of cached tree-sitter-rust node kind IDs"
    )]
    fn init() -> Self {
        let lang = language();
        let id = |name: &str| lang.id_for_node_kind(name, true);
        let opt_id = |name: &str| {
            let raw = lang.id_for_node_kind(name, true);
            if raw == 0 { u16::MAX } else { raw }
        };
        let count = lang.node_kind_count();
        let mut statement_or_item_kinds = vec![false; count].into_boxed_slice();
        for (idx, slot) in statement_or_item_kinds.iter_mut().enumerate() {
            if let Ok(sym) = u16::try_from(idx)
                && let Some(kind_name) = lang.node_kind_for_id(sym)
            {
                *slot = kind_name.ends_with("_statement") || kind_name.ends_with("_item");
            }
        }
        let mut walk_skip_kinds = vec![false; count].into_boxed_slice();
        for skip_name in [
            "identifier",
            "field_identifier",
            "shorthand_field_identifier",
            "type_identifier",
            "primitive_type",
            "integer_literal",
            "float_literal",
            "char_literal",
            "boolean_literal",
            "string_literal",
            "raw_string_literal",
            "self",
            "super",
            "crate",
            "mutable_specifier",
            "lifetime",
            "visibility_modifier",
            "continue_expression",
            "line_comment",
            "block_comment",
            "attribute_item",
            "inner_attribute_item",
            "mod_item",
        ] {
            let sym = lang.id_for_node_kind(skip_name, true);
            if let Some(slot) = walk_skip_kinds.get_mut(usize::from(sym)) {
                *slot = true;
            }
        }
        Self {
            abstract_type: id("abstract_type"),
            arguments: id("arguments"),
            array_type: id("array_type"),
            assignment_expression: id("assignment_expression"),
            associated_type: id("associated_type"),
            attribute_item: id("attribute_item"),
            await_expression: id("await_expression"),
            block: id("block"),
            block_comment: id("block_comment"),
            boolean_literal: id("boolean_literal"),
            bounded_type: id("bounded_type"),
            bracketed_type: id("bracketed_type"),
            call_expression: id("call_expression"),
            captured_pattern: id("captured_pattern"),
            char_literal: id("char_literal"),
            closure_expression: id("closure_expression"),
            closure_parameters: id("closure_parameters"),
            const_item: id("const_item"),
            constrained_type_parameter: opt_id("constrained_type_parameter"),
            crate_kw: id("crate"),
            declaration_list: id("declaration_list"),
            dynamic_type: id("dynamic_type"),
            enum_item: id("enum_item"),
            enum_variant: id("enum_variant"),
            expression_statement: id("expression_statement"),
            extern_crate_declaration: id("extern_crate_declaration"),
            extern_modifier: id("extern_modifier"),
            field_declaration: id("field_declaration"),
            field_expression: id("field_expression"),
            field_identifier: id("field_identifier"),
            base_field_initializer: id("base_field_initializer"),
            field_initializer: id("field_initializer"),
            field_pattern: id("field_pattern"),
            float_literal: id("float_literal"),
            for_expression: id("for_expression"),
            foreign_mod_item: id("foreign_mod_item"),
            function_item: id("function_item"),
            function_signature_item: id("function_signature_item"),
            function_type: id("function_type"),
            generic_function: id("generic_function"),
            generic_type: id("generic_type"),
            higher_ranked_trait_bound: id("higher_ranked_trait_bound"),
            identifier: id("identifier"),
            if_expression: id("if_expression"),
            impl_item: id("impl_item"),
            binary_expression: id("binary_expression"),
            index_expression: id("index_expression"),
            compound_assignment_expr: id("compound_assignment_expr"),
            inner_attribute_item: id("inner_attribute_item"),
            integer_literal: id("integer_literal"),
            let_chain: id("let_chain"),
            let_condition: id("let_condition"),
            let_declaration: id("let_declaration"),
            lifetime: id("lifetime"),
            line_comment: id("line_comment"),
            macro_definition: id("macro_definition"),
            macro_invocation: id("macro_invocation"),
            macro_rule: id("macro_rule"),
            match_arm: id("match_arm"),
            match_expression: id("match_expression"),
            match_pattern: id("match_pattern"),
            mod_item: id("mod_item"),
            mut_pattern: id("mut_pattern"),
            mutable_specifier: id("mutable_specifier"),
            or_pattern: id("or_pattern"),
            parameter: id("parameter"),
            parenthesized_expression: id("parenthesized_expression"),
            pointer_type: id("pointer_type"),
            primitive_type: id("primitive_type"),
            qualified_type: id("qualified_type"),
            range_expression: id("range_expression"),
            raw_string_literal: id("raw_string_literal"),
            ref_pattern: id("ref_pattern"),
            reference_expression: id("reference_expression"),
            reference_pattern: id("reference_pattern"),
            reference_type: id("reference_type"),
            remaining_field_pattern: id("remaining_field_pattern"),
            removed_trait_bound: id("removed_trait_bound"),
            scoped_identifier: id("scoped_identifier"),
            scoped_type_identifier: id("scoped_type_identifier"),
            scoped_use_list: id("scoped_use_list"),
            self_kw: id("self"),
            self_parameter: id("self_parameter"),
            shorthand_field_identifier: id("shorthand_field_identifier"),
            slice_pattern: id("slice_pattern"),
            static_item: id("static_item"),
            string_literal: id("string_literal"),
            array_expression: id("array_expression"),
            struct_expression: id("struct_expression"),
            struct_item: id("struct_item"),
            struct_pattern: id("struct_pattern"),
            super_kw: id("super"),
            token_tree: id("token_tree"),
            trait_bounds: id("trait_bounds"),
            trait_item: id("trait_item"),
            try_expression: id("try_expression"),
            tuple_expression: id("tuple_expression"),
            tuple_pattern: id("tuple_pattern"),
            tuple_struct_pattern: id("tuple_struct_pattern"),
            tuple_type: id("tuple_type"),
            type_arguments: id("type_arguments"),
            type_binding: id("type_binding"),
            type_cast_expression: id("type_cast_expression"),
            type_identifier: id("type_identifier"),
            type_item: id("type_item"),
            type_parameter: id("type_parameter"),
            type_parameters: id("type_parameters"),
            unary_expression: id("unary_expression"),
            union_item: id("union_item"),
            unsafe_block: id("unsafe_block"),
            use_as_clause: id("use_as_clause"),
            use_declaration: id("use_declaration"),
            use_list: id("use_list"),
            use_wildcard: id("use_wildcard"),
            visibility_modifier: id("visibility_modifier"),
            where_clause: id("where_clause"),
            while_expression: id("while_expression"),
            statement_or_item_kinds,
            walk_skip_kinds,
        }
    }

    /// Returns `true` if `kind_id` is a Rust comment node (`line_comment` or `block_comment`).
    #[must_use]
    pub(crate) const fn is_comment(&self, kind_id: u16) -> bool {
        kind_id == self.line_comment || kind_id == self.block_comment
    }

    /// Returns `true` if `kind_id` is a Rust literal node.
    #[must_use]
    pub(crate) const fn is_literal(&self, kind_id: u16) -> bool {
        kind_id == self.string_literal
            || kind_id == self.raw_string_literal
            || kind_id == self.char_literal
            || kind_id == self.integer_literal
            || kind_id == self.float_literal
            || kind_id == self.boolean_literal
    }

    /// Returns `true` if the grammar node kind for `kind_id` ends with `_statement` or `_item`.
    #[must_use]
    pub(crate) fn is_statement_or_item(&self, kind_id: u16) -> bool {
        self.statement_or_item_kinds
            .get(usize::from(kind_id))
            .copied()
            .unwrap_or(false)
    }

    /// Returns `true` if `BodyWalker::walk_cursor` can immediately return on `kind_id` without
    /// inspecting children.
    #[must_use]
    pub(crate) fn is_walk_skip(&self, kind_id: u16) -> bool {
        self.walk_skip_kinds
            .get(usize::from(kind_id))
            .copied()
            .unwrap_or(false)
    }
}

/// Returns the lazily initialized [`RustKindIds`] table.
#[must_use]
pub(crate) fn kinds() -> &'static RustKindIds {
    static KINDS: OnceLock<RustKindIds> = OnceLock::new();
    KINDS.get_or_init(RustKindIds::init)
}

/// Cached numeric `tree-sitter-rust` field IDs for child lookup without `strncmp`.
#[derive(Debug, Clone, Copy)]
pub(crate) struct RustFieldIds {
    /// Cached `alias` field ID.
    pub(crate) alias: u16,
    /// Cached `alternative` field ID.
    pub(crate) alternative: u16,
    /// Cached `argument` field ID.
    pub(crate) argument: u16,
    /// Cached `arguments` field ID.
    pub(crate) arguments: u16,
    /// Cached `body` field ID.
    pub(crate) body: u16,
    /// Cached `bounds` field ID.
    pub(crate) bounds: u16,
    /// Cached `condition` field ID.
    pub(crate) condition: u16,
    /// Cached `consequence` field ID.
    pub(crate) consequence: u16,
    /// Cached `element` field ID.
    pub(crate) element: u16,
    /// Cached `field` field ID.
    pub(crate) field: u16,
    /// Cached `function` field ID.
    pub(crate) function: u16,
    /// Cached `left` field ID.
    pub(crate) left: u16,
    /// Cached `length` field ID.
    pub(crate) length: u16,
    /// Cached `list` field ID.
    pub(crate) list: u16,
    /// Cached `macro` field ID.
    pub(crate) macro_kw: u16,
    /// Cached `name` field ID.
    pub(crate) name: u16,
    /// Cached `parameters` field ID.
    pub(crate) parameters: u16,
    /// Cached `path` field ID.
    pub(crate) path: u16,
    /// Cached `pattern` field ID.
    pub(crate) pattern: u16,
    /// Cached `return_type` field ID.
    pub(crate) return_type: u16,
    /// Cached `right` field ID.
    pub(crate) right: u16,
    /// Cached `trait` field ID.
    pub(crate) trait_kw: u16,
    /// Cached `type` field ID.
    pub(crate) type_kw: u16,
    /// Cached `type_arguments` field ID.
    pub(crate) type_arguments: u16,
    /// Cached `type_parameters` field ID.
    pub(crate) type_parameters: u16,
    /// Cached `value` field ID.
    pub(crate) value: u16,
}

impl RustFieldIds {
    /// Resolves every grammar field ID against `tree-sitter-rust`.
    fn init() -> Self {
        let lang = language();
        let id = |name: &str| lang.field_id_for_name(name).map_or(0, NonZeroU16::get);
        Self {
            alias: id("alias"),
            alternative: id("alternative"),
            argument: id("argument"),
            arguments: id("arguments"),
            body: id("body"),
            bounds: id("bounds"),
            condition: id("condition"),
            consequence: id("consequence"),
            element: id("element"),
            field: id("field"),
            function: id("function"),
            left: id("left"),
            length: id("length"),
            list: id("list"),
            macro_kw: id("macro"),
            name: id("name"),
            parameters: id("parameters"),
            path: id("path"),
            pattern: id("pattern"),
            return_type: id("return_type"),
            right: id("right"),
            trait_kw: id("trait"),
            type_kw: id("type"),
            type_arguments: id("type_arguments"),
            type_parameters: id("type_parameters"),
            value: id("value"),
        }
    }
}

/// Returns the lazily initialized [`RustFieldIds`] table.
#[must_use]
pub(crate) fn field_ids() -> &'static RustFieldIds {
    static FIELDS: OnceLock<RustFieldIds> = OnceLock::new();
    FIELDS.get_or_init(RustFieldIds::init)
}

#[cfg(test)]
mod tests {
    use core::num::NonZeroU16;

    use super::{field_ids, kinds};

    #[test]
    fn all_cached_field_ids_are_nonzero() {
        let fs = field_ids();
        let ids = [
            ("alias", fs.alias),
            ("alternative", fs.alternative),
            ("argument", fs.argument),
            ("arguments", fs.arguments),
            ("body", fs.body),
            ("bounds", fs.bounds),
            ("condition", fs.condition),
            ("consequence", fs.consequence),
            ("element", fs.element),
            ("field", fs.field),
            ("function", fs.function),
            ("left", fs.left),
            ("length", fs.length),
            ("list", fs.list),
            ("macro", fs.macro_kw),
            ("name", fs.name),
            ("parameters", fs.parameters),
            ("path", fs.path),
            ("pattern", fs.pattern),
            ("return_type", fs.return_type),
            ("right", fs.right),
            ("trait", fs.trait_kw),
            ("type", fs.type_kw),
            ("type_arguments", fs.type_arguments),
            ("type_parameters", fs.type_parameters),
            ("value", fs.value),
        ];
        let zeros: Vec<&str> = ids
            .into_iter()
            .filter_map(|(name, id)| (id == 0).then_some(name))
            .collect();
        assert!(
            zeros.is_empty(),
            "tree-sitter-rust returned 0 for field_ids: {zeros:?}"
        );
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "flat table asserting every cached tree-sitter-rust kind ID is nonzero"
    )]
    fn all_cached_kind_ids_are_nonzero() {
        let ks = kinds();
        let ids = [
            ("abstract_type", ks.abstract_type),
            ("arguments", ks.arguments),
            ("array_type", ks.array_type),
            ("assignment_expression", ks.assignment_expression),
            ("associated_type", ks.associated_type),
            ("attribute_item", ks.attribute_item),
            ("await_expression", ks.await_expression),
            ("block", ks.block),
            ("block_comment", ks.block_comment),
            ("boolean_literal", ks.boolean_literal),
            ("bounded_type", ks.bounded_type),
            ("bracketed_type", ks.bracketed_type),
            ("call_expression", ks.call_expression),
            ("captured_pattern", ks.captured_pattern),
            ("char_literal", ks.char_literal),
            ("closure_expression", ks.closure_expression),
            ("closure_parameters", ks.closure_parameters),
            ("const_item", ks.const_item),
            ("crate", ks.crate_kw),
            ("declaration_list", ks.declaration_list),
            ("dynamic_type", ks.dynamic_type),
            ("enum_item", ks.enum_item),
            ("enum_variant", ks.enum_variant),
            ("expression_statement", ks.expression_statement),
            ("extern_crate_declaration", ks.extern_crate_declaration),
            ("extern_modifier", ks.extern_modifier),
            ("field_declaration", ks.field_declaration),
            ("field_expression", ks.field_expression),
            ("field_identifier", ks.field_identifier),
            ("base_field_initializer", ks.base_field_initializer),
            ("field_initializer", ks.field_initializer),
            ("field_pattern", ks.field_pattern),
            ("float_literal", ks.float_literal),
            ("for_expression", ks.for_expression),
            ("foreign_mod_item", ks.foreign_mod_item),
            ("function_item", ks.function_item),
            ("function_signature_item", ks.function_signature_item),
            ("function_type", ks.function_type),
            ("generic_function", ks.generic_function),
            ("generic_type", ks.generic_type),
            ("higher_ranked_trait_bound", ks.higher_ranked_trait_bound),
            ("identifier", ks.identifier),
            ("if_expression", ks.if_expression),
            ("impl_item", ks.impl_item),
            ("binary_expression", ks.binary_expression),
            ("index_expression", ks.index_expression),
            ("compound_assignment_expr", ks.compound_assignment_expr),
            ("inner_attribute_item", ks.inner_attribute_item),
            ("integer_literal", ks.integer_literal),
            ("let_chain", ks.let_chain),
            ("let_condition", ks.let_condition),
            ("let_declaration", ks.let_declaration),
            ("lifetime", ks.lifetime),
            ("line_comment", ks.line_comment),
            ("macro_definition", ks.macro_definition),
            ("macro_invocation", ks.macro_invocation),
            ("macro_rule", ks.macro_rule),
            ("match_arm", ks.match_arm),
            ("match_expression", ks.match_expression),
            ("match_pattern", ks.match_pattern),
            ("mod_item", ks.mod_item),
            ("mut_pattern", ks.mut_pattern),
            ("mutable_specifier", ks.mutable_specifier),
            ("or_pattern", ks.or_pattern),
            ("parameter", ks.parameter),
            ("parenthesized_expression", ks.parenthesized_expression),
            ("pointer_type", ks.pointer_type),
            ("primitive_type", ks.primitive_type),
            ("qualified_type", ks.qualified_type),
            ("range_expression", ks.range_expression),
            ("raw_string_literal", ks.raw_string_literal),
            ("ref_pattern", ks.ref_pattern),
            ("reference_expression", ks.reference_expression),
            ("reference_pattern", ks.reference_pattern),
            ("reference_type", ks.reference_type),
            ("remaining_field_pattern", ks.remaining_field_pattern),
            ("removed_trait_bound", ks.removed_trait_bound),
            ("scoped_identifier", ks.scoped_identifier),
            ("scoped_type_identifier", ks.scoped_type_identifier),
            ("scoped_use_list", ks.scoped_use_list),
            ("self", ks.self_kw),
            ("self_parameter", ks.self_parameter),
            ("shorthand_field_identifier", ks.shorthand_field_identifier),
            ("slice_pattern", ks.slice_pattern),
            ("static_item", ks.static_item),
            ("string_literal", ks.string_literal),
            ("array_expression", ks.array_expression),
            ("struct_expression", ks.struct_expression),
            ("struct_item", ks.struct_item),
            ("struct_pattern", ks.struct_pattern),
            ("super", ks.super_kw),
            ("token_tree", ks.token_tree),
            ("trait_bounds", ks.trait_bounds),
            ("trait_item", ks.trait_item),
            ("try_expression", ks.try_expression),
            ("tuple_expression", ks.tuple_expression),
            ("tuple_pattern", ks.tuple_pattern),
            ("tuple_struct_pattern", ks.tuple_struct_pattern),
            ("tuple_type", ks.tuple_type),
            ("type_arguments", ks.type_arguments),
            ("type_binding", ks.type_binding),
            ("type_cast_expression", ks.type_cast_expression),
            ("type_identifier", ks.type_identifier),
            ("type_item", ks.type_item),
            ("type_parameter", ks.type_parameter),
            ("type_parameters", ks.type_parameters),
            ("unary_expression", ks.unary_expression),
            ("union_item", ks.union_item),
            ("unsafe_block", ks.unsafe_block),
            ("use_as_clause", ks.use_as_clause),
            ("use_declaration", ks.use_declaration),
            ("use_list", ks.use_list),
            ("use_wildcard", ks.use_wildcard),
            ("visibility_modifier", ks.visibility_modifier),
            ("where_clause", ks.where_clause),
            ("while_expression", ks.while_expression),
        ];
        let zeros: Vec<&str> = ids
            .into_iter()
            .filter_map(|(name, id)| (id == 0).then_some(name))
            .collect();
        assert!(
            zeros.is_empty(),
            "tree-sitter-rust returned 0 for kind_ids: {zeros:?}"
        );
    }

    type Snapshot = (u16, u16, usize, usize, u32, u32, bool, bool, bool, usize);

    fn collect_ts(source: &str) -> Vec<Snapshot> {
        let mut parser = tree_sitter::Parser::new();
        let Ok(()) = parser.set_language(&crate::language()) else {
            return Vec::new();
        };
        let Some(tree) = parser.parse(source, None) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        let mut cursor = tree.root_node().walk();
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
        let Ok(result) = super::parse_with(source, |tree| {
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
        let valid_rust = r###"
use std::collections::BTreeMap;

/// Doc comment with /* nested /* block */ comment */.
pub struct Sample<T: Ord> {
    items: BTreeMap<String, T>,
}

macro_rules! count_all {
    ($x:expr) => { $x.len() };
}

impl<T: Ord> Sample<T> {
    pub fn label(&self) -> &'static str {
        r##"raw "string" #literal"##
    }

    pub fn count(&self) -> usize {
        count_all!(self.items)
    }
}
"###;
        let (used_fallback, seated_nodes) = collect_seated(valid_rust);
        assert!(
            !used_fallback,
            "valid Rust should use fast seated-tree path"
        );
        assert_eq!(seated_nodes, collect_ts(valid_rust));

        let broken_rust = "pub fn broken( { let x = ; }";
        let (used_fallback_err, seated_err_nodes) = collect_seated(broken_rust);
        assert!(
            !used_fallback_err,
            "syntax-error Rust should recover natively in seated-tree"
        );
        assert_eq!(seated_err_nodes, collect_ts(broken_rust));
        assert!(
            seated_err_nodes.first().is_some_and(|root| root.8),
            "root should report has_error() == true on broken Rust"
        );
    }

    #[test]
    fn nested_parse_with_calls_do_not_double_borrow() {
        let outer = "fn outer() { inner!(1 + 2); }";
        let inner = "fn __m() { __m(1 + 2); }";
        let counts = super::parse_with(outer, |outer_tree| {
            let outer_count = outer_tree.node_count();
            let inner_res = super::parse_with(inner, |inner_tree| {
                (!inner_tree.used_fallback(), inner_tree.node_count())
            });
            (outer_count, inner_res)
        });
        assert!(
            matches!(counts, Ok((outer_count, Ok((true, inner_count)))) if outer_count > 0 && inner_count > 0),
            "expected non-empty fast-path outer and inner seated trees, got {counts:?}"
        );
    }
}
