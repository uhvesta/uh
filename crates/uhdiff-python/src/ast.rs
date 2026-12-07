//! Direct `seated-tree` node, reusable cursor, and cached integer `kind_id` / `field_id`
//! helpers for fast Python AST traversal without per-node UTF-8 conversion, string field
//! lookups, or redundant position/span computation.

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
    /// Per-thread reusable `seated-tree` parser configured for Python.
    static PYTHON_PARSER: RefCell<Option<SeatedParser>> = const { RefCell::new(None) };
}

/// Parses Python source text into a [`SeatedTree`] using a thread-local [`SeatedParser`] and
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
    PYTHON_PARSER.with(|cell| {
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

/// Borrowed `seated-tree` node with integer `kind_id()` / `child_by_field_id()` access and cursor
/// helpers.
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

    /// Returns `true` if this node is a Tree-sitter `ERROR` node.
    #[must_use]
    pub(crate) fn is_error(self) -> bool {
        self.0.is_error()
    }

    /// Creates a [`TreeCursor`] rooted at this node.
    #[must_use]
    pub(crate) fn walk(self) -> TreeCursor<'tree> {
        self.0.walk()
    }

    /// Returns the child associated with the given cached grammar field ID.
    #[must_use]
    pub(crate) fn child_by_field_id(self, field_id: u16) -> Option<Self> {
        self.0.child_by_field_id(field_id).map(Self)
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

    /// Returns the 0-based start byte offset as a saturating `u32` (avoids line indexing).
    #[must_use]
    pub(crate) fn start_byte_u32(self) -> u32 {
        u32::try_from(self.0.start_byte()).unwrap_or(u32::MAX)
    }

    /// Returns `(1-based start_line, 0-based start_byte)` without computing end line.
    #[must_use]
    pub(crate) fn start_line_and_byte(self) -> (u32, u32) {
        (
            self.0.start_line(),
            u32::try_from(self.0.start_byte()).unwrap_or(u32::MAX),
        )
    }

    /// Returns `true` if `self` and `other` cover the exact same byte range.
    #[must_use]
    pub(crate) fn same_range(self, other: Self) -> bool {
        self.0.start_byte() == other.0.start_byte() && self.0.end_byte() == other.0.end_byte()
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

/// Collects all named children of `node` in a single [`TreeCursor`] pass.
#[must_use]
pub(crate) fn collect_named_children(node: AstNode<'_>) -> Vec<AstNode<'_>> {
    let mut out = Vec::with_capacity(node.named_child_count());
    for_each_named_child(node, |child| out.push(child));
    out
}

/// Collects all non-comment named children of `node` in a single [`TreeCursor`] pass.
#[must_use]
pub(crate) fn collect_non_comment_children(node: AstNode<'_>) -> Vec<AstNode<'_>> {
    let comment_kind = kinds().comment;
    let mut out = Vec::with_capacity(node.named_child_count());
    for_each_named_child(node, |child| {
        if child.kind_id() != comment_kind {
            out.push(child);
        }
    });
    out
}

/// Extracts `(then_branch, else_branch)` from a `conditional_expression` in one cursor pass.
#[must_use]
pub(crate) fn conditional_branches(node: AstNode<'_>) -> Option<(AstNode<'_>, AstNode<'_>)> {
    let comment_kind = kinds().comment;
    let mut first = None;
    let mut count = 0_usize;
    let mut cursor = node.walk();
    if cursor.goto_first_child() {
        loop {
            let child = cursor.node();
            if child.is_named() && child.kind_id() != comment_kind {
                if count == 0 {
                    first = Some(AstNode(child));
                } else if count == 2 {
                    return Some((first?, AstNode(child)));
                } else {
                    // Condition expression (index 1).
                }
                count = count.saturating_add(1);
            }
            if !cursor.goto_next_sibling() {
                break;
            }
        }
    }
    None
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

/// Fields extracted from a Python `function_definition` in a single cursor pass.
#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct DefParts<'tree> {
    /// Function `name` field.
    pub(crate) name: Option<AstNode<'tree>>,
    /// Function `parameters` field.
    pub(crate) parameters: Option<AstNode<'tree>>,
    /// Optional `return_type` field.
    pub(crate) return_type: Option<AstNode<'tree>>,
    /// Function `body` field.
    pub(crate) body: Option<AstNode<'tree>>,
}

/// Extracts `name`, `parameters`, `return_type`, and `body` from a `function_definition` in one
/// cursor pass.
#[must_use]
pub(crate) fn def_parts(node: AstNode<'_>) -> DefParts<'_> {
    let fs = fields();
    let mut parts = DefParts::default();
    let mut cursor = node.walk();
    if cursor.goto_first_child() {
        loop {
            let fid = cursor.field_id().map_or(0, NonZeroU16::get);
            if fid == fs.name && parts.name.is_none() {
                parts.name = Some(AstNode(cursor.node()));
            } else if fid == fs.parameters && parts.parameters.is_none() {
                parts.parameters = Some(AstNode(cursor.node()));
            } else if fid == fs.return_type && parts.return_type.is_none() {
                parts.return_type = Some(AstNode(cursor.node()));
            } else if fid == fs.body && parts.body.is_none() {
                parts.body = Some(AstNode(cursor.node()));
                break;
            } else {
                // Keywords, punctuation, or type_parameters.
            }
            if !cursor.goto_next_sibling() {
                break;
            }
        }
    }
    parts
}

/// Fields extracted from a Python `class_definition` in a single cursor pass.
#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct ClassParts<'tree> {
    /// Class `name` field.
    pub(crate) name: Option<AstNode<'tree>>,
    /// Optional `type_parameters` field.
    pub(crate) type_parameters: Option<AstNode<'tree>>,
    /// Optional `superclasses` field.
    pub(crate) superclasses: Option<AstNode<'tree>>,
    /// Class `body` field.
    pub(crate) body: Option<AstNode<'tree>>,
}

/// Extracts `name`, `type_parameters`, `superclasses`, and `body` from a `class_definition` in
/// one cursor pass.
#[must_use]
pub(crate) fn class_parts(node: AstNode<'_>) -> ClassParts<'_> {
    let fs = fields();
    let mut parts = ClassParts::default();
    let mut cursor = node.walk();
    if cursor.goto_first_child() {
        loop {
            let fid = cursor.field_id().map_or(0, NonZeroU16::get);
            if fid == fs.name && parts.name.is_none() {
                parts.name = Some(AstNode(cursor.node()));
            } else if fid == fs.type_parameters && parts.type_parameters.is_none() {
                parts.type_parameters = Some(AstNode(cursor.node()));
            } else if fid == fs.superclasses && parts.superclasses.is_none() {
                parts.superclasses = Some(AstNode(cursor.node()));
            } else if fid == fs.body && parts.body.is_none() {
                parts.body = Some(AstNode(cursor.node()));
                break;
            } else {
                // Keywords or punctuation.
            }
            if !cursor.goto_next_sibling() {
                break;
            }
        }
    }
    parts
}

/// Cached numeric `tree-sitter-python` symbol IDs for hot-loop dispatch and leaf pruning.
#[derive(Debug, Clone, Copy)]
pub(crate) struct PythonKindIds {
    /// Cached `aliased_import` kind ID.
    pub(crate) aliased_import: u16,
    /// Cached `argument_list` kind ID.
    pub(crate) argument_list: u16,
    /// Cached `as_pattern` kind ID.
    pub(crate) as_pattern: u16,
    /// Cached `assignment` kind ID.
    pub(crate) assignment: u16,
    /// Cached `attribute` kind ID.
    pub(crate) attribute: u16,
    /// Cached `augmented_assignment` kind ID.
    pub(crate) augmented_assignment: u16,
    /// Cached `await` kind ID.
    pub(crate) await_expr: u16,
    /// Cached `yield` kind ID.
    pub(crate) yield_expr: u16,
    /// Cached `comparison_operator` kind ID.
    pub(crate) comparison_operator: u16,
    /// Cached `interpolation` kind ID (an f-string's `{expr}`).
    pub(crate) interpolation: u16,
    /// Cached `type` kind ID (an annotation).
    pub(crate) type_node: u16,
    /// Cached `binary_operator` kind ID.
    pub(crate) binary_operator: u16,
    /// Cached `block` kind ID.
    pub(crate) block: u16,
    /// Cached `boolean_operator` kind ID.
    pub(crate) boolean_operator: u16,
    /// Cached `break_statement` kind ID.
    pub(crate) break_statement: u16,
    /// Cached `call` kind ID.
    pub(crate) call: u16,
    /// Cached `case_clause` kind ID.
    pub(crate) case_clause: u16,
    /// Cached `class_definition` kind ID.
    pub(crate) class_definition: u16,
    /// Cached `comment` kind ID.
    pub(crate) comment: u16,
    /// Cached `conditional_expression` kind ID.
    pub(crate) conditional_expression: u16,
    /// Cached `continue_statement` kind ID.
    pub(crate) continue_statement: u16,
    /// Cached `decorated_definition` kind ID.
    pub(crate) decorated_definition: u16,
    /// Cached `assert_statement` kind ID.
    pub(crate) assert_statement: u16,
    /// Cached `decorator` kind ID.
    pub(crate) decorator: u16,
    /// Cached `default_parameter` kind ID.
    pub(crate) default_parameter: u16,
    /// Cached `delete_statement` kind ID.
    pub(crate) delete_statement: u16,
    /// Cached `dictionary` kind ID.
    pub(crate) dictionary: u16,
    /// Cached `dictionary_comprehension` kind ID.
    pub(crate) dictionary_comprehension: u16,
    /// Cached `dictionary_splat` kind ID.
    pub(crate) dictionary_splat: u16,
    /// Cached `dictionary_splat_pattern` kind ID.
    pub(crate) dictionary_splat_pattern: u16,
    /// Cached `dotted_name` kind ID.
    pub(crate) dotted_name: u16,
    /// Cached `elif_clause` kind ID.
    pub(crate) elif_clause: u16,
    /// Cached `ellipsis` kind ID.
    pub(crate) ellipsis: u16,
    /// Cached `else_clause` kind ID.
    pub(crate) else_clause: u16,
    /// Cached `escape_sequence` kind ID.
    pub(crate) escape_sequence: u16,
    /// Cached `except_clause` kind ID.
    pub(crate) except_clause: u16,
    /// Cached `except_group_clause` kind ID (optional, `u16::MAX` if absent in grammar).
    pub(crate) except_group_clause: u16,
    /// Cached `expression_list` kind ID.
    pub(crate) expression_list: u16,
    /// Cached `expression_statement` kind ID.
    pub(crate) expression_statement: u16,
    /// Cached `false` kind ID.
    pub(crate) false_kw: u16,
    /// Cached `finally_clause` kind ID.
    pub(crate) finally_clause: u16,
    /// Cached `float` kind ID.
    pub(crate) float: u16,
    /// Cached `for_in_clause` kind ID.
    pub(crate) for_in_clause: u16,
    /// Cached `for_statement` kind ID.
    pub(crate) for_statement: u16,
    /// Cached `function_definition` kind ID.
    pub(crate) function_definition: u16,
    /// Cached `generator_expression` kind ID.
    pub(crate) generator_expression: u16,
    /// Cached `identifier` kind ID.
    pub(crate) identifier: u16,
    /// Cached `if_clause` kind ID.
    pub(crate) if_clause: u16,
    /// Cached `if_statement` kind ID.
    pub(crate) if_statement: u16,
    /// Cached `import_from_statement` kind ID.
    pub(crate) import_from_statement: u16,
    /// Cached `import_statement` kind ID.
    pub(crate) import_statement: u16,
    /// Cached `integer` kind ID.
    pub(crate) integer: u16,
    /// Cached `keyword_argument` kind ID.
    pub(crate) keyword_argument: u16,
    /// Cached `lambda` kind ID.
    pub(crate) lambda: u16,
    /// Cached `list` kind ID.
    pub(crate) list: u16,
    /// Cached `list_comprehension` kind ID.
    pub(crate) list_comprehension: u16,
    /// Cached `list_pattern` kind ID.
    pub(crate) list_pattern: u16,
    /// Cached `list_splat` kind ID.
    pub(crate) list_splat: u16,
    /// Cached `list_splat_pattern` kind ID.
    pub(crate) list_splat_pattern: u16,
    /// Cached `match_statement` kind ID.
    pub(crate) match_statement: u16,
    /// Cached `named_expression` kind ID.
    pub(crate) named_expression: u16,
    /// Cached `none` kind ID.
    pub(crate) none_kw: u16,
    /// Cached `not_operator` kind ID.
    pub(crate) not_operator: u16,
    /// Cached `pair` kind ID (a dictionary literal's `key: value`).
    pub(crate) pair: u16,
    /// Cached `parenthesized_expression` kind ID.
    pub(crate) parenthesized_expression: u16,
    /// Cached `pass_statement` kind ID.
    pub(crate) pass_statement: u16,
    /// Cached `pattern_list` kind ID.
    pub(crate) pattern_list: u16,
    /// Cached `raise_statement` kind ID.
    pub(crate) raise_statement: u16,
    /// Cached `relative_import` kind ID.
    pub(crate) relative_import: u16,
    /// Cached `return_statement` kind ID.
    pub(crate) return_statement: u16,
    /// Cached `set` kind ID (a set literal).
    pub(crate) set: u16,
    /// Cached `set_comprehension` kind ID.
    pub(crate) set_comprehension: u16,
    /// Cached `slice` kind ID.
    pub(crate) slice: u16,
    /// Cached `string` kind ID.
    pub(crate) string: u16,
    /// Cached `string_content` kind ID.
    pub(crate) string_content: u16,
    /// Cached `string_end` kind ID.
    pub(crate) string_end: u16,
    /// Cached `string_start` kind ID.
    pub(crate) string_start: u16,
    /// Cached `subscript` kind ID.
    pub(crate) subscript: u16,
    /// Cached `true` kind ID.
    pub(crate) true_kw: u16,
    /// Cached `try_statement` kind ID.
    pub(crate) try_statement: u16,
    /// Cached `tuple` kind ID.
    pub(crate) tuple: u16,
    /// Cached `tuple_pattern` kind ID.
    pub(crate) tuple_pattern: u16,
    /// Cached `type_alias_statement` kind ID.
    pub(crate) type_alias_statement: u16,
    /// Cached `typed_default_parameter` kind ID.
    pub(crate) typed_default_parameter: u16,
    /// Cached `typed_parameter` kind ID.
    pub(crate) typed_parameter: u16,
    /// Cached `unary_operator` kind ID.
    pub(crate) unary_operator: u16,
    /// Cached `while_statement` kind ID.
    pub(crate) while_statement: u16,
    /// Cached `wildcard_import` kind ID.
    pub(crate) wildcard_import: u16,
    /// Cached `with_item` kind ID.
    pub(crate) with_item: u16,
    /// Cached `with_statement` kind ID.
    pub(crate) with_statement: u16,
}

impl PythonKindIds {
    /// Resolves every named node kind ID against `tree-sitter-python`.
    fn init() -> Self {
        let lang = language();
        let id = |name: &str| lang.id_for_node_kind(name, true);
        let opt_id = |name: &str| {
            let raw = lang.id_for_node_kind(name, true);
            if raw == 0 { u16::MAX } else { raw }
        };
        Self {
            aliased_import: id("aliased_import"),
            argument_list: id("argument_list"),
            as_pattern: id("as_pattern"),
            assignment: id("assignment"),
            attribute: id("attribute"),
            augmented_assignment: id("augmented_assignment"),
            await_expr: id("await"),
            yield_expr: id("yield"),
            comparison_operator: id("comparison_operator"),
            interpolation: id("interpolation"),
            type_node: id("type"),
            binary_operator: id("binary_operator"),
            block: id("block"),
            boolean_operator: id("boolean_operator"),
            break_statement: id("break_statement"),
            call: id("call"),
            case_clause: id("case_clause"),
            class_definition: id("class_definition"),
            comment: id("comment"),
            conditional_expression: id("conditional_expression"),
            assert_statement: id("assert_statement"),
            continue_statement: id("continue_statement"),
            decorated_definition: id("decorated_definition"),
            decorator: id("decorator"),
            default_parameter: id("default_parameter"),
            delete_statement: id("delete_statement"),
            dictionary: id("dictionary"),
            dictionary_comprehension: id("dictionary_comprehension"),
            dictionary_splat: id("dictionary_splat"),
            dictionary_splat_pattern: id("dictionary_splat_pattern"),
            dotted_name: id("dotted_name"),
            elif_clause: id("elif_clause"),
            ellipsis: id("ellipsis"),
            else_clause: id("else_clause"),
            escape_sequence: id("escape_sequence"),
            except_clause: id("except_clause"),
            except_group_clause: opt_id("except_group_clause"),
            expression_list: id("expression_list"),
            expression_statement: id("expression_statement"),
            false_kw: id("false"),
            finally_clause: id("finally_clause"),
            float: id("float"),
            for_in_clause: id("for_in_clause"),
            for_statement: id("for_statement"),
            function_definition: id("function_definition"),
            generator_expression: id("generator_expression"),
            identifier: id("identifier"),
            if_clause: id("if_clause"),
            if_statement: id("if_statement"),
            import_from_statement: id("import_from_statement"),
            import_statement: id("import_statement"),
            integer: id("integer"),
            keyword_argument: id("keyword_argument"),
            lambda: id("lambda"),
            list: id("list"),
            list_comprehension: id("list_comprehension"),
            list_pattern: id("list_pattern"),
            list_splat: id("list_splat"),
            list_splat_pattern: id("list_splat_pattern"),
            match_statement: id("match_statement"),
            named_expression: id("named_expression"),
            none_kw: id("none"),
            not_operator: id("not_operator"),
            pair: id("pair"),
            parenthesized_expression: id("parenthesized_expression"),
            pass_statement: id("pass_statement"),
            pattern_list: id("pattern_list"),
            raise_statement: id("raise_statement"),
            relative_import: id("relative_import"),
            return_statement: id("return_statement"),
            set: id("set"),
            set_comprehension: id("set_comprehension"),
            slice: id("slice"),
            string: id("string"),
            string_content: id("string_content"),
            string_end: id("string_end"),
            string_start: id("string_start"),
            subscript: id("subscript"),
            true_kw: id("true"),
            try_statement: id("try_statement"),
            tuple: id("tuple"),
            tuple_pattern: id("tuple_pattern"),
            type_alias_statement: id("type_alias_statement"),
            typed_default_parameter: id("typed_default_parameter"),
            typed_parameter: id("typed_parameter"),
            unary_operator: id("unary_operator"),
            while_statement: id("while_statement"),
            wildcard_import: id("wildcard_import"),
            with_item: id("with_item"),
            with_statement: id("with_statement"),
        }
    }

    /// Returns `true` if `kind_id` is a leaf or trivial statement node that can never contain
    /// calls, attributes, bindings, or nested definitions during body walks.
    #[must_use]
    pub(crate) const fn is_walk_leaf(&self, kind_id: u16) -> bool {
        kind_id == self.identifier
            || kind_id == self.integer
            || kind_id == self.float
            || kind_id == self.true_kw
            || kind_id == self.false_kw
            || kind_id == self.none_kw
            || kind_id == self.comment
            || kind_id == self.pass_statement
            || kind_id == self.break_statement
            || kind_id == self.continue_statement
            || kind_id == self.ellipsis
            || kind_id == self.string_start
            || kind_id == self.string_content
            || kind_id == self.string_end
            || kind_id == self.escape_sequence
    }

    /// Returns `true` if `node` is a plain (non-f-string) string literal that cannot contain
    /// nested interpolation expressions.
    #[must_use]
    pub(crate) fn is_plain_string(&self, node: AstNode<'_>, kind_id: u16, source: &str) -> bool {
        kind_id == self.string
            && source
                .as_bytes()
                .get(node.start_byte())
                .is_some_and(|&byte| byte == b'"' || byte == b'\'')
    }

    /// Returns `true` for AST nodes that may contain nested `def` or `return` statements.
    #[must_use]
    pub(crate) fn is_nested_def_container(&self, node: AstNode<'_>) -> bool {
        let kind_id = node.kind_id();
        kind_id == self.block
            || kind_id == self.if_statement
            || kind_id == self.elif_clause
            || kind_id == self.else_clause
            || kind_id == self.for_statement
            || kind_id == self.while_statement
            || kind_id == self.with_statement
            || kind_id == self.try_statement
            || kind_id == self.except_clause
            || kind_id == self.except_group_clause
            || kind_id == self.finally_clause
            || kind_id == self.match_statement
            || kind_id == self.case_clause
            || node.is_error()
    }

    /// Returns `true` for AST nodes that may contain `assignment` / `augmented_assignment`
    /// statements.
    #[must_use]
    pub(crate) fn can_contain_assignment(&self, node: AstNode<'_>) -> bool {
        let kind_id = node.kind_id();
        kind_id == self.block
            || kind_id == self.expression_statement
            || kind_id == self.assignment
            || kind_id == self.augmented_assignment
            || kind_id == self.function_definition
            || kind_id == self.decorated_definition
            || kind_id == self.class_definition
            || self.is_nested_def_container(node)
    }

    /// Returns `true` for statements whose blocks may hold module-level definitions.
    #[must_use]
    pub(crate) const fn is_compound_statement(&self, kind_id: u16) -> bool {
        kind_id == self.if_statement
            || kind_id == self.elif_clause
            || kind_id == self.else_clause
            || kind_id == self.try_statement
            || kind_id == self.except_clause
            || kind_id == self.except_group_clause
            || kind_id == self.finally_clause
            || kind_id == self.with_statement
            || kind_id == self.block
    }
}

/// Returns the lazily initialized [`PythonKindIds`] table.
#[must_use]
pub(crate) fn kinds() -> &'static PythonKindIds {
    static KINDS: OnceLock<PythonKindIds> = OnceLock::new();
    KINDS.get_or_init(PythonKindIds::init)
}

/// Cached numeric `tree-sitter-python` field IDs for fast traversal.
#[derive(Debug, Clone, Copy)]
pub(crate) struct PythonFieldIds {
    /// Cached `alias` field ID.
    pub(crate) alias: u16,
    /// Cached `arguments` field ID.
    pub(crate) arguments: u16,
    /// Cached `attribute` field ID.
    pub(crate) attribute: u16,
    /// Cached `body` field ID.
    pub(crate) body: u16,
    /// Cached `condition` field ID.
    pub(crate) condition: u16,
    /// Cached `consequence` field ID.
    pub(crate) consequence: u16,
    /// Cached `definition` field ID.
    pub(crate) definition: u16,
    /// Cached `function` field ID.
    pub(crate) function: u16,
    /// Cached `left` field ID.
    pub(crate) left: u16,
    /// Cached `module_name` field ID.
    pub(crate) module_name: u16,
    /// Cached `name` field ID.
    pub(crate) name: u16,
    /// Cached `object` field ID.
    pub(crate) object: u16,
    /// Cached `operator` field ID.
    pub(crate) operator: u16,
    /// Cached `parameters` field ID.
    pub(crate) parameters: u16,
    /// Cached `return_type` field ID.
    pub(crate) return_type: u16,
    /// Cached `right` field ID.
    pub(crate) right: u16,
    /// Cached `superclasses` field ID.
    pub(crate) superclasses: u16,
    /// Cached `type` field ID.
    pub(crate) type_: u16,
    /// Cached `type_parameters` field ID.
    pub(crate) type_parameters: u16,
    /// Cached `value` field ID.
    pub(crate) value: u16,
}

impl PythonFieldIds {
    /// Resolves every grammar field ID against `tree-sitter-python`.
    fn init() -> Self {
        let lang = language();
        let field = |name: &str| lang.field_id_for_name(name).map_or(0, NonZeroU16::get);
        Self {
            alias: field("alias"),
            arguments: field("arguments"),
            attribute: field("attribute"),
            body: field("body"),
            condition: field("condition"),
            consequence: field("consequence"),
            definition: field("definition"),
            function: field("function"),
            left: field("left"),
            module_name: field("module_name"),
            name: field("name"),
            object: field("object"),
            operator: field("operator"),
            parameters: field("parameters"),
            return_type: field("return_type"),
            right: field("right"),
            superclasses: field("superclasses"),
            type_: field("type"),
            type_parameters: field("type_parameters"),
            value: field("value"),
        }
    }
}

/// Returns the lazily initialized [`PythonFieldIds`] table.
#[must_use]
pub(crate) fn fields() -> &'static PythonFieldIds {
    static FIELDS: OnceLock<PythonFieldIds> = OnceLock::new();
    FIELDS.get_or_init(PythonFieldIds::init)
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
            "tree-sitter-python returned 0 for {label}: {zeros:?}"
        );
    }

    #[test]
    fn all_cached_kind_ids_are_nonzero() {
        let ks = kinds();
        assert_nonzero(
            "kind_ids (1)",
            &[
                ("aliased_import", ks.aliased_import),
                ("argument_list", ks.argument_list),
                ("as_pattern", ks.as_pattern),
                ("assignment", ks.assignment),
                ("attribute", ks.attribute),
                ("augmented_assignment", ks.augmented_assignment),
                ("await", ks.await_expr),
                ("yield", ks.yield_expr),
                ("comparison_operator", ks.comparison_operator),
                ("interpolation", ks.interpolation),
                ("type", ks.type_node),
                ("binary_operator", ks.binary_operator),
                ("block", ks.block),
                ("boolean_operator", ks.boolean_operator),
                ("break_statement", ks.break_statement),
                ("call", ks.call),
                ("case_clause", ks.case_clause),
                ("class_definition", ks.class_definition),
                ("comment", ks.comment),
                ("conditional_expression", ks.conditional_expression),
                ("assert_statement", ks.assert_statement),
                ("continue_statement", ks.continue_statement),
                ("decorated_definition", ks.decorated_definition),
                ("decorator", ks.decorator),
                ("default_parameter", ks.default_parameter),
                ("delete_statement", ks.delete_statement),
                ("dictionary", ks.dictionary),
                ("dictionary_comprehension", ks.dictionary_comprehension),
                ("dictionary_splat", ks.dictionary_splat),
                ("dictionary_splat_pattern", ks.dictionary_splat_pattern),
                ("dotted_name", ks.dotted_name),
                ("elif_clause", ks.elif_clause),
                ("ellipsis", ks.ellipsis),
                ("else_clause", ks.else_clause),
                ("escape_sequence", ks.escape_sequence),
                ("except_clause", ks.except_clause),
                ("expression_list", ks.expression_list),
                ("expression_statement", ks.expression_statement),
                ("false", ks.false_kw),
                ("finally_clause", ks.finally_clause),
                ("float", ks.float),
                ("for_in_clause", ks.for_in_clause),
                ("for_statement", ks.for_statement),
                ("function_definition", ks.function_definition),
            ],
        );
    }

    #[test]
    fn all_cached_kind_ids_part2_are_nonzero() {
        let ks = kinds();
        assert_nonzero(
            "kind_ids (2)",
            &[
                ("generator_expression", ks.generator_expression),
                ("identifier", ks.identifier),
                ("if_clause", ks.if_clause),
                ("if_statement", ks.if_statement),
                ("import_from_statement", ks.import_from_statement),
                ("import_statement", ks.import_statement),
                ("integer", ks.integer),
                ("keyword_argument", ks.keyword_argument),
                ("lambda", ks.lambda),
                ("list", ks.list),
                ("list_comprehension", ks.list_comprehension),
                ("list_pattern", ks.list_pattern),
                ("list_splat", ks.list_splat),
                ("list_splat_pattern", ks.list_splat_pattern),
                ("match_statement", ks.match_statement),
                ("named_expression", ks.named_expression),
                ("none", ks.none_kw),
                ("not_operator", ks.not_operator),
                ("pair", ks.pair),
                ("parenthesized_expression", ks.parenthesized_expression),
                ("pass_statement", ks.pass_statement),
                ("pattern_list", ks.pattern_list),
                ("raise_statement", ks.raise_statement),
                ("relative_import", ks.relative_import),
                ("return_statement", ks.return_statement),
                ("set", ks.set),
                ("set_comprehension", ks.set_comprehension),
                ("slice", ks.slice),
                ("string", ks.string),
                ("string_content", ks.string_content),
                ("string_end", ks.string_end),
                ("string_start", ks.string_start),
                ("subscript", ks.subscript),
                ("true", ks.true_kw),
                ("try_statement", ks.try_statement),
                ("tuple", ks.tuple),
                ("tuple_pattern", ks.tuple_pattern),
                ("type_alias_statement", ks.type_alias_statement),
                ("typed_default_parameter", ks.typed_default_parameter),
                ("typed_parameter", ks.typed_parameter),
                ("unary_operator", ks.unary_operator),
                ("while_statement", ks.while_statement),
                ("wildcard_import", ks.wildcard_import),
                ("with_item", ks.with_item),
                ("with_statement", ks.with_statement),
            ],
        );
    }

    #[test]
    fn all_cached_field_ids_are_nonzero() {
        let fs = fields();
        assert_nonzero(
            "field_ids",
            &[
                ("alias", fs.alias),
                ("arguments", fs.arguments),
                ("attribute", fs.attribute),
                ("body", fs.body),
                ("condition", fs.condition),
                ("consequence", fs.consequence),
                ("definition", fs.definition),
                ("function", fs.function),
                ("left", fs.left),
                ("module_name", fs.module_name),
                ("name", fs.name),
                ("object", fs.object),
                ("operator", fs.operator),
                ("parameters", fs.parameters),
                ("return_type", fs.return_type),
                ("right", fs.right),
                ("superclasses", fs.superclasses),
                ("type", fs.type_),
                ("type_parameters", fs.type_parameters),
                ("value", fs.value),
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
        let valid_py = "
from typing import List

class Accumulator:
    def __init__(self, items: List[int]) -> None:
        self.items = items

    def total(self) -> int:
        return sum(x for x in self.items if x > 0)
";
        let (used_fallback, seated_nodes) = collect_seated(valid_py);
        assert!(
            !used_fallback,
            "valid Python should use fast seated-tree path"
        );
        assert_eq!(seated_nodes, collect_ts(valid_py));

        let broken_py = "def broken(:\n    return = +\n";
        let (used_fallback_err, seated_err_nodes) = collect_seated(broken_py);
        assert!(
            !used_fallback_err,
            "syntax-error Python should recover natively in seated-tree"
        );
        assert_eq!(seated_err_nodes, collect_ts(broken_py));
        assert!(
            seated_err_nodes.first().is_some_and(|root| root.8),
            "root should report has_error() == true on broken Python"
        );
    }
}
