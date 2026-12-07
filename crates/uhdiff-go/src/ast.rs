//! Direct `seated-tree` node, reusable cursor, and cached integer `kind_id` / `field_id`
//! helpers for fast Go AST traversal without per-node UTF-8 conversion, string field lookups,
//! or redundant position/span computation.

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
    /// Per-thread reusable `seated-tree` parser configured for Go.
    static GO_PARSER: RefCell<Option<SeatedParser>> = const { RefCell::new(None) };
}

/// Parses Go source text into a [`SeatedTree`] using a thread-local [`SeatedParser`] and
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
    GO_PARSER.with(|cell| {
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

    /// Returns the 0-based exclusive end byte offset of this node.
    #[must_use]
    pub(crate) fn end_byte(self) -> usize {
        self.0.end_byte()
    }

    /// Returns `(start_byte, end_byte)` as saturating `u32` offsets without computing line
    /// numbers.
    #[must_use]
    pub(crate) fn byte_range(self) -> (u32, u32) {
        (
            u32::try_from(self.0.start_byte()).unwrap_or(u32::MAX),
            u32::try_from(self.0.end_byte()).unwrap_or(u32::MAX),
        )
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

/// Returns `true` if any direct named child of `node` satisfies `pred`.
pub(crate) fn any_named_child<'tree>(
    node: AstNode<'tree>,
    mut pred: impl FnMut(AstNode<'tree>) -> bool,
) -> bool {
    let mut cursor = node.walk();
    if cursor.goto_first_child() {
        loop {
            let child = cursor.node();
            if child.is_named() && pred(AstNode(child)) {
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

/// Fields extracted from a `function_declaration` or `method_declaration` in one cursor pass.
#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct FuncParts<'tree> {
    /// Optional `receiver` field (method declarations).
    pub(crate) receiver: Option<AstNode<'tree>>,
    /// Optional `name` field.
    pub(crate) name: Option<AstNode<'tree>>,
    /// Optional `type_parameters` field.
    pub(crate) type_parameters: Option<AstNode<'tree>>,
    /// Optional `parameters` field.
    pub(crate) parameters: Option<AstNode<'tree>>,
    /// Optional `result` field.
    pub(crate) result: Option<AstNode<'tree>>,
    /// Optional `body` field.
    pub(crate) body: Option<AstNode<'tree>>,
}

/// Extracts all header/body fields of a Go function or method declaration in one cursor pass.
#[must_use]
pub(crate) fn func_parts(node: AstNode<'_>) -> FuncParts<'_> {
    let fs = fields();
    let mut parts = FuncParts::default();
    let mut cursor = node.walk();
    if cursor.goto_first_child() {
        loop {
            let fid = cursor.field_id().map_or(0, NonZeroU16::get);
            if fid == fs.receiver && parts.receiver.is_none() {
                parts.receiver = Some(AstNode(cursor.node()));
            } else if fid == fs.name && parts.name.is_none() {
                parts.name = Some(AstNode(cursor.node()));
            } else if fid == fs.type_parameters && parts.type_parameters.is_none() {
                parts.type_parameters = Some(AstNode(cursor.node()));
            } else if fid == fs.parameters && parts.parameters.is_none() {
                parts.parameters = Some(AstNode(cursor.node()));
            } else if fid == fs.result && parts.result.is_none() {
                parts.result = Some(AstNode(cursor.node()));
            } else if fid == fs.body && parts.body.is_none() {
                parts.body = Some(AstNode(cursor.node()));
                break;
            } else {
                // Keyword or punctuation.
            }
            if !cursor.goto_next_sibling() {
                break;
            }
        }
    }
    parts
}

/// Cached numeric `tree-sitter-go` symbol IDs for hot-loop dispatch and leaf pruning.
#[derive(Debug, Clone, Copy)]
pub(crate) struct GoKindIds {
    /// Cached `assignment_statement` kind ID.
    pub(crate) assignment_statement: u16,
    /// Cached `binary_expression` kind ID.
    pub(crate) binary_expression: u16,
    /// Cached `block` kind ID.
    pub(crate) block: u16,
    /// Cached `break_statement` kind ID.
    pub(crate) break_statement: u16,
    /// Cached `call_expression` kind ID.
    pub(crate) call_expression: u16,
    /// Cached `comment` kind ID.
    pub(crate) comment: u16,
    /// Cached `communication_case` kind ID.
    pub(crate) communication_case: u16,
    /// Cached `composite_literal` kind ID.
    pub(crate) composite_literal: u16,
    /// Cached `const_declaration` kind ID.
    pub(crate) const_declaration: u16,
    /// Cached `const_spec` kind ID.
    pub(crate) const_spec: u16,
    /// Cached `continue_statement` kind ID.
    pub(crate) continue_statement: u16,
    /// Cached `default_case` kind ID.
    pub(crate) default_case: u16,
    /// Cached `empty_statement` kind ID.
    pub(crate) empty_statement: u16,
    /// Cached `escape_sequence` kind ID.
    pub(crate) escape_sequence: u16,
    /// Cached `expression_case` kind ID.
    pub(crate) expression_case: u16,
    /// Cached `expression_list` kind ID.
    pub(crate) expression_list: u16,
    /// Cached `expression_switch_statement` kind ID.
    pub(crate) expression_switch_statement: u16,
    /// Cached `fallthrough_statement` kind ID.
    pub(crate) fallthrough_statement: u16,
    /// Cached `false` kind ID.
    pub(crate) false_kw: u16,
    /// Cached `field_declaration` kind ID.
    pub(crate) field_declaration: u16,
    /// Cached `field_identifier` kind ID.
    pub(crate) field_identifier: u16,
    /// Cached `float_literal` kind ID.
    pub(crate) float_literal: u16,
    /// Cached `for_clause` kind ID.
    pub(crate) for_clause: u16,
    /// Cached `for_statement` kind ID.
    pub(crate) for_statement: u16,
    /// Cached `func_literal` kind ID.
    pub(crate) func_literal: u16,
    /// Cached `function_declaration` kind ID.
    pub(crate) function_declaration: u16,
    /// Cached `function_type` kind ID.
    pub(crate) function_type: u16,
    /// Cached `generic_type` kind ID.
    pub(crate) generic_type: u16,
    /// Cached `goto_statement` kind ID.
    pub(crate) goto_statement: u16,
    /// Cached `identifier` kind ID.
    pub(crate) identifier: u16,
    /// Cached `if_statement` kind ID.
    pub(crate) if_statement: u16,
    /// Cached `imaginary_literal` kind ID.
    pub(crate) imaginary_literal: u16,
    /// Cached `import_declaration` kind ID.
    pub(crate) import_declaration: u16,
    /// Cached `import_spec` kind ID.
    pub(crate) import_spec: u16,
    /// Cached `import_spec_list` kind ID.
    pub(crate) import_spec_list: u16,
    /// Cached `index_expression` kind ID.
    pub(crate) index_expression: u16,
    /// Cached `int_literal` kind ID.
    pub(crate) int_literal: u16,
    /// Cached `interface_type` kind ID.
    pub(crate) interface_type: u16,
    /// Cached `interpreted_string_literal` kind ID.
    pub(crate) interpreted_string_literal: u16,
    /// Cached `iota` kind ID (optional, `u16::MAX` if represented as `identifier`).
    pub(crate) iota_kw: u16,
    /// Cached `keyed_element` kind ID.
    pub(crate) keyed_element: u16,
    /// Cached `label_name` kind ID.
    pub(crate) label_name: u16,
    /// Cached `labeled_statement` kind ID.
    pub(crate) labeled_statement: u16,
    /// Cached `literal_element` kind ID.
    pub(crate) literal_element: u16,
    /// Cached `literal_value` kind ID.
    pub(crate) literal_value: u16,
    /// Cached `map_type` kind ID.
    pub(crate) map_type: u16,
    /// Cached `method_declaration` kind ID.
    pub(crate) method_declaration: u16,
    /// Cached `method_elem` kind ID.
    pub(crate) method_elem: u16,
    /// Cached `nil` kind ID.
    pub(crate) nil_kw: u16,
    /// Cached `package_clause` kind ID.
    pub(crate) package_clause: u16,
    /// Cached `package_identifier` kind ID.
    pub(crate) package_identifier: u16,
    /// Cached `parameter_declaration` kind ID.
    pub(crate) parameter_declaration: u16,
    /// Cached `parameter_list` kind ID.
    pub(crate) parameter_list: u16,
    /// Cached `parenthesized_expression` kind ID.
    pub(crate) parenthesized_expression: u16,
    /// Cached `parenthesized_type` kind ID.
    pub(crate) parenthesized_type: u16,
    /// Cached `pointer_type` kind ID.
    pub(crate) pointer_type: u16,
    /// Cached `qualified_type` kind ID.
    pub(crate) qualified_type: u16,
    /// Cached `range_clause` kind ID.
    pub(crate) range_clause: u16,
    /// Cached `raw_string_literal` kind ID.
    pub(crate) raw_string_literal: u16,
    /// Cached `receive_statement` kind ID.
    pub(crate) receive_statement: u16,
    /// Cached `return_statement` kind ID.
    pub(crate) return_statement: u16,
    /// Cached `rune_literal` kind ID.
    pub(crate) rune_literal: u16,
    /// Cached `select_statement` kind ID.
    pub(crate) select_statement: u16,
    /// Cached `selector_expression` kind ID.
    pub(crate) selector_expression: u16,
    /// Cached `short_var_declaration` kind ID.
    pub(crate) short_var_declaration: u16,
    /// Cached `slice_expression` kind ID.
    pub(crate) slice_expression: u16,
    /// Cached `slice_type` kind ID.
    pub(crate) slice_type: u16,
    /// Cached `statement_list` kind ID.
    pub(crate) statement_list: u16,
    /// Cached `struct_type` kind ID.
    pub(crate) struct_type: u16,
    /// Cached `true` kind ID.
    pub(crate) true_kw: u16,
    /// Cached `type_alias` kind ID.
    pub(crate) type_alias: u16,
    /// Cached `type_arguments` kind ID.
    pub(crate) type_arguments: u16,
    /// Cached `type_assertion_expression` kind ID.
    pub(crate) type_assertion_expression: u16,
    /// Cached `type_case` kind ID.
    pub(crate) type_case: u16,
    /// Cached `type_conversion_expression` kind ID.
    pub(crate) type_conversion_expression: u16,
    /// Cached `type_declaration` kind ID.
    pub(crate) type_declaration: u16,
    /// Cached `type_elem` kind ID.
    pub(crate) type_elem: u16,
    /// Cached `type_identifier` kind ID.
    pub(crate) type_identifier: u16,
    /// Cached `type_instantiation_expression` kind ID.
    pub(crate) type_instantiation_expression: u16,
    /// Cached `type_parameter_declaration` kind ID.
    pub(crate) type_parameter_declaration: u16,
    /// Cached `type_spec` kind ID.
    pub(crate) type_spec: u16,
    /// Cached `type_switch_statement` kind ID.
    pub(crate) type_switch_statement: u16,
    /// Cached `unary_expression` kind ID.
    pub(crate) unary_expression: u16,
    /// Cached `var_declaration` kind ID.
    pub(crate) var_declaration: u16,
    /// Cached `var_spec` kind ID.
    pub(crate) var_spec: u16,
    /// Cached `var_spec_list` kind ID.
    pub(crate) var_spec_list: u16,
    /// Cached `variadic_argument` kind ID.
    pub(crate) variadic_argument: u16,
    /// Cached `variadic_parameter_declaration` kind ID.
    pub(crate) variadic_parameter_declaration: u16,
}

impl GoKindIds {
    /// Resolves every named node kind ID against `tree-sitter-go`.
    fn init() -> Self {
        let lang = language();
        let id = |name: &str| lang.id_for_node_kind(name, true);
        let opt_id = |name: &str| {
            let raw = lang.id_for_node_kind(name, true);
            if raw == 0 { u16::MAX } else { raw }
        };
        Self {
            assignment_statement: id("assignment_statement"),
            binary_expression: id("binary_expression"),
            block: id("block"),
            break_statement: id("break_statement"),
            call_expression: id("call_expression"),
            comment: id("comment"),
            communication_case: id("communication_case"),
            composite_literal: id("composite_literal"),
            const_declaration: id("const_declaration"),
            const_spec: id("const_spec"),
            continue_statement: id("continue_statement"),
            default_case: id("default_case"),
            empty_statement: id("empty_statement"),
            escape_sequence: id("escape_sequence"),
            expression_case: id("expression_case"),
            expression_list: id("expression_list"),
            expression_switch_statement: id("expression_switch_statement"),
            fallthrough_statement: id("fallthrough_statement"),
            false_kw: id("false"),
            field_declaration: id("field_declaration"),
            field_identifier: id("field_identifier"),
            float_literal: id("float_literal"),
            for_clause: id("for_clause"),
            for_statement: id("for_statement"),
            func_literal: id("func_literal"),
            function_declaration: id("function_declaration"),
            function_type: id("function_type"),
            generic_type: id("generic_type"),
            goto_statement: id("goto_statement"),
            identifier: id("identifier"),
            if_statement: id("if_statement"),
            imaginary_literal: id("imaginary_literal"),
            import_declaration: id("import_declaration"),
            import_spec: id("import_spec"),
            import_spec_list: id("import_spec_list"),
            index_expression: id("index_expression"),
            int_literal: id("int_literal"),
            interface_type: id("interface_type"),
            interpreted_string_literal: id("interpreted_string_literal"),
            iota_kw: opt_id("iota"),
            keyed_element: id("keyed_element"),
            label_name: id("label_name"),
            labeled_statement: id("labeled_statement"),
            literal_element: id("literal_element"),
            literal_value: id("literal_value"),
            map_type: id("map_type"),
            method_declaration: id("method_declaration"),
            method_elem: id("method_elem"),
            nil_kw: id("nil"),
            package_clause: id("package_clause"),
            package_identifier: id("package_identifier"),
            parameter_declaration: id("parameter_declaration"),
            parameter_list: id("parameter_list"),
            parenthesized_expression: id("parenthesized_expression"),
            parenthesized_type: id("parenthesized_type"),
            pointer_type: id("pointer_type"),
            qualified_type: id("qualified_type"),
            range_clause: id("range_clause"),
            raw_string_literal: id("raw_string_literal"),
            receive_statement: id("receive_statement"),
            return_statement: id("return_statement"),
            rune_literal: id("rune_literal"),
            select_statement: id("select_statement"),
            selector_expression: id("selector_expression"),
            short_var_declaration: id("short_var_declaration"),
            slice_expression: id("slice_expression"),
            slice_type: id("slice_type"),
            statement_list: id("statement_list"),
            struct_type: id("struct_type"),
            true_kw: id("true"),
            type_alias: id("type_alias"),
            type_arguments: id("type_arguments"),
            type_assertion_expression: id("type_assertion_expression"),
            type_case: id("type_case"),
            type_conversion_expression: id("type_conversion_expression"),
            type_declaration: id("type_declaration"),
            type_elem: id("type_elem"),
            type_identifier: id("type_identifier"),
            type_instantiation_expression: id("type_instantiation_expression"),
            type_parameter_declaration: id("type_parameter_declaration"),
            type_spec: id("type_spec"),
            type_switch_statement: id("type_switch_statement"),
            unary_expression: id("unary_expression"),
            var_declaration: id("var_declaration"),
            var_spec: id("var_spec"),
            var_spec_list: id("var_spec_list"),
            variadic_argument: id("variadic_argument"),
            variadic_parameter_declaration: id("variadic_parameter_declaration"),
        }
    }

    /// Returns `true` if `kind_id` is a block or a statement or clause that is an implicit
    /// block, so it scopes the variables declared in it.
    pub(crate) const fn is_scope(&self, kind_id: u16) -> bool {
        kind_id == self.block
            || kind_id == self.if_statement
            || kind_id == self.for_statement
            || kind_id == self.expression_switch_statement
            || kind_id == self.type_switch_statement
            || kind_id == self.select_statement
            || kind_id == self.expression_case
            || kind_id == self.default_case
            || kind_id == self.type_case
            || kind_id == self.communication_case
    }

    /// Returns `true` if `kind_id` is a leaf, literal, comment, or trivial statement node that
    /// can never contain calls, bindings, declarations, or evidence sites.
    #[must_use]
    pub(crate) const fn is_walk_leaf(&self, kind_id: u16) -> bool {
        kind_id == self.identifier
            || kind_id == self.field_identifier
            || kind_id == self.type_identifier
            || kind_id == self.package_identifier
            || kind_id == self.label_name
            || kind_id == self.int_literal
            || kind_id == self.float_literal
            || kind_id == self.imaginary_literal
            || kind_id == self.rune_literal
            || kind_id == self.interpreted_string_literal
            || kind_id == self.raw_string_literal
            || kind_id == self.true_kw
            || kind_id == self.false_kw
            || kind_id == self.nil_kw
            || kind_id == self.iota_kw
            || kind_id == self.comment
            || kind_id == self.break_statement
            || kind_id == self.continue_statement
            || kind_id == self.goto_statement
            || kind_id == self.fallthrough_statement
            || kind_id == self.empty_statement
            || kind_id == self.escape_sequence
    }
}

/// Returns the lazily initialized [`GoKindIds`] table.
#[must_use]
pub(crate) fn kinds() -> &'static GoKindIds {
    static KINDS: OnceLock<GoKindIds> = OnceLock::new();
    KINDS.get_or_init(GoKindIds::init)
}

/// Cached numeric `tree-sitter-go` field IDs for fast traversal.
#[derive(Debug, Clone, Copy)]
pub(crate) struct GoFieldIds {
    /// Cached `alias` field ID.
    pub(crate) alias: u16,
    /// Cached `alternative` field ID.
    pub(crate) alternative: u16,
    /// Cached `arguments` field ID.
    pub(crate) arguments: u16,
    /// Cached `body` field ID.
    pub(crate) body: u16,
    /// Cached `communication` field ID.
    pub(crate) communication: u16,
    /// Cached `condition` field ID.
    pub(crate) condition: u16,
    /// Cached `consequence` field ID.
    pub(crate) consequence: u16,
    /// Cached `field` field ID.
    pub(crate) field: u16,
    /// Cached `function` field ID.
    pub(crate) function: u16,
    /// Cached `index` field ID.
    pub(crate) index: u16,
    /// Cached `initializer` field ID.
    pub(crate) initializer: u16,
    /// Cached `key` field ID.
    pub(crate) key: u16,
    /// Cached `label` field ID.
    pub(crate) label: u16,
    /// Cached `left` field ID.
    pub(crate) left: u16,
    /// Cached `name` field ID.
    pub(crate) name: u16,
    /// Cached `operand` field ID.
    pub(crate) operand: u16,
    /// Cached `operator` field ID.
    pub(crate) operator: u16,
    /// Cached `package` field ID.
    pub(crate) package: u16,
    /// Cached `parameters` field ID.
    pub(crate) parameters: u16,
    /// Cached `path` field ID.
    pub(crate) path: u16,
    /// Cached `receiver` field ID.
    pub(crate) receiver: u16,
    /// Cached `result` field ID.
    pub(crate) result: u16,
    /// Cached `right` field ID.
    pub(crate) right: u16,
    /// Cached `type` field ID.
    pub(crate) type_: u16,
    /// Cached `type_arguments` field ID.
    pub(crate) type_arguments: u16,
    /// Cached `type_parameters` field ID.
    pub(crate) type_parameters: u16,
    /// Cached `update` field ID.
    pub(crate) update: u16,
    /// Cached `value` field ID.
    pub(crate) value: u16,
}

impl GoFieldIds {
    /// Resolves every grammar field ID against `tree-sitter-go`.
    fn init() -> Self {
        let lang = language();
        let field = |name: &str| lang.field_id_for_name(name).map_or(0, NonZeroU16::get);
        Self {
            alias: field("alias"),
            alternative: field("alternative"),
            arguments: field("arguments"),
            body: field("body"),
            communication: field("communication"),
            condition: field("condition"),
            consequence: field("consequence"),
            field: field("field"),
            function: field("function"),
            index: field("index"),
            initializer: field("initializer"),
            key: field("key"),
            label: field("label"),
            left: field("left"),
            name: field("name"),
            operand: field("operand"),
            operator: field("operator"),
            package: field("package"),
            parameters: field("parameters"),
            path: field("path"),
            receiver: field("receiver"),
            result: field("result"),
            right: field("right"),
            type_: field("type"),
            type_arguments: field("type_arguments"),
            type_parameters: field("type_parameters"),
            update: field("update"),
            value: field("value"),
        }
    }
}

/// Returns the lazily initialized [`GoFieldIds`] table.
#[must_use]
pub(crate) fn fields() -> &'static GoFieldIds {
    static FIELDS: OnceLock<GoFieldIds> = OnceLock::new();
    FIELDS.get_or_init(GoFieldIds::init)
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
            "tree-sitter-go returned 0 for {label}: {zeros:?}"
        );
    }

    #[test]
    fn all_cached_kind_ids_are_nonzero() {
        let ks = kinds();
        assert_nonzero(
            "kind_ids (1)",
            &[
                ("assignment_statement", ks.assignment_statement),
                ("binary_expression", ks.binary_expression),
                ("block", ks.block),
                ("break_statement", ks.break_statement),
                ("call_expression", ks.call_expression),
                ("comment", ks.comment),
                ("communication_case", ks.communication_case),
                ("composite_literal", ks.composite_literal),
                ("const_declaration", ks.const_declaration),
                ("const_spec", ks.const_spec),
                ("continue_statement", ks.continue_statement),
                ("empty_statement", ks.empty_statement),
                ("escape_sequence", ks.escape_sequence),
                ("expression_list", ks.expression_list),
                ("fallthrough_statement", ks.fallthrough_statement),
                ("false", ks.false_kw),
                ("field_declaration", ks.field_declaration),
                ("field_identifier", ks.field_identifier),
                ("float_literal", ks.float_literal),
                ("for_statement", ks.for_statement),
                ("func_literal", ks.func_literal),
                ("function_declaration", ks.function_declaration),
                ("function_type", ks.function_type),
                ("generic_type", ks.generic_type),
                ("goto_statement", ks.goto_statement),
                ("identifier", ks.identifier),
                ("imaginary_literal", ks.imaginary_literal),
                ("import_declaration", ks.import_declaration),
                ("import_spec", ks.import_spec),
                ("import_spec_list", ks.import_spec_list),
                ("index_expression", ks.index_expression),
                ("int_literal", ks.int_literal),
                ("interface_type", ks.interface_type),
                ("interpreted_string_literal", ks.interpreted_string_literal),
                ("keyed_element", ks.keyed_element),
                ("label_name", ks.label_name),
                ("literal_element", ks.literal_element),
                ("literal_value", ks.literal_value),
                ("map_type", ks.map_type),
                ("default_case", ks.default_case),
                ("expression_case", ks.expression_case),
                (
                    "expression_switch_statement",
                    ks.expression_switch_statement,
                ),
                ("for_clause", ks.for_clause),
                ("if_statement", ks.if_statement),
                ("labeled_statement", ks.labeled_statement),
                ("select_statement", ks.select_statement),
                ("slice_expression", ks.slice_expression),
                ("statement_list", ks.statement_list),
            ],
        );
    }

    #[test]
    fn all_cached_kind_ids_part2_are_nonzero() {
        let ks = kinds();
        assert_nonzero(
            "kind_ids (2)",
            &[
                ("method_declaration", ks.method_declaration),
                ("method_elem", ks.method_elem),
                ("nil", ks.nil_kw),
                ("package_clause", ks.package_clause),
                ("package_identifier", ks.package_identifier),
                ("parameter_declaration", ks.parameter_declaration),
                ("parameter_list", ks.parameter_list),
                ("parenthesized_expression", ks.parenthesized_expression),
                ("parenthesized_type", ks.parenthesized_type),
                ("pointer_type", ks.pointer_type),
                ("qualified_type", ks.qualified_type),
                ("range_clause", ks.range_clause),
                ("raw_string_literal", ks.raw_string_literal),
                ("receive_statement", ks.receive_statement),
                ("return_statement", ks.return_statement),
                ("rune_literal", ks.rune_literal),
                ("selector_expression", ks.selector_expression),
                ("short_var_declaration", ks.short_var_declaration),
                ("slice_type", ks.slice_type),
                ("struct_type", ks.struct_type),
                ("true", ks.true_kw),
                ("type_alias", ks.type_alias),
                ("type_arguments", ks.type_arguments),
                ("type_assertion_expression", ks.type_assertion_expression),
                ("type_case", ks.type_case),
                ("type_conversion_expression", ks.type_conversion_expression),
                ("type_declaration", ks.type_declaration),
                ("type_elem", ks.type_elem),
                ("type_identifier", ks.type_identifier),
                (
                    "type_instantiation_expression",
                    ks.type_instantiation_expression,
                ),
                ("type_parameter_declaration", ks.type_parameter_declaration),
                ("type_spec", ks.type_spec),
                ("type_switch_statement", ks.type_switch_statement),
                ("unary_expression", ks.unary_expression),
                ("var_declaration", ks.var_declaration),
                ("var_spec", ks.var_spec),
                ("var_spec_list", ks.var_spec_list),
                ("variadic_argument", ks.variadic_argument),
                (
                    "variadic_parameter_declaration",
                    ks.variadic_parameter_declaration,
                ),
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
                ("alternative", fs.alternative),
                ("arguments", fs.arguments),
                ("body", fs.body),
                ("communication", fs.communication),
                ("condition", fs.condition),
                ("consequence", fs.consequence),
                ("field", fs.field),
                ("function", fs.function),
                ("index", fs.index),
                ("initializer", fs.initializer),
                ("key", fs.key),
                ("label", fs.label),
                ("left", fs.left),
                ("name", fs.name),
                ("operand", fs.operand),
                ("operator", fs.operator),
                ("package", fs.package),
                ("parameters", fs.parameters),
                ("path", fs.path),
                ("receiver", fs.receiver),
                ("result", fs.result),
                ("right", fs.right),
                ("type", fs.type_),
                ("type_arguments", fs.type_arguments),
                ("type_parameters", fs.type_parameters),
                ("update", fs.update),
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
        let valid_go = r#"
package demo

import "fmt"

type Counter struct {
    n int
}

func (c *Counter) Add(x int) int {
    c.n += x
    fmt.Println(c.n)
    return c.n
}
"#;
        let (used_fallback, seated_nodes) = collect_seated(valid_go);
        assert!(!used_fallback, "valid Go should use fast seated-tree path");
        assert_eq!(seated_nodes, collect_ts(valid_go));

        let broken_go = "package demo\nfunc broken( { x := }\n";
        let (used_fallback_err, seated_err_nodes) = collect_seated(broken_go);
        assert!(
            !used_fallback_err,
            "syntax-error Go should recover natively in seated-tree"
        );
        assert_eq!(seated_err_nodes, collect_ts(broken_go));
        assert!(
            seated_err_nodes.first().is_some_and(|root| root.8),
            "root should report has_error() == true on broken Go"
        );
    }
}
