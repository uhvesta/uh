//! Direct `seated-tree` node, reusable cursor, and cached integer `kind_id` / `field_id`
//! helpers for fast TypeScript / TSX AST traversal without per-node UTF-8 conversion, string
//! field lookups, or redundant span computation.

#![expect(
    clippy::field_scoped_visibility_modifiers,
    reason = "crate-private cached tree-sitter kind and field IDs shared across extractor modules"
)]

use core::cell::RefCell;
use core::num::NonZeroU16;
use std::sync::OnceLock;

pub(crate) use seated_tree::SeatedCursor as TreeCursor;
use seated_tree::{ParseError as SeatedParseError, SeatedNode, SeatedParser, SeatedTree};
use tree_sitter::Language;
use uhdiff_hir::parse::treesitter::{ParseError, Span};

use crate::{language_tsx, language_typescript};

thread_local! {
    /// Per-thread reusable `seated-tree` parser configured for TypeScript (`.ts` / `.js`).
    static TS_PARSER: RefCell<Option<SeatedParser>> = const { RefCell::new(None) };
    /// Per-thread reusable `seated-tree` parser configured for TSX (`.tsx` / `.jsx`).
    static TSX_PARSER: RefCell<Option<SeatedParser>> = const { RefCell::new(None) };
}

/// Parses TypeScript/JavaScript source text into a [`SeatedTree`] using a thread-local
/// [`SeatedParser`] and passes it to `visit`, reusing all internal arena buffers across calls.
///
/// # Errors
///
/// Returns [`ParseError::LanguageVersionMismatch`] if the grammar ABI is incompatible, or
/// [`ParseError::ParseFailed`] if parsing fails.
pub(crate) fn parse_with_ts<R>(
    source: &str,
    visit: impl FnOnce(&SeatedTree<'_>) -> R,
) -> Result<R, ParseError> {
    TS_PARSER.with(|cell| {
        let mut guard = cell.borrow_mut();
        let parser = if let Some(existing) = guard.as_mut() {
            existing
        } else {
            let created = SeatedParser::new(&language_typescript()).map_err(|err| match err {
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

/// Parses TSX/JSX source text into a [`SeatedTree`] using a thread-local [`SeatedParser`] and
/// passes it to `visit`, reusing all internal arena buffers across calls.
///
/// # Errors
///
/// Returns [`ParseError::LanguageVersionMismatch`] if the grammar ABI is incompatible, or
/// [`ParseError::ParseFailed`] if parsing fails.
pub(crate) fn parse_with_tsx<R>(
    source: &str,
    visit: impl FnOnce(&SeatedTree<'_>) -> R,
) -> Result<R, ParseError> {
    TSX_PARSER.with(|cell| {
        let mut guard = cell.borrow_mut();
        let parser = if let Some(existing) = guard.as_mut() {
            existing
        } else {
            let created = SeatedParser::new(&language_tsx()).map_err(|err| match err {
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

/// Cached numeric `tree-sitter-typescript` / `tree-sitter-tsx` symbol IDs for hot-loop dispatch
/// and leaf pruning.
#[derive(Debug, Clone, Copy)]
pub(crate) struct TsKindIds {
    /// Cached `abstract_class_declaration` kind ID.
    pub(crate) abstract_class_declaration: u16,
    /// Cached `abstract_method_signature` kind ID.
    pub(crate) abstract_method_signature: u16,
    /// Cached `accessibility_modifier` kind ID.
    pub(crate) accessibility_modifier: u16,
    /// Cached `ambient_declaration` kind ID.
    pub(crate) ambient_declaration: u16,
    /// Cached `arguments` kind ID.
    pub(crate) arguments: u16,
    /// Cached `array` kind ID.
    pub(crate) array: u16,
    /// Cached `array_pattern` kind ID.
    pub(crate) array_pattern: u16,
    /// Cached `array_type` kind ID.
    pub(crate) array_type: u16,
    /// Cached `arrow_function` kind ID.
    pub(crate) arrow_function: u16,
    /// Cached `as_expression` kind ID.
    pub(crate) as_expression: u16,
    /// Cached `asserts_annotation` kind ID.
    pub(crate) asserts_annotation: u16,
    /// Cached `assignment_expression` kind ID.
    pub(crate) assignment_expression: u16,
    /// Cached `assignment_pattern` kind ID.
    pub(crate) assignment_pattern: u16,
    /// Cached `augmented_assignment_expression` kind ID.
    pub(crate) augmented_assignment_expression: u16,
    /// Cached `await_expression` kind ID.
    pub(crate) await_expression: u16,
    /// Cached `binary_expression` kind ID.
    pub(crate) binary_expression: u16,
    /// Cached `break_statement` kind ID.
    pub(crate) break_statement: u16,
    /// Cached `call_expression` kind ID.
    pub(crate) call_expression: u16,
    /// Cached `call_signature` kind ID.
    pub(crate) call_signature: u16,
    /// Cached `class` kind ID.
    pub(crate) class: u16,
    /// Cached `class_declaration` kind ID.
    pub(crate) class_declaration: u16,
    /// Cached `class_heritage` kind ID.
    pub(crate) class_heritage: u16,
    /// Cached `class_static_block` kind ID.
    pub(crate) class_static_block: u16,
    /// Cached `decorator` kind ID.
    pub(crate) decorator: u16,
    /// Cached `jsx_opening_element` kind ID (TSX only; `u16::MAX` in plain TS).
    pub(crate) jsx_opening_element: u16,
    /// Cached `jsx_self_closing_element` kind ID (TSX only; `u16::MAX` in plain TS).
    pub(crate) jsx_self_closing_element: u16,
    /// Cached `jsx_expression` kind ID (TSX only; `u16::MAX` in plain TS).
    pub(crate) jsx_expression: u16,
    /// Cached `unary_expression` kind ID.
    pub(crate) unary_expression: u16,
    /// Cached `import` keyword kind ID (the callee of a dynamic `import("..")`).
    pub(crate) import_kw: u16,
    /// Cached `comment` kind ID.
    pub(crate) comment: u16,
    /// Cached `conditional_type` kind ID.
    pub(crate) conditional_type: u16,
    /// Cached `constraint` kind ID.
    pub(crate) constraint: u16,
    /// Cached `construct_signature` kind ID.
    pub(crate) construct_signature: u16,
    /// Cached `constructor_type` kind ID.
    pub(crate) constructor_type: u16,
    /// Cached `continue_statement` kind ID.
    pub(crate) continue_statement: u16,
    /// Cached `debugger_statement` kind ID.
    pub(crate) debugger_statement: u16,
    /// Cached `empty_statement` kind ID.
    pub(crate) empty_statement: u16,
    /// Cached `enum_declaration` kind ID.
    pub(crate) enum_declaration: u16,
    /// Cached `escape_sequence` kind ID.
    pub(crate) escape_sequence: u16,
    /// Cached `export_clause` kind ID.
    pub(crate) export_clause: u16,
    /// Cached `export_statement` kind ID.
    pub(crate) export_statement: u16,
    /// Cached `expression_statement` kind ID.
    pub(crate) expression_statement: u16,
    /// Cached `extends_clause` kind ID.
    pub(crate) extends_clause: u16,
    /// Cached `extends_type_clause` kind ID.
    pub(crate) extends_type_clause: u16,
    /// Cached `false` kind ID.
    pub(crate) false_kw: u16,
    /// Cached `for_in_statement` kind ID.
    pub(crate) for_in_statement: u16,
    /// Cached `function_declaration` kind ID.
    pub(crate) function_declaration: u16,
    /// Cached `function_expression` kind ID.
    pub(crate) function_expression: u16,
    /// Cached `function_signature` kind ID.
    pub(crate) function_signature: u16,
    /// Cached `function_type` kind ID.
    pub(crate) function_type: u16,
    /// Cached `generator_function` kind ID.
    pub(crate) generator_function: u16,
    /// Cached `generator_function_declaration` kind ID.
    pub(crate) generator_function_declaration: u16,
    /// Cached `generic_type` kind ID.
    pub(crate) generic_type: u16,
    /// Cached `identifier` kind ID.
    pub(crate) identifier: u16,
    /// Cached `if_statement` kind ID.
    pub(crate) if_statement: u16,
    /// Cached `implements_clause` kind ID.
    pub(crate) implements_clause: u16,
    /// Cached `import_clause` kind ID.
    pub(crate) import_clause: u16,
    /// Cached `import_specifier` kind ID.
    pub(crate) import_specifier: u16,
    /// Cached `import_statement` kind ID.
    pub(crate) import_statement: u16,
    /// Cached `index_signature` kind ID.
    pub(crate) index_signature: u16,
    /// Cached `indexed_access_type` kind ID.
    pub(crate) indexed_access_type: u16,
    /// Cached `infer_type` kind ID.
    pub(crate) infer_type: u16,
    /// Cached `interface_declaration` kind ID.
    pub(crate) interface_declaration: u16,
    /// Cached `internal_module` kind ID.
    pub(crate) internal_module: u16,
    /// Cached `intersection_type` kind ID.
    pub(crate) intersection_type: u16,
    /// Cached `jsx_text` kind ID (TSX only; `u16::MAX` in plain TS).
    pub(crate) jsx_text: u16,
    /// Cached `lexical_declaration` kind ID.
    pub(crate) lexical_declaration: u16,
    /// Cached `literal_type` kind ID.
    pub(crate) literal_type: u16,
    /// Cached `lookup_type` kind ID.
    pub(crate) lookup_type: u16,
    /// Cached `mapped_type_clause` kind ID.
    pub(crate) mapped_type_clause: u16,
    /// Cached `member_expression` kind ID.
    pub(crate) member_expression: u16,
    /// Cached `method_definition` kind ID.
    pub(crate) method_definition: u16,
    /// Cached `method_signature` kind ID.
    pub(crate) method_signature: u16,
    /// Cached `module` kind ID.
    pub(crate) module: u16,
    /// Cached `named_imports` kind ID.
    pub(crate) named_imports: u16,
    /// Cached `namespace_export` kind ID.
    pub(crate) namespace_export: u16,
    /// Cached `namespace_import` kind ID.
    pub(crate) namespace_import: u16,
    /// Cached `nested_type_identifier` kind ID.
    pub(crate) nested_type_identifier: u16,
    /// Cached `new_expression` kind ID.
    pub(crate) new_expression: u16,
    /// Cached `non_null_expression` kind ID.
    pub(crate) non_null_expression: u16,
    /// Cached `null` kind ID.
    pub(crate) null_kw: u16,
    /// Cached `number` kind ID.
    pub(crate) number: u16,
    /// Cached `object` kind ID.
    pub(crate) object: u16,
    /// Cached `object_assignment_pattern` kind ID.
    pub(crate) object_assignment_pattern: u16,
    /// Cached `object_pattern` kind ID.
    pub(crate) object_pattern: u16,
    /// Cached `object_type` kind ID.
    pub(crate) object_type: u16,
    /// Cached `optional_parameter` kind ID.
    pub(crate) optional_parameter: u16,
    /// Cached `optional_type` kind ID.
    pub(crate) optional_type: u16,
    /// Cached `pair` kind ID.
    pub(crate) pair: u16,
    /// Cached `pair_pattern` kind ID.
    pub(crate) pair_pattern: u16,
    /// Cached `parenthesized_expression` kind ID.
    pub(crate) parenthesized_expression: u16,
    /// Cached `parenthesized_type` kind ID.
    pub(crate) parenthesized_type: u16,
    /// Cached `predefined_type` kind ID.
    pub(crate) predefined_type: u16,
    /// Cached `private_property_identifier` kind ID.
    pub(crate) private_property_identifier: u16,
    /// Cached `property_identifier` kind ID.
    pub(crate) property_identifier: u16,
    /// Cached `property_signature` kind ID.
    pub(crate) property_signature: u16,
    /// Cached `public_field_definition` kind ID.
    pub(crate) public_field_definition: u16,
    /// Cached `readonly_type` kind ID.
    pub(crate) readonly_type: u16,
    /// Cached `regex` kind ID.
    pub(crate) regex: u16,
    /// Cached `required_parameter` kind ID.
    pub(crate) required_parameter: u16,
    /// Cached `rest_pattern` kind ID.
    pub(crate) rest_pattern: u16,
    /// Cached `rest_type` kind ID.
    pub(crate) rest_type: u16,
    /// Cached `return_statement` kind ID.
    pub(crate) return_statement: u16,
    /// Cached `satisfies_expression` kind ID.
    pub(crate) satisfies_expression: u16,
    /// Cached `shorthand_property_identifier` kind ID.
    pub(crate) shorthand_property_identifier: u16,
    /// Cached `shorthand_property_identifier_pattern` kind ID.
    pub(crate) shorthand_property_identifier_pattern: u16,
    /// Cached `spread_element` kind ID.
    pub(crate) spread_element: u16,
    /// Cached `statement_block` kind ID.
    pub(crate) statement_block: u16,
    /// Cached `string` kind ID.
    pub(crate) string: u16,
    /// Cached `string_fragment` kind ID.
    pub(crate) string_fragment: u16,
    /// Cached `subscript_expression` kind ID.
    pub(crate) subscript_expression: u16,
    /// Cached `super` kind ID.
    pub(crate) super_kw: u16,
    /// Cached `template_literal_type` kind ID.
    pub(crate) template_literal_type: u16,
    /// Cached `ternary_expression` kind ID.
    pub(crate) ternary_expression: u16,
    /// Cached `this` kind ID.
    pub(crate) this_kw: u16,
    /// Cached `true` kind ID.
    pub(crate) true_kw: u16,
    /// Cached `tuple_type` kind ID.
    pub(crate) tuple_type: u16,
    /// Cached `type_alias_declaration` kind ID.
    pub(crate) type_alias_declaration: u16,
    /// Cached `type_annotation` kind ID.
    pub(crate) type_annotation: u16,
    /// Cached `type_arguments` kind ID.
    pub(crate) type_arguments: u16,
    /// Cached `type_assertion` kind ID (TypeScript only, 0 in TSX).
    pub(crate) type_assertion: u16,
    /// Cached `type_identifier` kind ID.
    pub(crate) type_identifier: u16,
    /// Cached `type_parameter` kind ID.
    pub(crate) type_parameter: u16,
    /// Cached `type_predicate` kind ID.
    pub(crate) type_predicate: u16,
    /// Cached `type_query` kind ID.
    pub(crate) type_query: u16,
    /// Cached `undefined` kind ID.
    pub(crate) undefined_kw: u16,
    /// Cached `union_type` kind ID.
    pub(crate) union_type: u16,
    /// Cached `variable_declaration` kind ID.
    pub(crate) variable_declaration: u16,
    /// Cached `variable_declarator` kind ID.
    pub(crate) variable_declarator: u16,
    /// Cached anonymous `&&` operator token kind ID.
    pub(crate) op_and: u16,
    /// Cached anonymous `||` operator token kind ID.
    pub(crate) op_or: u16,
    /// Cached anonymous `??` operator token kind ID.
    pub(crate) op_nullish: u16,
    /// Cached anonymous `instanceof` operator token kind ID.
    pub(crate) op_instanceof: u16,
}

impl TsKindIds {
    /// Resolves every node kind ID against `lang`.
    #[expect(
        clippy::too_many_lines,
        reason = "flat table initializer for cached tree-sitter-typescript kind IDs"
    )]
    fn init(lang: &Language) -> Self {
        let id = |name: &str| lang.id_for_node_kind(name, true);
        let tok = |name: &str| lang.id_for_node_kind(name, false);
        let opt_id = |name: &str| {
            let raw = lang.id_for_node_kind(name, true);
            if raw == 0 { u16::MAX } else { raw }
        };
        Self {
            abstract_class_declaration: id("abstract_class_declaration"),
            abstract_method_signature: id("abstract_method_signature"),
            accessibility_modifier: id("accessibility_modifier"),
            ambient_declaration: id("ambient_declaration"),
            arguments: id("arguments"),
            array: id("array"),
            array_pattern: id("array_pattern"),
            array_type: id("array_type"),
            arrow_function: id("arrow_function"),
            as_expression: id("as_expression"),
            asserts_annotation: id("asserts_annotation"),
            assignment_expression: id("assignment_expression"),
            assignment_pattern: id("assignment_pattern"),
            augmented_assignment_expression: id("augmented_assignment_expression"),
            await_expression: id("await_expression"),
            binary_expression: id("binary_expression"),
            break_statement: id("break_statement"),
            call_expression: id("call_expression"),
            call_signature: id("call_signature"),
            class: id("class"),
            class_declaration: id("class_declaration"),
            class_heritage: id("class_heritage"),
            class_static_block: id("class_static_block"),
            decorator: id("decorator"),
            jsx_opening_element: opt_id("jsx_opening_element"),
            jsx_self_closing_element: opt_id("jsx_self_closing_element"),
            jsx_expression: opt_id("jsx_expression"),
            unary_expression: id("unary_expression"),
            import_kw: id("import"),
            comment: id("comment"),
            conditional_type: id("conditional_type"),
            constraint: id("constraint"),
            construct_signature: id("construct_signature"),
            constructor_type: id("constructor_type"),
            continue_statement: id("continue_statement"),
            debugger_statement: id("debugger_statement"),
            empty_statement: id("empty_statement"),
            enum_declaration: id("enum_declaration"),
            escape_sequence: id("escape_sequence"),
            export_clause: id("export_clause"),
            export_statement: id("export_statement"),
            expression_statement: id("expression_statement"),
            extends_clause: id("extends_clause"),
            extends_type_clause: id("extends_type_clause"),
            false_kw: id("false"),
            for_in_statement: id("for_in_statement"),
            function_declaration: id("function_declaration"),
            function_expression: id("function_expression"),
            function_signature: id("function_signature"),
            function_type: id("function_type"),
            generator_function: id("generator_function"),
            generator_function_declaration: id("generator_function_declaration"),
            generic_type: id("generic_type"),
            identifier: id("identifier"),
            if_statement: id("if_statement"),
            implements_clause: id("implements_clause"),
            import_clause: id("import_clause"),
            import_specifier: id("import_specifier"),
            import_statement: id("import_statement"),
            index_signature: id("index_signature"),
            indexed_access_type: opt_id("indexed_access_type"),
            infer_type: id("infer_type"),
            interface_declaration: id("interface_declaration"),
            internal_module: id("internal_module"),
            intersection_type: id("intersection_type"),
            jsx_text: opt_id("jsx_text"),
            lexical_declaration: id("lexical_declaration"),
            literal_type: id("literal_type"),
            lookup_type: id("lookup_type"),
            mapped_type_clause: id("mapped_type_clause"),
            member_expression: id("member_expression"),
            method_definition: id("method_definition"),
            method_signature: id("method_signature"),
            module: id("module"),
            named_imports: id("named_imports"),
            namespace_export: id("namespace_export"),
            namespace_import: id("namespace_import"),
            nested_type_identifier: id("nested_type_identifier"),
            new_expression: id("new_expression"),
            non_null_expression: id("non_null_expression"),
            null_kw: id("null"),
            number: id("number"),
            object: id("object"),
            object_assignment_pattern: id("object_assignment_pattern"),
            object_pattern: id("object_pattern"),
            object_type: id("object_type"),
            optional_parameter: id("optional_parameter"),
            optional_type: id("optional_type"),
            pair: id("pair"),
            pair_pattern: id("pair_pattern"),
            parenthesized_expression: id("parenthesized_expression"),
            parenthesized_type: id("parenthesized_type"),
            predefined_type: id("predefined_type"),
            private_property_identifier: id("private_property_identifier"),
            property_identifier: id("property_identifier"),
            property_signature: id("property_signature"),
            public_field_definition: id("public_field_definition"),
            readonly_type: id("readonly_type"),
            regex: id("regex"),
            required_parameter: id("required_parameter"),
            rest_pattern: id("rest_pattern"),
            rest_type: id("rest_type"),
            return_statement: id("return_statement"),
            satisfies_expression: id("satisfies_expression"),
            shorthand_property_identifier: id("shorthand_property_identifier"),
            shorthand_property_identifier_pattern: id("shorthand_property_identifier_pattern"),
            spread_element: id("spread_element"),
            statement_block: id("statement_block"),
            string: id("string"),
            string_fragment: id("string_fragment"),
            subscript_expression: id("subscript_expression"),
            super_kw: id("super"),
            template_literal_type: id("template_literal_type"),
            ternary_expression: id("ternary_expression"),
            this_kw: id("this"),
            true_kw: id("true"),
            tuple_type: id("tuple_type"),
            type_alias_declaration: id("type_alias_declaration"),
            type_annotation: id("type_annotation"),
            type_arguments: id("type_arguments"),
            type_assertion: opt_id("type_assertion"),
            type_identifier: id("type_identifier"),
            type_parameter: id("type_parameter"),
            type_predicate: id("type_predicate"),
            type_query: id("type_query"),
            undefined_kw: id("undefined"),
            union_type: id("union_type"),
            variable_declaration: id("variable_declaration"),
            variable_declarator: id("variable_declarator"),
            op_and: tok("&&"),
            op_or: tok("||"),
            op_nullish: tok("??"),
            op_instanceof: tok("instanceof"),
        }
    }

    /// Returns `true` if `kind_id` is a leaf or literal node that can never contain a call,
    /// `new`, member read, assignment, declaration, function, or class during body walks.
    #[must_use]
    pub(crate) const fn is_walk_leaf(&self, kind_id: u16) -> bool {
        kind_id == self.identifier
            || kind_id == self.property_identifier
            || kind_id == self.private_property_identifier
            || kind_id == self.shorthand_property_identifier
            || kind_id == self.shorthand_property_identifier_pattern
            || kind_id == self.type_identifier
            || kind_id == self.predefined_type
            || kind_id == self.number
            || kind_id == self.string
            || kind_id == self.string_fragment
            || kind_id == self.escape_sequence
            || kind_id == self.regex
            || kind_id == self.true_kw
            || kind_id == self.false_kw
            || kind_id == self.null_kw
            || kind_id == self.undefined_kw
            || kind_id == self.this_kw
            || kind_id == self.super_kw
            || kind_id == self.comment
            || kind_id == self.break_statement
            || kind_id == self.continue_statement
            || kind_id == self.debugger_statement
            || kind_id == self.empty_statement
            || kind_id == self.jsx_text
    }

    /// Returns `true` if `kind_id` is a function value expression (`arrow_function`,
    /// `function_expression`, or `generator_function`).
    #[must_use]
    pub(crate) const fn is_function_value(&self, kind_id: u16) -> bool {
        kind_id == self.arrow_function
            || kind_id == self.function_expression
            || kind_id == self.generator_function
    }
}

/// Returns the lazily initialized [`TsKindIds`] table for the TypeScript grammar.
#[must_use]
pub(crate) fn kinds_ts() -> &'static TsKindIds {
    static KINDS: OnceLock<TsKindIds> = OnceLock::new();
    KINDS.get_or_init(|| TsKindIds::init(&language_typescript()))
}

/// Returns the lazily initialized [`TsKindIds`] table for the TSX grammar.
#[must_use]
pub(crate) fn kinds_tsx() -> &'static TsKindIds {
    static KINDS: OnceLock<TsKindIds> = OnceLock::new();
    KINDS.get_or_init(|| TsKindIds::init(&language_tsx()))
}

/// Cached numeric `tree-sitter-typescript` / `tree-sitter-tsx` field IDs for fast traversal.
#[derive(Debug, Clone, Copy)]
pub(crate) struct TsFieldIds {
    /// Cached `alias` field ID.
    pub(crate) alias: u16,
    /// Cached `alternative` field ID.
    pub(crate) alternative: u16,
    /// Cached `arguments` field ID.
    pub(crate) arguments: u16,
    /// Cached `argument` field ID (`unary_expression`).
    pub(crate) argument: u16,
    /// Cached `index` field ID (`subscript_expression`).
    pub(crate) index: u16,
    /// Cached `body` field ID.
    pub(crate) body: u16,
    /// Cached `condition` field ID.
    pub(crate) condition: u16,
    /// Cached `consequence` field ID.
    pub(crate) consequence: u16,
    /// Cached `constraint` field ID.
    pub(crate) constraint: u16,
    /// Cached `constructor` field ID.
    pub(crate) constructor: u16,
    /// Cached `declaration` field ID.
    pub(crate) declaration: u16,
    /// Cached `function` field ID.
    pub(crate) function: u16,
    /// Cached `key` field ID.
    pub(crate) key: u16,
    /// Cached `left` field ID.
    pub(crate) left: u16,
    /// Cached `name` field ID.
    pub(crate) name: u16,
    /// Cached `object` field ID.
    pub(crate) object: u16,
    /// Cached `operator` field ID.
    pub(crate) operator: u16,
    /// Cached `parameter` field ID.
    pub(crate) parameter: u16,
    /// Cached `parameters` field ID.
    pub(crate) parameters: u16,
    /// Cached `pattern` field ID.
    pub(crate) pattern: u16,
    /// Cached `property` field ID.
    pub(crate) property: u16,
    /// Cached `return_type` field ID.
    pub(crate) return_type: u16,
    /// Cached `right` field ID.
    pub(crate) right: u16,
    /// Cached `source` field ID.
    pub(crate) source: u16,
    /// Cached `type` field ID.
    pub(crate) type_: u16,
    /// Cached `type_arguments` field ID.
    pub(crate) type_arguments: u16,
    /// Cached `type_parameters` field ID.
    pub(crate) type_parameters: u16,
    /// Cached `value` field ID.
    pub(crate) value: u16,
}

impl TsFieldIds {
    /// Resolves every grammar field ID against `lang`.
    fn init(lang: &Language) -> Self {
        let field = |name: &str| lang.field_id_for_name(name).map_or(0, NonZeroU16::get);
        Self {
            alias: field("alias"),
            alternative: field("alternative"),
            arguments: field("arguments"),
            argument: field("argument"),
            index: field("index"),
            body: field("body"),
            condition: field("condition"),
            consequence: field("consequence"),
            constraint: field("constraint"),
            constructor: field("constructor"),
            declaration: field("declaration"),
            function: field("function"),
            key: field("key"),
            left: field("left"),
            name: field("name"),
            object: field("object"),
            operator: field("operator"),
            parameter: field("parameter"),
            parameters: field("parameters"),
            pattern: field("pattern"),
            property: field("property"),
            return_type: field("return_type"),
            right: field("right"),
            source: field("source"),
            type_: field("type"),
            type_arguments: field("type_arguments"),
            type_parameters: field("type_parameters"),
            value: field("value"),
        }
    }
}

/// Returns the lazily initialized [`TsFieldIds`] table for the TypeScript grammar.
#[must_use]
pub(crate) fn fields_ts() -> &'static TsFieldIds {
    static FIELDS: OnceLock<TsFieldIds> = OnceLock::new();
    FIELDS.get_or_init(|| TsFieldIds::init(&language_typescript()))
}

/// Returns the lazily initialized [`TsFieldIds`] table for the TSX grammar.
#[must_use]
pub(crate) fn fields_tsx() -> &'static TsFieldIds {
    static FIELDS: OnceLock<TsFieldIds> = OnceLock::new();
    FIELDS.get_or_init(|| TsFieldIds::init(&language_tsx()))
}

#[cfg(test)]
mod tests {
    use super::{TsFieldIds, TsKindIds, fields_ts, fields_tsx, kinds_ts, kinds_tsx};

    fn assert_nonzero(grammar: &str, label: &str, ids: &[(&str, u16)]) {
        let zeros: Vec<&str> = ids
            .iter()
            .filter_map(|&(name, id)| (id == 0).then_some(name))
            .collect();
        assert!(
            zeros.is_empty(),
            "{grammar} returned 0 for {label}: {zeros:?}"
        );
    }

    #[expect(
        clippy::too_many_lines,
        reason = "flat assertion table for cached kind IDs"
    )]
    fn verify_kinds(grammar: &str, ks: &TsKindIds) {
        assert_nonzero(
            grammar,
            "kind_ids (1)",
            &[
                ("abstract_class_declaration", ks.abstract_class_declaration),
                ("abstract_method_signature", ks.abstract_method_signature),
                ("accessibility_modifier", ks.accessibility_modifier),
                ("ambient_declaration", ks.ambient_declaration),
                ("arguments", ks.arguments),
                ("array", ks.array),
                ("array_pattern", ks.array_pattern),
                ("array_type", ks.array_type),
                ("arrow_function", ks.arrow_function),
                ("as_expression", ks.as_expression),
                ("asserts_annotation", ks.asserts_annotation),
                ("assignment_expression", ks.assignment_expression),
                ("assignment_pattern", ks.assignment_pattern),
                (
                    "augmented_assignment_expression",
                    ks.augmented_assignment_expression,
                ),
                ("await_expression", ks.await_expression),
                ("binary_expression", ks.binary_expression),
                ("break_statement", ks.break_statement),
                ("call_expression", ks.call_expression),
                ("call_signature", ks.call_signature),
                ("class", ks.class),
                ("class_declaration", ks.class_declaration),
                ("class_heritage", ks.class_heritage),
                ("class_static_block", ks.class_static_block),
                ("decorator", ks.decorator),
                ("unary_expression", ks.unary_expression),
                ("import", ks.import_kw),
                ("comment", ks.comment),
                ("conditional_type", ks.conditional_type),
                ("constraint", ks.constraint),
                ("construct_signature", ks.construct_signature),
                ("constructor_type", ks.constructor_type),
                ("continue_statement", ks.continue_statement),
                ("debugger_statement", ks.debugger_statement),
                ("empty_statement", ks.empty_statement),
                ("enum_declaration", ks.enum_declaration),
                ("escape_sequence", ks.escape_sequence),
                ("export_clause", ks.export_clause),
                ("export_statement", ks.export_statement),
                ("expression_statement", ks.expression_statement),
                ("extends_clause", ks.extends_clause),
                ("extends_type_clause", ks.extends_type_clause),
                ("false", ks.false_kw),
                ("for_in_statement", ks.for_in_statement),
                ("function_declaration", ks.function_declaration),
                ("function_expression", ks.function_expression),
                ("function_signature", ks.function_signature),
                ("function_type", ks.function_type),
                ("generator_function", ks.generator_function),
                (
                    "generator_function_declaration",
                    ks.generator_function_declaration,
                ),
                ("generic_type", ks.generic_type),
                ("identifier", ks.identifier),
                ("if_statement", ks.if_statement),
                ("implements_clause", ks.implements_clause),
                ("import_clause", ks.import_clause),
                ("import_specifier", ks.import_specifier),
                ("import_statement", ks.import_statement),
                ("index_signature", ks.index_signature),
                ("infer_type", ks.infer_type),
                ("interface_declaration", ks.interface_declaration),
                ("internal_module", ks.internal_module),
                ("intersection_type", ks.intersection_type),
            ],
        );
        assert_nonzero(
            grammar,
            "kind_ids (2)",
            &[
                ("lexical_declaration", ks.lexical_declaration),
                ("literal_type", ks.literal_type),
                ("lookup_type", ks.lookup_type),
                ("mapped_type_clause", ks.mapped_type_clause),
                ("member_expression", ks.member_expression),
                ("method_definition", ks.method_definition),
                ("method_signature", ks.method_signature),
                ("module", ks.module),
                ("named_imports", ks.named_imports),
                ("namespace_export", ks.namespace_export),
                ("namespace_import", ks.namespace_import),
                ("nested_type_identifier", ks.nested_type_identifier),
                ("new_expression", ks.new_expression),
                ("non_null_expression", ks.non_null_expression),
                ("null", ks.null_kw),
                ("number", ks.number),
                ("object", ks.object),
                ("object_assignment_pattern", ks.object_assignment_pattern),
                ("object_pattern", ks.object_pattern),
                ("object_type", ks.object_type),
                ("optional_parameter", ks.optional_parameter),
                ("optional_type", ks.optional_type),
                ("pair", ks.pair),
                ("pair_pattern", ks.pair_pattern),
                ("parenthesized_expression", ks.parenthesized_expression),
                ("parenthesized_type", ks.parenthesized_type),
                ("predefined_type", ks.predefined_type),
                (
                    "private_property_identifier",
                    ks.private_property_identifier,
                ),
                ("property_identifier", ks.property_identifier),
                ("property_signature", ks.property_signature),
                ("public_field_definition", ks.public_field_definition),
                ("readonly_type", ks.readonly_type),
                ("regex", ks.regex),
                ("required_parameter", ks.required_parameter),
                ("rest_pattern", ks.rest_pattern),
                ("rest_type", ks.rest_type),
                ("return_statement", ks.return_statement),
                ("satisfies_expression", ks.satisfies_expression),
                (
                    "shorthand_property_identifier",
                    ks.shorthand_property_identifier,
                ),
                (
                    "shorthand_property_identifier_pattern",
                    ks.shorthand_property_identifier_pattern,
                ),
                ("spread_element", ks.spread_element),
                ("statement_block", ks.statement_block),
                ("string", ks.string),
                ("string_fragment", ks.string_fragment),
                ("subscript_expression", ks.subscript_expression),
                ("super", ks.super_kw),
                ("template_literal_type", ks.template_literal_type),
                ("ternary_expression", ks.ternary_expression),
                ("this", ks.this_kw),
                ("true", ks.true_kw),
                ("tuple_type", ks.tuple_type),
                ("type_alias_declaration", ks.type_alias_declaration),
                ("type_annotation", ks.type_annotation),
                ("type_arguments", ks.type_arguments),
                ("type_identifier", ks.type_identifier),
                ("type_parameter", ks.type_parameter),
                ("type_predicate", ks.type_predicate),
                ("type_query", ks.type_query),
                ("undefined", ks.undefined_kw),
                ("union_type", ks.union_type),
                ("variable_declaration", ks.variable_declaration),
                ("variable_declarator", ks.variable_declarator),
                ("&&", ks.op_and),
                ("||", ks.op_or),
                ("??", ks.op_nullish),
                ("instanceof", ks.op_instanceof),
            ],
        );
    }

    fn verify_fields(grammar: &str, fs: &TsFieldIds) {
        assert_nonzero(
            grammar,
            "field_ids",
            &[
                ("alias", fs.alias),
                ("alternative", fs.alternative),
                ("arguments", fs.arguments),
                ("argument", fs.argument),
                ("index", fs.index),
                ("body", fs.body),
                ("condition", fs.condition),
                ("consequence", fs.consequence),
                ("constraint", fs.constraint),
                ("constructor", fs.constructor),
                ("declaration", fs.declaration),
                ("function", fs.function),
                ("key", fs.key),
                ("left", fs.left),
                ("name", fs.name),
                ("object", fs.object),
                ("operator", fs.operator),
                ("parameter", fs.parameter),
                ("parameters", fs.parameters),
                ("pattern", fs.pattern),
                ("property", fs.property),
                ("return_type", fs.return_type),
                ("right", fs.right),
                ("source", fs.source),
                ("type", fs.type_),
                ("type_arguments", fs.type_arguments),
                ("type_parameters", fs.type_parameters),
                ("value", fs.value),
            ],
        );
    }

    #[test]
    fn all_cached_ts_and_tsx_kind_ids_are_nonzero() {
        verify_kinds("tree-sitter-typescript", kinds_ts());
        verify_kinds("tree-sitter-tsx", kinds_tsx());
        assert_ne!(
            kinds_tsx().jsx_text,
            u16::MAX,
            "tree-sitter-tsx should define jsx_text"
        );
    }

    #[test]
    fn all_cached_ts_and_tsx_field_ids_are_nonzero() {
        verify_fields("tree-sitter-typescript", fields_ts());
        verify_fields("tree-sitter-tsx", fields_tsx());
    }

    use core::num::NonZeroU16;

    type Snapshot = (u16, u16, usize, usize, u32, u32, bool, bool, bool, usize);

    fn collect_ts(lang: &super::Language, source: &str) -> Vec<Snapshot> {
        let mut parser = tree_sitter::Parser::new();
        let Ok(()) = parser.set_language(lang) else {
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

    fn collect_seated(tsx: bool, source: &str) -> (bool, Vec<Snapshot>) {
        let visit = |tree: &seated_tree::SeatedTree<'_>| {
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
        };
        let res = if tsx {
            super::parse_with_tsx(source, visit)
        } else {
            super::parse_with_ts(source, visit)
        };
        res.unwrap_or((false, Vec::new()))
    }

    #[test]
    fn seated_tree_matches_tree_sitter_node_for_node_and_handles_syntax_errors() {
        let valid_ts = "
export interface Item { id: number; name: string; }
export function count(items: Item[]): number {
    return items.filter((item) => item.id > 0).length;
}
";
        let (used_fallback, seated_nodes) = collect_seated(false, valid_ts);
        assert!(
            !used_fallback,
            "valid TypeScript should use fast seated-tree path"
        );
        assert_eq!(
            seated_nodes,
            collect_ts(&crate::language_typescript(), valid_ts)
        );

        let valid_tsx = r#"
export function Badge({ label }: { label: string }) {
    return <span className="badge">{label}</span>;
}
"#;
        let (used_fallback_tsx, seated_tsx_nodes) = collect_seated(true, valid_tsx);
        assert!(
            !used_fallback_tsx,
            "valid TSX should use fast seated-tree path"
        );
        assert_eq!(
            seated_tsx_nodes,
            collect_ts(&crate::language_tsx(), valid_tsx)
        );

        let broken_ts = "export function broken( { const x = ; }";
        let (used_fallback_err, seated_err_nodes) = collect_seated(false, broken_ts);
        assert!(
            !used_fallback_err,
            "syntax-error TypeScript should recover natively in seated-tree"
        );
        assert_eq!(
            seated_err_nodes,
            collect_ts(&crate::language_typescript(), broken_ts)
        );
        assert!(
            seated_err_nodes.first().is_some_and(|root| root.8),
            "root should report has_error() == true on broken TypeScript"
        );
    }
}
