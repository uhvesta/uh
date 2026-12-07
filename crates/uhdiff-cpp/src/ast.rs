//! Direct `seated-tree` node, reusable cursor, and cached integer `kind_id` / `field_id`
//! helpers for fast C/C++ AST traversal without per-node UTF-8 conversion, string field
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
    /// Per-thread reusable `seated-tree` parser configured for C/C++.
    static CPP_PARSER: RefCell<Option<SeatedParser>> = const { RefCell::new(None) };
}

/// Parses C/C++ source text into a [`SeatedTree`] using a thread-local [`SeatedParser`] and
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
    CPP_PARSER.with(|cell| {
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

    /// Returns the 1-based start line of this node (avoids computing end line).
    #[must_use]
    pub(crate) fn start_line(self) -> u32 {
        self.0.start_line()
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

/// Cached numeric `tree-sitter-cpp` symbol IDs for hot-loop dispatch and leaf pruning.
#[derive(Debug, Clone, Copy)]
pub(crate) struct CppKindIds {
    /// Cached `alias_declaration` kind ID.
    pub(crate) alias_declaration: u16,
    /// Cached `argument_list` kind ID.
    pub(crate) argument_list: u16,
    /// Cached `array_declarator` kind ID.
    pub(crate) array_declarator: u16,
    /// Cached `attributed_declarator` kind ID.
    pub(crate) attributed_declarator: u16,
    /// Cached `auto` kind ID.
    pub(crate) auto_kw: u16,
    /// Cached `base_class_clause` kind ID.
    pub(crate) base_class_clause: u16,
    /// Cached `break_statement` kind ID.
    pub(crate) break_statement: u16,
    /// Cached `call_expression` kind ID.
    pub(crate) call_expression: u16,
    /// Cached `cast_expression` kind ID.
    pub(crate) cast_expression: u16,
    /// Cached `catch_clause` kind ID.
    pub(crate) catch_clause: u16,
    /// Cached `char_literal` kind ID.
    pub(crate) char_literal: u16,
    /// Cached `class_specifier` kind ID.
    pub(crate) class_specifier: u16,
    /// Cached `comment` kind ID.
    pub(crate) comment: u16,
    /// Cached `compound_literal_expression` kind ID.
    pub(crate) compound_literal_expression: u16,
    /// Cached `compound_statement` kind ID.
    pub(crate) compound_statement: u16,
    /// Cached `conditional_expression` kind ID.
    pub(crate) conditional_expression: u16,
    /// Cached `continue_statement` kind ID.
    pub(crate) continue_statement: u16,
    /// Cached `declaration` kind ID.
    pub(crate) declaration: u16,
    /// Cached `declaration_list` kind ID.
    pub(crate) declaration_list: u16,
    /// Cached `delete_method_clause` kind ID.
    pub(crate) delete_method_clause: u16,
    /// Cached `dependent_type` kind ID.
    pub(crate) dependent_type: u16,
    /// Cached `enum_specifier` kind ID.
    pub(crate) enum_specifier: u16,
    /// Cached `enumerator_list` kind ID.
    pub(crate) enumerator_list: u16,
    /// Cached `escape_sequence` kind ID.
    pub(crate) escape_sequence: u16,
    /// Cached `export_declaration` kind ID.
    pub(crate) export_declaration: u16,
    /// Cached `false` kind ID.
    pub(crate) false_kw: u16,
    /// Cached `field_declaration` kind ID.
    pub(crate) field_declaration: u16,
    /// Cached `field_declaration_list` kind ID.
    pub(crate) field_declaration_list: u16,
    /// Cached `field_expression` kind ID.
    pub(crate) field_expression: u16,
    /// Cached `field_identifier` kind ID.
    pub(crate) field_identifier: u16,
    /// Cached `field_initializer` kind ID.
    pub(crate) field_initializer: u16,
    /// Cached `field_initializer_list` kind ID.
    pub(crate) field_initializer_list: u16,
    /// Cached `for_range_loop` kind ID.
    pub(crate) for_range_loop: u16,
    /// Cached `friend_declaration` kind ID.
    pub(crate) friend_declaration: u16,
    /// Cached `function_declarator` kind ID.
    pub(crate) function_declarator: u16,
    /// Cached `function_definition` kind ID.
    pub(crate) function_definition: u16,
    /// Cached `goto_statement` kind ID.
    pub(crate) goto_statement: u16,
    /// Cached `identifier` kind ID.
    pub(crate) identifier: u16,
    /// Cached `init_declarator` kind ID.
    pub(crate) init_declarator: u16,
    /// Cached `initializer_list` kind ID.
    pub(crate) initializer_list: u16,
    /// Cached `lambda_expression` kind ID.
    pub(crate) lambda_expression: u16,
    /// Cached `linkage_specification` kind ID.
    pub(crate) linkage_specification: u16,
    /// Cached `namespace_alias_definition` kind ID.
    pub(crate) namespace_alias_definition: u16,
    /// Cached `namespace_definition` kind ID.
    pub(crate) namespace_definition: u16,
    /// Cached `namespace_identifier` kind ID.
    pub(crate) namespace_identifier: u16,
    /// Cached `new_expression` kind ID.
    pub(crate) new_expression: u16,
    /// Cached `null` kind ID.
    pub(crate) null_kw: u16,
    /// Cached `number_literal` kind ID.
    pub(crate) number_literal: u16,
    /// Cached `operator_cast` kind ID.
    pub(crate) operator_cast: u16,
    /// Cached `optional_parameter_declaration` kind ID.
    pub(crate) optional_parameter_declaration: u16,
    /// Cached `optional_type_parameter_declaration` kind ID.
    pub(crate) optional_type_parameter_declaration: u16,
    /// Cached `parameter_declaration` kind ID.
    pub(crate) parameter_declaration: u16,
    /// Cached `parameter_pack_expansion` kind ID.
    pub(crate) parameter_pack_expansion: u16,
    /// Cached `parenthesized_declarator` kind ID.
    pub(crate) parenthesized_declarator: u16,
    /// Cached `parenthesized_expression` kind ID.
    pub(crate) parenthesized_expression: u16,
    /// Cached `pointer_declarator` kind ID.
    pub(crate) pointer_declarator: u16,
    /// Cached `pointer_expression` kind ID.
    pub(crate) pointer_expression: u16,
    /// Cached `preproc_def` kind ID.
    pub(crate) preproc_def: u16,
    /// Cached `preproc_elif` kind ID.
    pub(crate) preproc_elif: u16,
    /// Cached `preproc_else` kind ID.
    pub(crate) preproc_else: u16,
    /// Cached `preproc_function_def` kind ID.
    pub(crate) preproc_function_def: u16,
    /// Cached `preproc_if` kind ID.
    pub(crate) preproc_if: u16,
    /// Cached `preproc_ifdef` kind ID.
    pub(crate) preproc_ifdef: u16,
    /// Cached `preproc_include` kind ID.
    pub(crate) preproc_include: u16,
    /// Cached `primitive_type` kind ID.
    pub(crate) primitive_type: u16,
    /// Cached `qualified_field_identifier` kind ID.
    pub(crate) qualified_field_identifier: u16,
    /// Cached `qualified_identifier` kind ID.
    pub(crate) qualified_identifier: u16,
    /// Cached `raw_string_literal` kind ID.
    pub(crate) raw_string_literal: u16,
    /// Cached `reference_declarator` kind ID.
    pub(crate) reference_declarator: u16,
    /// Cached `statement_identifier` kind ID.
    pub(crate) statement_identifier: u16,
    /// Cached `storage_class_specifier` kind ID.
    pub(crate) storage_class_specifier: u16,
    /// Cached `string_content` kind ID.
    pub(crate) string_content: u16,
    /// Cached `string_literal` kind ID.
    pub(crate) string_literal: u16,
    /// Cached `struct_specifier` kind ID.
    pub(crate) struct_specifier: u16,
    /// Cached `subscript_expression` kind ID.
    pub(crate) subscript_expression: u16,
    /// Cached `template_argument_list` kind ID.
    pub(crate) template_argument_list: u16,
    /// Cached `template_declaration` kind ID.
    pub(crate) template_declaration: u16,
    /// Cached `template_function` kind ID.
    pub(crate) template_function: u16,
    /// Cached `template_method` kind ID.
    pub(crate) template_method: u16,
    /// Cached `template_parameter_list` kind ID.
    pub(crate) template_parameter_list: u16,
    /// Cached `template_type` kind ID.
    pub(crate) template_type: u16,
    /// Cached `this` kind ID.
    pub(crate) this_kw: u16,
    /// Cached `trailing_return_type` kind ID.
    pub(crate) trailing_return_type: u16,
    /// Cached `translation_unit` kind ID.
    pub(crate) translation_unit: u16,
    /// Cached `true` kind ID.
    pub(crate) true_kw: u16,
    /// Cached `type_definition` kind ID.
    pub(crate) type_definition: u16,
    /// Cached `type_descriptor` kind ID.
    pub(crate) type_descriptor: u16,
    /// Cached `type_identifier` kind ID.
    pub(crate) type_identifier: u16,
    /// Cached `type_parameter_declaration` kind ID.
    pub(crate) type_parameter_declaration: u16,
    /// Cached `type_qualifier` kind ID.
    pub(crate) type_qualifier: u16,
    /// Cached `union_specifier` kind ID.
    pub(crate) union_specifier: u16,
    /// Cached `using_declaration` kind ID.
    pub(crate) using_declaration: u16,
    /// Cached `using_directive` kind ID (`u16::MAX` when merged into `using_declaration`).
    pub(crate) using_directive: u16,
    /// Cached `variadic_parameter_declaration` kind ID.
    pub(crate) variadic_parameter_declaration: u16,
    /// Cached `variadic_type_parameter_declaration` kind ID.
    pub(crate) variadic_type_parameter_declaration: u16,
    /// Cached `virtual_specifier` kind ID.
    pub(crate) virtual_specifier: u16,
}

impl CppKindIds {
    /// Resolves every named node kind ID against `tree-sitter-cpp`.
    #[expect(
        clippy::too_many_lines,
        reason = "flat table initializer for cached tree-sitter-cpp kind IDs"
    )]
    fn init() -> Self {
        let lang = language();
        let id = |name: &str| lang.id_for_node_kind(name, true);
        let opt_id = |name: &str| {
            let raw = lang.id_for_node_kind(name, true);
            if raw == 0 { u16::MAX } else { raw }
        };
        Self {
            alias_declaration: id("alias_declaration"),
            argument_list: id("argument_list"),
            array_declarator: id("array_declarator"),
            attributed_declarator: id("attributed_declarator"),
            auto_kw: id("auto"),
            base_class_clause: id("base_class_clause"),
            break_statement: id("break_statement"),
            call_expression: id("call_expression"),
            cast_expression: id("cast_expression"),
            catch_clause: id("catch_clause"),
            char_literal: id("char_literal"),
            class_specifier: id("class_specifier"),
            comment: id("comment"),
            compound_literal_expression: id("compound_literal_expression"),
            compound_statement: id("compound_statement"),
            conditional_expression: id("conditional_expression"),
            continue_statement: id("continue_statement"),
            declaration: id("declaration"),
            declaration_list: id("declaration_list"),
            delete_method_clause: id("delete_method_clause"),
            dependent_type: id("dependent_type"),
            enum_specifier: id("enum_specifier"),
            enumerator_list: id("enumerator_list"),
            escape_sequence: id("escape_sequence"),
            export_declaration: opt_id("export_declaration"),
            false_kw: id("false"),
            field_declaration: id("field_declaration"),
            field_declaration_list: id("field_declaration_list"),
            field_expression: id("field_expression"),
            field_identifier: id("field_identifier"),
            field_initializer: id("field_initializer"),
            field_initializer_list: id("field_initializer_list"),
            for_range_loop: id("for_range_loop"),
            friend_declaration: id("friend_declaration"),
            function_declarator: id("function_declarator"),
            function_definition: id("function_definition"),
            goto_statement: id("goto_statement"),
            identifier: id("identifier"),
            init_declarator: id("init_declarator"),
            initializer_list: id("initializer_list"),
            lambda_expression: id("lambda_expression"),
            linkage_specification: id("linkage_specification"),
            namespace_alias_definition: id("namespace_alias_definition"),
            namespace_definition: id("namespace_definition"),
            namespace_identifier: id("namespace_identifier"),
            new_expression: id("new_expression"),
            null_kw: id("null"),
            number_literal: id("number_literal"),
            operator_cast: id("operator_cast"),
            optional_parameter_declaration: id("optional_parameter_declaration"),
            optional_type_parameter_declaration: id("optional_type_parameter_declaration"),
            parameter_declaration: id("parameter_declaration"),
            parameter_pack_expansion: id("parameter_pack_expansion"),
            parenthesized_declarator: id("parenthesized_declarator"),
            parenthesized_expression: id("parenthesized_expression"),
            pointer_declarator: id("pointer_declarator"),
            pointer_expression: id("pointer_expression"),
            preproc_def: id("preproc_def"),
            preproc_elif: id("preproc_elif"),
            preproc_else: id("preproc_else"),
            preproc_function_def: id("preproc_function_def"),
            preproc_if: id("preproc_if"),
            preproc_ifdef: id("preproc_ifdef"),
            preproc_include: id("preproc_include"),
            primitive_type: id("primitive_type"),
            qualified_field_identifier: opt_id("qualified_field_identifier"),
            qualified_identifier: id("qualified_identifier"),
            raw_string_literal: id("raw_string_literal"),
            reference_declarator: id("reference_declarator"),
            statement_identifier: id("statement_identifier"),
            storage_class_specifier: id("storage_class_specifier"),
            string_content: id("string_content"),
            string_literal: id("string_literal"),
            struct_specifier: id("struct_specifier"),
            subscript_expression: id("subscript_expression"),
            template_argument_list: id("template_argument_list"),
            template_declaration: id("template_declaration"),
            template_function: id("template_function"),
            template_method: id("template_method"),
            template_parameter_list: id("template_parameter_list"),
            template_type: id("template_type"),
            this_kw: id("this"),
            trailing_return_type: id("trailing_return_type"),
            translation_unit: id("translation_unit"),
            true_kw: id("true"),
            type_definition: id("type_definition"),
            type_descriptor: id("type_descriptor"),
            type_identifier: id("type_identifier"),
            type_parameter_declaration: id("type_parameter_declaration"),
            type_qualifier: id("type_qualifier"),
            union_specifier: id("union_specifier"),
            using_declaration: id("using_declaration"),
            using_directive: opt_id("using_directive"),
            variadic_parameter_declaration: id("variadic_parameter_declaration"),
            variadic_type_parameter_declaration: id("variadic_type_parameter_declaration"),
            virtual_specifier: id("virtual_specifier"),
        }
    }

    /// Returns `true` if `kind_id` is a leaf or literal node that can never contain a call,
    /// local declaration, lambda, or nested record during body walks.
    #[must_use]
    pub(crate) const fn is_walk_leaf(&self, kind_id: u16) -> bool {
        kind_id == self.identifier
            || kind_id == self.field_identifier
            || kind_id == self.type_identifier
            || kind_id == self.namespace_identifier
            || kind_id == self.number_literal
            || kind_id == self.string_literal
            || kind_id == self.raw_string_literal
            || kind_id == self.char_literal
            || kind_id == self.comment
            || kind_id == self.primitive_type
            || kind_id == self.true_kw
            || kind_id == self.false_kw
            || kind_id == self.null_kw
            || kind_id == self.this_kw
            || kind_id == self.auto_kw
            || kind_id == self.break_statement
            || kind_id == self.continue_statement
            || kind_id == self.goto_statement
            || kind_id == self.statement_identifier
            || kind_id == self.storage_class_specifier
            || kind_id == self.type_qualifier
            || kind_id == self.virtual_specifier
            || kind_id == self.escape_sequence
            || kind_id == self.string_content
            || kind_id == self.preproc_include
            || kind_id == self.preproc_def
            || kind_id == self.preproc_function_def
            || kind_id == self.using_declaration
            || kind_id == self.using_directive
            || kind_id == self.namespace_alias_definition
    }
}

/// Returns the lazily initialized [`CppKindIds`] table.
#[must_use]
pub(crate) fn kinds() -> &'static CppKindIds {
    static KINDS: OnceLock<CppKindIds> = OnceLock::new();
    KINDS.get_or_init(CppKindIds::init)
}

/// Cached numeric `tree-sitter-cpp` field IDs for fast traversal.
#[derive(Debug, Clone, Copy)]
pub(crate) struct CppFieldIds {
    /// Cached `abstract_declarator` field ID.
    pub(crate) abstract_declarator: u16,
    /// Cached `alternative` field ID.
    pub(crate) alternative: u16,
    /// Cached `argument` field ID.
    pub(crate) argument: u16,
    /// Cached `arguments` field ID.
    pub(crate) arguments: u16,
    /// Cached `body` field ID.
    pub(crate) body: u16,
    /// Cached `consequence` field ID.
    pub(crate) consequence: u16,
    /// Cached `declarator` field ID.
    pub(crate) declarator: u16,
    /// Cached `default_value` field ID.
    pub(crate) default_value: u16,
    /// Cached `field` field ID.
    pub(crate) field: u16,
    /// Cached `function` field ID.
    pub(crate) function: u16,
    /// Cached `index` field ID (0 if unused by this grammar version).
    pub(crate) index: u16,
    /// Cached `indices` field ID.
    pub(crate) indices: u16,
    /// Cached `name` field ID.
    pub(crate) name: u16,
    /// Cached `parameters` field ID.
    pub(crate) parameters: u16,
    /// Cached `path` field ID.
    pub(crate) path: u16,
    /// Cached `right` field ID.
    pub(crate) right: u16,
    /// Cached `type` field ID.
    pub(crate) type_: u16,
    /// Cached `value` field ID.
    pub(crate) value: u16,
}

impl CppFieldIds {
    /// Resolves every grammar field ID against `tree-sitter-cpp`.
    fn init() -> Self {
        let lang = language();
        let field = |name: &str| lang.field_id_for_name(name).map_or(0, NonZeroU16::get);
        Self {
            abstract_declarator: field("abstract_declarator"),
            alternative: field("alternative"),
            argument: field("argument"),
            arguments: field("arguments"),
            body: field("body"),
            consequence: field("consequence"),
            declarator: field("declarator"),
            default_value: field("default_value"),
            field: field("field"),
            function: field("function"),
            index: field("index"),
            indices: field("indices"),
            name: field("name"),
            parameters: field("parameters"),
            path: field("path"),
            right: field("right"),
            type_: field("type"),
            value: field("value"),
        }
    }
}

/// Returns the lazily initialized [`CppFieldIds`] table.
#[must_use]
pub(crate) fn fields() -> &'static CppFieldIds {
    static FIELDS: OnceLock<CppFieldIds> = OnceLock::new();
    FIELDS.get_or_init(CppFieldIds::init)
}

#[cfg(test)]
mod tests {
    use super::{fields, kinds};

    fn assert_nonzero(label: &str, ids: &[(&str, u16)]) {
        let zeros: Vec<&str> = ids
            .iter()
            .filter_map(|&(name, id)| (id == 0).then_some(name))
            .collect();
        assert!(
            zeros.is_empty(),
            "tree-sitter-cpp returned 0 for {label}: {zeros:?}"
        );
    }

    #[test]
    fn all_cached_kind_ids_are_nonzero() {
        let ks = kinds();
        assert_nonzero(
            "kind_ids (1)",
            &[
                ("alias_declaration", ks.alias_declaration),
                ("argument_list", ks.argument_list),
                ("array_declarator", ks.array_declarator),
                ("attributed_declarator", ks.attributed_declarator),
                ("auto", ks.auto_kw),
                ("base_class_clause", ks.base_class_clause),
                ("break_statement", ks.break_statement),
                ("call_expression", ks.call_expression),
                ("cast_expression", ks.cast_expression),
                ("catch_clause", ks.catch_clause),
                ("char_literal", ks.char_literal),
                ("class_specifier", ks.class_specifier),
                ("comment", ks.comment),
                (
                    "compound_literal_expression",
                    ks.compound_literal_expression,
                ),
                ("compound_statement", ks.compound_statement),
                ("continue_statement", ks.continue_statement),
                ("declaration", ks.declaration),
                ("declaration_list", ks.declaration_list),
                ("delete_method_clause", ks.delete_method_clause),
                ("dependent_type", ks.dependent_type),
                ("enum_specifier", ks.enum_specifier),
                ("enumerator_list", ks.enumerator_list),
                ("escape_sequence", ks.escape_sequence),
                ("false", ks.false_kw),
                ("field_declaration", ks.field_declaration),
                ("field_declaration_list", ks.field_declaration_list),
                ("field_expression", ks.field_expression),
                ("field_identifier", ks.field_identifier),
                ("field_initializer", ks.field_initializer),
                ("field_initializer_list", ks.field_initializer_list),
                ("for_range_loop", ks.for_range_loop),
                ("friend_declaration", ks.friend_declaration),
                ("function_declarator", ks.function_declarator),
                ("function_definition", ks.function_definition),
                ("goto_statement", ks.goto_statement),
                ("identifier", ks.identifier),
                ("init_declarator", ks.init_declarator),
                ("initializer_list", ks.initializer_list),
                ("lambda_expression", ks.lambda_expression),
                ("linkage_specification", ks.linkage_specification),
                ("namespace_alias_definition", ks.namespace_alias_definition),
                ("namespace_definition", ks.namespace_definition),
                ("namespace_identifier", ks.namespace_identifier),
                ("new_expression", ks.new_expression),
                ("null", ks.null_kw),
            ],
        );
    }

    #[test]
    fn all_cached_kind_ids_part2_are_nonzero() {
        let ks = kinds();
        assert_nonzero(
            "kind_ids (2)",
            &[
                ("number_literal", ks.number_literal),
                ("operator_cast", ks.operator_cast),
                (
                    "optional_parameter_declaration",
                    ks.optional_parameter_declaration,
                ),
                (
                    "optional_type_parameter_declaration",
                    ks.optional_type_parameter_declaration,
                ),
                ("parameter_declaration", ks.parameter_declaration),
                ("parameter_pack_expansion", ks.parameter_pack_expansion),
                ("parenthesized_declarator", ks.parenthesized_declarator),
                ("parenthesized_expression", ks.parenthesized_expression),
                ("pointer_declarator", ks.pointer_declarator),
                ("pointer_expression", ks.pointer_expression),
                ("preproc_def", ks.preproc_def),
                ("preproc_elif", ks.preproc_elif),
                ("preproc_else", ks.preproc_else),
                ("preproc_function_def", ks.preproc_function_def),
                ("preproc_if", ks.preproc_if),
                ("preproc_ifdef", ks.preproc_ifdef),
                ("preproc_include", ks.preproc_include),
                ("primitive_type", ks.primitive_type),
                ("qualified_identifier", ks.qualified_identifier),
                ("raw_string_literal", ks.raw_string_literal),
                ("reference_declarator", ks.reference_declarator),
                ("statement_identifier", ks.statement_identifier),
                ("storage_class_specifier", ks.storage_class_specifier),
                ("string_content", ks.string_content),
                ("string_literal", ks.string_literal),
                ("struct_specifier", ks.struct_specifier),
                ("subscript_expression", ks.subscript_expression),
                ("template_argument_list", ks.template_argument_list),
                ("template_declaration", ks.template_declaration),
                ("template_function", ks.template_function),
                ("template_method", ks.template_method),
                ("template_parameter_list", ks.template_parameter_list),
                ("template_type", ks.template_type),
                ("this", ks.this_kw),
                ("trailing_return_type", ks.trailing_return_type),
                ("translation_unit", ks.translation_unit),
                ("true", ks.true_kw),
                ("type_definition", ks.type_definition),
                ("type_descriptor", ks.type_descriptor),
                ("type_identifier", ks.type_identifier),
                ("type_parameter_declaration", ks.type_parameter_declaration),
                ("type_qualifier", ks.type_qualifier),
                ("union_specifier", ks.union_specifier),
                ("using_declaration", ks.using_declaration),
                (
                    "variadic_parameter_declaration",
                    ks.variadic_parameter_declaration,
                ),
                (
                    "variadic_type_parameter_declaration",
                    ks.variadic_type_parameter_declaration,
                ),
                ("virtual_specifier", ks.virtual_specifier),
            ],
        );
    }

    #[test]
    fn all_cached_field_ids_are_nonzero() {
        let fs = fields();
        assert_nonzero(
            "field_ids",
            &[
                ("argument", fs.argument),
                ("arguments", fs.arguments),
                ("body", fs.body),
                ("declarator", fs.declarator),
                ("default_value", fs.default_value),
                ("field", fs.field),
                ("function", fs.function),
                ("indices", fs.indices),
                ("name", fs.name),
                ("parameters", fs.parameters),
                ("path", fs.path),
                ("right", fs.right),
                ("type", fs.type_),
                ("value", fs.value),
            ],
        );
    }

    use core::num::NonZeroU16;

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
        let valid_cpp = "
namespace demo {
class Counter {
public:
    int add(int x) {
        total_ += x;
        return total_;
    }
private:
    int total_ = 0;
};
}
";
        let (used_fallback, seated_nodes) = collect_seated(valid_cpp);
        assert!(!used_fallback, "valid C++ should use fast seated-tree path");
        assert_eq!(seated_nodes, collect_ts(valid_cpp));

        let broken_cpp = "namespace demo { int f( { return = ; } }";
        let (used_fallback_err, seated_err_nodes) = collect_seated(broken_cpp);
        assert!(
            !used_fallback_err,
            "syntax-error C++ should recover natively in seated-tree without C fallback"
        );
        assert_eq!(seated_err_nodes, collect_ts(broken_cpp));
        assert!(
            seated_err_nodes.first().is_some_and(|root| root.8),
            "root should report has_error() == true on broken C++"
        );
    }
}
