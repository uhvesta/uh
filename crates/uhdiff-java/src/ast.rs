//! Direct `seated-tree` node, reusable cursor, and cached integer `kind_id` / `field_id`
//! helpers for fast Java AST traversal without per-node UTF-8 conversion, string field lookups,
//! or cursor allocation.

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
    /// Per-thread reusable `seated-tree` parser configured for Java.
    static JAVA_PARSER: RefCell<Option<SeatedParser>> = const { RefCell::new(None) };
}

/// Parses Java source text into a [`SeatedTree`] using a thread-local [`SeatedParser`] and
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
    JAVA_PARSER.with(|cell| {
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
    pub(crate) fn start_byte(self) -> u32 {
        u32::try_from(self.0.start_byte()).unwrap_or(u32::MAX)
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

/// Fields extracted from a `variable_declarator` in a single cursor pass.
#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct VarDeclaratorParts<'tree> {
    /// Declarator `name` field.
    pub(crate) name: Option<AstNode<'tree>>,
    /// Whether a `dimensions` child is present (`int x[]`).
    pub(crate) has_dimensions: bool,
    /// Optional initializer `value` field.
    pub(crate) value: Option<AstNode<'tree>>,
}

/// Extracts `name`, `dimensions`, and `value` from a `variable_declarator` in one cursor pass.
#[must_use]
pub(crate) fn var_declarator_parts(decl: AstNode<'_>) -> VarDeclaratorParts<'_> {
    let fs = fields();
    let mut parts = VarDeclaratorParts::default();
    let mut cursor = decl.walk();
    if cursor.goto_first_child() {
        loop {
            let fid = cursor.field_id().map_or(0, NonZeroU16::get);
            if fid == fs.name && parts.name.is_none() {
                parts.name = Some(AstNode(cursor.node()));
            } else if fid == fs.dimensions {
                parts.has_dimensions = true;
            } else if fid == fs.value && parts.value.is_none() {
                parts.value = Some(AstNode(cursor.node()));
                break;
            } else {
                // Punctuation (`=`) or other child.
            }
            if !cursor.goto_next_sibling() {
                break;
            }
        }
    }
    parts
}

/// Fields extracted from an `enhanced_for_statement` in a single cursor pass.
#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct EnhancedForParts<'tree> {
    /// Loop variable `type` field.
    pub(crate) ty: Option<AstNode<'tree>>,
    /// Loop variable `name` field.
    pub(crate) name: Option<AstNode<'tree>>,
    /// Iterable `value` field.
    pub(crate) value: Option<AstNode<'tree>>,
    /// Loop `body` field.
    pub(crate) body: Option<AstNode<'tree>>,
}

/// Extracts `type`, `name`, `value`, and `body` from an `enhanced_for_statement` in one pass.
#[must_use]
pub(crate) fn enhanced_for_parts(node: AstNode<'_>) -> EnhancedForParts<'_> {
    let fs = fields();
    let mut parts = EnhancedForParts::default();
    let mut cursor = node.walk();
    if cursor.goto_first_child() {
        loop {
            let fid = cursor.field_id().map_or(0, NonZeroU16::get);
            if fid == fs.type_ && parts.ty.is_none() {
                parts.ty = Some(AstNode(cursor.node()));
            } else if fid == fs.name && parts.name.is_none() {
                parts.name = Some(AstNode(cursor.node()));
            } else if fid == fs.value && parts.value.is_none() {
                parts.value = Some(AstNode(cursor.node()));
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

/// Fields extracted from an `instanceof_expression` in a single cursor pass.
#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct InstanceofParts<'tree> {
    /// Tested expression (`left` field).
    pub(crate) left: Option<AstNode<'tree>>,
    /// Checked type (`right` field).
    pub(crate) right: Option<AstNode<'tree>>,
    /// Bound pattern variable (`name` field).
    pub(crate) name: Option<AstNode<'tree>>,
    /// Pattern (`pattern` field).
    pub(crate) pattern: Option<AstNode<'tree>>,
}

/// Extracts `left`, `right`, `name`, and `pattern` from an `instanceof_expression` in one pass.
#[must_use]
pub(crate) fn instanceof_parts(node: AstNode<'_>) -> InstanceofParts<'_> {
    let fs = fields();
    let mut parts = InstanceofParts::default();
    let mut cursor = node.walk();
    if cursor.goto_first_child() {
        loop {
            let fid = cursor.field_id().map_or(0, NonZeroU16::get);
            if fid == fs.left && parts.left.is_none() {
                parts.left = Some(AstNode(cursor.node()));
            } else if fid == fs.right && parts.right.is_none() {
                parts.right = Some(AstNode(cursor.node()));
            } else if fid == fs.name && parts.name.is_none() {
                parts.name = Some(AstNode(cursor.node()));
            } else if fid == fs.pattern && parts.pattern.is_none() {
                parts.pattern = Some(AstNode(cursor.node()));
            } else {
                // Keyword or modifier.
            }
            if !cursor.goto_next_sibling() {
                break;
            }
        }
    }
    parts
}

/// Fields extracted from a method or constructor declaration in a single cursor pass.
#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct CallableParts<'tree> {
    /// Optional `modifiers` child.
    pub(crate) modifiers: Option<AstNode<'tree>>,
    /// Optional `type_parameters` field.
    pub(crate) type_parameters: Option<AstNode<'tree>>,
    /// Optional return `type` field.
    pub(crate) return_type: Option<AstNode<'tree>>,
    /// Optional `name` field.
    pub(crate) name: Option<AstNode<'tree>>,
    /// Optional `parameters` field.
    pub(crate) parameters: Option<AstNode<'tree>>,
    /// Whether trailing array `dimensions` are present on the return type.
    pub(crate) has_dimensions: bool,
    /// Optional `body` field.
    pub(crate) body: Option<AstNode<'tree>>,
}

/// Extracts all header/body fields of a method or constructor declaration in one cursor pass.
#[must_use]
pub(crate) fn callable_parts(node: AstNode<'_>) -> CallableParts<'_> {
    let ks = kinds();
    let fs = fields();
    let mut parts = CallableParts::default();
    let mut cursor = node.walk();
    if cursor.goto_first_child() {
        loop {
            let raw = cursor.node();
            let fid = cursor.field_id().map_or(0, NonZeroU16::get);
            if fid == fs.type_parameters && parts.type_parameters.is_none() {
                parts.type_parameters = Some(AstNode(raw));
            } else if fid == fs.type_ && parts.return_type.is_none() {
                parts.return_type = Some(AstNode(raw));
            } else if fid == fs.name && parts.name.is_none() {
                parts.name = Some(AstNode(raw));
            } else if fid == fs.parameters && parts.parameters.is_none() {
                parts.parameters = Some(AstNode(raw));
            } else if fid == fs.dimensions {
                parts.has_dimensions = true;
            } else if fid == fs.body && parts.body.is_none() {
                parts.body = Some(AstNode(raw));
                break;
            } else if raw.is_named() && raw.kind_id() == ks.modifiers && parts.modifiers.is_none() {
                parts.modifiers = Some(AstNode(raw));
            } else {
                // Throws clause, punctuation, or comments.
            }
            if !cursor.goto_next_sibling() {
                break;
            }
        }
    }
    parts
}

/// Cached numeric `tree-sitter-java` symbol IDs for hot-loop dispatch without `from_utf8`.
#[derive(Debug, Clone, Copy)]
pub(crate) struct JavaKindIds {
    /// Cached `annotated_type` kind ID.
    pub(crate) annotated_type: u16,
    /// Cached `annotation` kind ID.
    pub(crate) annotation: u16,
    /// Cached `annotation_type_declaration` kind ID.
    pub(crate) annotation_type_declaration: u16,
    /// Cached `annotation_type_element_declaration` kind ID.
    pub(crate) annotation_type_element_declaration: u16,
    /// Cached `argument_list` kind ID.
    pub(crate) argument_list: u16,
    /// Cached `array_access` kind ID.
    pub(crate) array_access: u16,
    /// Cached `array_creation_expression` kind ID.
    pub(crate) array_creation_expression: u16,
    /// Cached `array_type` kind ID.
    pub(crate) array_type: u16,
    /// Cached `assignment_expression` kind ID.
    pub(crate) assignment_expression: u16,
    /// Cached `asterisk` kind ID.
    pub(crate) asterisk: u16,
    /// Cached `binary_expression` kind ID.
    pub(crate) binary_expression: u16,
    /// Cached `binary_integer_literal` kind ID.
    pub(crate) binary_integer_literal: u16,
    /// Cached `block` kind ID.
    pub(crate) block: u16,
    /// Cached `block_comment` kind ID.
    pub(crate) block_comment: u16,
    /// Cached `boolean_type` kind ID.
    pub(crate) boolean_type: u16,
    /// Cached `break_statement` kind ID.
    pub(crate) break_statement: u16,
    /// Cached `cast_expression` kind ID.
    pub(crate) cast_expression: u16,
    /// Cached `catch_clause` kind ID.
    pub(crate) catch_clause: u16,
    /// Cached `catch_formal_parameter` kind ID.
    pub(crate) catch_formal_parameter: u16,
    /// Cached `catch_type` kind ID.
    pub(crate) catch_type: u16,
    /// Cached `character_literal` kind ID.
    pub(crate) character_literal: u16,
    /// Cached `class_body` kind ID.
    pub(crate) class_body: u16,
    /// Cached `class_declaration` kind ID.
    pub(crate) class_declaration: u16,
    /// Cached `class_literal` kind ID.
    pub(crate) class_literal: u16,
    /// Cached `comment` kind ID (optional alias, `u16::MAX` if absent in grammar).
    pub(crate) comment: u16,
    /// Cached `compact_constructor_declaration` kind ID.
    pub(crate) compact_constructor_declaration: u16,
    /// Cached `constant_declaration` kind ID.
    pub(crate) constant_declaration: u16,
    /// Cached `constructor_declaration` kind ID.
    pub(crate) constructor_declaration: u16,
    /// Cached `continue_statement` kind ID.
    pub(crate) continue_statement: u16,
    /// Cached `decimal_floating_point_literal` kind ID.
    pub(crate) decimal_floating_point_literal: u16,
    /// Cached `decimal_integer_literal` kind ID.
    pub(crate) decimal_integer_literal: u16,
    /// Cached `dimensions` kind ID.
    pub(crate) dimensions: u16,
    /// Cached `dimensions_expr` kind ID.
    pub(crate) dimensions_expr: u16,
    /// Cached `enhanced_for_statement` kind ID.
    pub(crate) enhanced_for_statement: u16,
    /// Cached `enum_body_declarations` kind ID.
    pub(crate) enum_body_declarations: u16,
    /// Cached `enum_constant` kind ID.
    pub(crate) enum_constant: u16,
    /// Cached `enum_declaration` kind ID.
    pub(crate) enum_declaration: u16,
    /// Cached `explicit_constructor_invocation` kind ID.
    pub(crate) explicit_constructor_invocation: u16,
    /// Cached `extends_interfaces` kind ID.
    pub(crate) extends_interfaces: u16,
    /// Cached `false` kind ID.
    pub(crate) false_kw: u16,
    /// Cached `field_access` kind ID.
    pub(crate) field_access: u16,
    /// Cached `field_declaration` kind ID.
    pub(crate) field_declaration: u16,
    /// Cached `floating_point_type` kind ID.
    pub(crate) floating_point_type: u16,
    /// Cached `for_statement` kind ID.
    pub(crate) for_statement: u16,
    /// Cached `formal_parameter` kind ID.
    pub(crate) formal_parameter: u16,
    /// Cached `formal_parameters` kind ID.
    pub(crate) formal_parameters: u16,
    /// Cached `generic_type` kind ID.
    pub(crate) generic_type: u16,
    /// Cached `hex_floating_point_literal` kind ID.
    pub(crate) hex_floating_point_literal: u16,
    /// Cached `hex_integer_literal` kind ID.
    pub(crate) hex_integer_literal: u16,
    /// Cached `identifier` kind ID.
    pub(crate) identifier: u16,
    /// Cached `import_declaration` kind ID.
    pub(crate) import_declaration: u16,
    /// Cached `instanceof_expression` kind ID.
    pub(crate) instanceof_expression: u16,
    /// Cached `integral_type` kind ID.
    pub(crate) integral_type: u16,
    /// Cached `interface_declaration` kind ID.
    pub(crate) interface_declaration: u16,
    /// Cached `lambda_expression` kind ID.
    pub(crate) lambda_expression: u16,
    /// Cached `line_comment` kind ID.
    pub(crate) line_comment: u16,
    /// Cached `local_variable_declaration` kind ID.
    pub(crate) local_variable_declaration: u16,
    /// Cached `marker_annotation` kind ID.
    pub(crate) marker_annotation: u16,
    /// Cached `method_declaration` kind ID.
    pub(crate) method_declaration: u16,
    /// Cached `method_invocation` kind ID.
    pub(crate) method_invocation: u16,
    /// Cached `method_reference` kind ID.
    pub(crate) method_reference: u16,
    /// Cached `modifiers` kind ID.
    pub(crate) modifiers: u16,
    /// Cached `null_literal` kind ID.
    pub(crate) null_literal: u16,
    /// Cached `object_creation_expression` kind ID.
    pub(crate) object_creation_expression: u16,
    /// Cached `octal_integer_literal` kind ID.
    pub(crate) octal_integer_literal: u16,
    /// Cached `package_declaration` kind ID.
    pub(crate) package_declaration: u16,
    /// Cached `parenthesized_expression` kind ID.
    pub(crate) parenthesized_expression: u16,
    /// Cached `pattern` kind ID (optional, `u16::MAX` if absent in grammar).
    pub(crate) pattern: u16,
    /// Cached `record_declaration` kind ID.
    pub(crate) record_declaration: u16,
    /// Cached `return_statement` kind ID.
    pub(crate) return_statement: u16,
    /// Cached `record_pattern` kind ID.
    pub(crate) record_pattern: u16,
    /// Cached `record_pattern_body` kind ID.
    pub(crate) record_pattern_body: u16,
    /// Cached `record_pattern_component` kind ID.
    pub(crate) record_pattern_component: u16,
    /// Cached `resource` kind ID.
    pub(crate) resource: u16,
    /// Cached `scoped_identifier` kind ID.
    pub(crate) scoped_identifier: u16,
    /// Cached `scoped_type_identifier` kind ID.
    pub(crate) scoped_type_identifier: u16,
    /// Cached `spread_parameter` kind ID.
    pub(crate) spread_parameter: u16,
    /// Cached `static_initializer` kind ID.
    pub(crate) static_initializer: u16,
    /// Cached `string_literal` kind ID.
    pub(crate) string_literal: u16,
    /// Cached `super` kind ID.
    pub(crate) super_kw: u16,
    /// Cached `super_interfaces` kind ID.
    pub(crate) super_interfaces: u16,
    /// Cached `switch_block` kind ID.
    pub(crate) switch_block: u16,
    /// Cached `switch_block_statement_group` kind ID.
    pub(crate) switch_block_statement_group: u16,
    /// Cached `switch_rule` kind ID.
    pub(crate) switch_rule: u16,
    /// Cached `ternary_expression` kind ID.
    pub(crate) ternary_expression: u16,
    /// Cached `text_block` kind ID (optional, `u16::MAX` if absent in grammar).
    pub(crate) text_block: u16,
    /// Cached `this` kind ID.
    pub(crate) this_kw: u16,
    /// Cached `true` kind ID.
    pub(crate) true_kw: u16,
    /// Cached `try_with_resources_statement` kind ID.
    pub(crate) try_with_resources_statement: u16,
    /// Cached `type_arguments` kind ID.
    pub(crate) type_arguments: u16,
    /// Cached `type_bound` kind ID.
    pub(crate) type_bound: u16,
    /// Cached `type_identifier` kind ID.
    pub(crate) type_identifier: u16,
    /// Cached `type_list` kind ID.
    pub(crate) type_list: u16,
    /// Cached `type_parameter` kind ID.
    pub(crate) type_parameter: u16,
    /// Cached `type_pattern` kind ID.
    pub(crate) type_pattern: u16,
    /// Cached `unary_expression` kind ID.
    pub(crate) unary_expression: u16,
    /// Cached `update_expression` kind ID.
    pub(crate) update_expression: u16,
    /// Cached `variable_declarator` kind ID.
    pub(crate) variable_declarator: u16,
    /// Cached `void_type` kind ID.
    pub(crate) void_type: u16,
    /// Cached `wildcard` kind ID.
    pub(crate) wildcard: u16,
}

impl JavaKindIds {
    /// Resolves every named node kind ID against `tree-sitter-java`.
    #[expect(
        clippy::too_many_lines,
        reason = "flat table of cached tree-sitter-java node kind IDs"
    )]
    fn init() -> Self {
        let lang = language();
        let id = |name: &str| lang.id_for_node_kind(name, true);
        let opt_id = |name: &str| {
            let raw = lang.id_for_node_kind(name, true);
            if raw == 0 { u16::MAX - 1 } else { raw }
        };
        Self {
            annotated_type: id("annotated_type"),
            annotation: id("annotation"),
            annotation_type_declaration: id("annotation_type_declaration"),
            annotation_type_element_declaration: id("annotation_type_element_declaration"),
            argument_list: id("argument_list"),
            array_access: id("array_access"),
            array_creation_expression: id("array_creation_expression"),
            array_type: id("array_type"),
            assignment_expression: id("assignment_expression"),
            asterisk: id("asterisk"),
            binary_expression: id("binary_expression"),
            binary_integer_literal: id("binary_integer_literal"),
            block: id("block"),
            block_comment: id("block_comment"),
            boolean_type: id("boolean_type"),
            break_statement: id("break_statement"),
            cast_expression: id("cast_expression"),
            catch_clause: id("catch_clause"),
            catch_formal_parameter: id("catch_formal_parameter"),
            catch_type: id("catch_type"),
            character_literal: id("character_literal"),
            class_body: id("class_body"),
            class_declaration: id("class_declaration"),
            class_literal: id("class_literal"),
            comment: opt_id("comment"),
            compact_constructor_declaration: id("compact_constructor_declaration"),
            constant_declaration: id("constant_declaration"),
            constructor_declaration: id("constructor_declaration"),
            continue_statement: id("continue_statement"),
            decimal_floating_point_literal: id("decimal_floating_point_literal"),
            decimal_integer_literal: id("decimal_integer_literal"),
            dimensions: id("dimensions"),
            dimensions_expr: id("dimensions_expr"),
            enhanced_for_statement: id("enhanced_for_statement"),
            enum_body_declarations: id("enum_body_declarations"),
            enum_constant: id("enum_constant"),
            enum_declaration: id("enum_declaration"),
            explicit_constructor_invocation: id("explicit_constructor_invocation"),
            extends_interfaces: id("extends_interfaces"),
            false_kw: id("false"),
            field_access: id("field_access"),
            field_declaration: id("field_declaration"),
            floating_point_type: id("floating_point_type"),
            for_statement: id("for_statement"),
            formal_parameter: id("formal_parameter"),
            formal_parameters: id("formal_parameters"),
            generic_type: id("generic_type"),
            hex_floating_point_literal: id("hex_floating_point_literal"),
            hex_integer_literal: id("hex_integer_literal"),
            identifier: id("identifier"),
            import_declaration: id("import_declaration"),
            instanceof_expression: id("instanceof_expression"),
            integral_type: id("integral_type"),
            interface_declaration: id("interface_declaration"),
            lambda_expression: id("lambda_expression"),
            line_comment: id("line_comment"),
            local_variable_declaration: id("local_variable_declaration"),
            marker_annotation: id("marker_annotation"),
            method_declaration: id("method_declaration"),
            method_invocation: id("method_invocation"),
            method_reference: id("method_reference"),
            modifiers: id("modifiers"),
            null_literal: id("null_literal"),
            object_creation_expression: id("object_creation_expression"),
            octal_integer_literal: id("octal_integer_literal"),
            package_declaration: id("package_declaration"),
            parenthesized_expression: id("parenthesized_expression"),
            pattern: opt_id("pattern"),
            record_declaration: id("record_declaration"),
            return_statement: id("return_statement"),
            record_pattern: id("record_pattern"),
            record_pattern_body: id("record_pattern_body"),
            record_pattern_component: id("record_pattern_component"),
            resource: id("resource"),
            scoped_identifier: id("scoped_identifier"),
            scoped_type_identifier: id("scoped_type_identifier"),
            spread_parameter: id("spread_parameter"),
            static_initializer: id("static_initializer"),
            string_literal: id("string_literal"),
            super_kw: id("super"),
            super_interfaces: id("super_interfaces"),
            switch_block: id("switch_block"),
            switch_block_statement_group: id("switch_block_statement_group"),
            switch_rule: id("switch_rule"),
            ternary_expression: id("ternary_expression"),
            text_block: opt_id("text_block"),
            this_kw: id("this"),
            true_kw: id("true"),
            try_with_resources_statement: id("try_with_resources_statement"),
            type_arguments: id("type_arguments"),
            type_bound: id("type_bound"),
            type_identifier: id("type_identifier"),
            type_list: id("type_list"),
            type_parameter: id("type_parameter"),
            type_pattern: id("type_pattern"),
            unary_expression: id("unary_expression"),
            update_expression: id("update_expression"),
            variable_declarator: id("variable_declarator"),
            void_type: id("void_type"),
            wildcard: id("wildcard"),
        }
    }

    /// Returns `true` if `kind_id` is a Java comment node (`line_comment` or `block_comment`).
    #[must_use]
    pub(crate) const fn is_comment(&self, kind_id: u16) -> bool {
        kind_id == self.line_comment || kind_id == self.block_comment
    }

    /// Returns `true` if `kind_id` is a Java integer literal node.
    #[must_use]
    pub(crate) const fn is_int_literal(&self, kind_id: u16) -> bool {
        kind_id == self.decimal_integer_literal
            || kind_id == self.hex_integer_literal
            || kind_id == self.octal_integer_literal
            || kind_id == self.binary_integer_literal
    }

    /// Returns `true` if `kind_id` is a Java floating-point literal node.
    #[must_use]
    pub(crate) const fn is_float_literal(&self, kind_id: u16) -> bool {
        kind_id == self.decimal_floating_point_literal || kind_id == self.hex_floating_point_literal
    }

    /// Returns `true` if `kind_id` is a leaf/comment/literal/type/class-body node pruned during
    /// callable body walking.
    #[must_use]
    pub(crate) const fn is_walk_leaf(&self, kind_id: u16) -> bool {
        kind_id == self.identifier
            || kind_id == self.type_identifier
            || kind_id == self.string_literal
            || kind_id == self.text_block
            || kind_id == self.decimal_integer_literal
            || kind_id == self.hex_integer_literal
            || kind_id == self.octal_integer_literal
            || kind_id == self.binary_integer_literal
            || kind_id == self.decimal_floating_point_literal
            || kind_id == self.hex_floating_point_literal
            || kind_id == self.character_literal
            || kind_id == self.true_kw
            || kind_id == self.false_kw
            || kind_id == self.null_literal
            || kind_id == self.this_kw
            || kind_id == self.super_kw
            || kind_id == self.line_comment
            || kind_id == self.block_comment
            || kind_id == self.integral_type
            || kind_id == self.floating_point_type
            || kind_id == self.boolean_type
            || kind_id == self.void_type
            || kind_id == self.class_body
            || kind_id == self.modifiers
            || kind_id == self.break_statement
            || kind_id == self.continue_statement
            || kind_id == self.class_literal
            || kind_id == self.scoped_identifier
            || kind_id == self.scoped_type_identifier
            || kind_id == self.generic_type
            || kind_id == self.array_type
            || kind_id == self.type_arguments
            || kind_id == self.wildcard
            || kind_id == self.dimensions
            || kind_id == self.annotation
            || kind_id == self.marker_annotation
    }
}

/// Returns the lazily initialized [`JavaKindIds`] table.
#[must_use]
pub(crate) fn kinds() -> &'static JavaKindIds {
    static KINDS: OnceLock<JavaKindIds> = OnceLock::new();
    KINDS.get_or_init(JavaKindIds::init)
}

/// Cached numeric `tree-sitter-java` field IDs for `child_by_field_id` without string comparisons.
#[derive(Debug, Clone, Copy)]
pub(crate) struct JavaFieldIds {
    /// Cached `alternative` field ID.
    pub(crate) alternative: u16,
    /// Cached `arguments` field ID.
    pub(crate) arguments: u16,
    /// Cached `array` field ID.
    pub(crate) array: u16,
    /// Cached `body` field ID.
    pub(crate) body: u16,
    /// Cached `consequence` field ID.
    pub(crate) consequence: u16,
    /// Cached `constructor` field ID.
    pub(crate) constructor: u16,
    /// Cached `dimensions` field ID.
    pub(crate) dimensions: u16,
    /// Cached `element` field ID.
    pub(crate) element: u16,
    /// Cached `field` field ID.
    pub(crate) field: u16,
    /// Cached `left` field ID.
    pub(crate) left: u16,
    /// Cached `name` field ID.
    pub(crate) name: u16,
    /// Cached `object` field ID.
    pub(crate) object: u16,
    /// Cached `operand` field ID.
    pub(crate) operand: u16,
    /// Cached `operator` field ID.
    pub(crate) operator: u16,
    /// Cached `parameters` field ID.
    pub(crate) parameters: u16,
    /// Cached `pattern` field ID.
    pub(crate) pattern: u16,
    /// Cached `right` field ID.
    pub(crate) right: u16,
    /// Cached `scope` field ID.
    pub(crate) scope: u16,
    /// Cached `superclass` field ID.
    pub(crate) superclass: u16,
    /// Cached `type` field ID.
    pub(crate) type_: u16,
    /// Cached `type_parameters` field ID.
    pub(crate) type_parameters: u16,
    /// Cached `value` field ID.
    pub(crate) value: u16,
}

impl JavaFieldIds {
    /// Resolves every grammar field ID against `tree-sitter-java`.
    fn init() -> Self {
        let lang = language();
        let field = |name: &str| lang.field_id_for_name(name).map_or(0, NonZeroU16::get);
        Self {
            alternative: field("alternative"),
            arguments: field("arguments"),
            array: field("array"),
            body: field("body"),
            consequence: field("consequence"),
            constructor: field("constructor"),
            dimensions: field("dimensions"),
            element: field("element"),
            field: field("field"),
            left: field("left"),
            name: field("name"),
            object: field("object"),
            operand: field("operand"),
            operator: field("operator"),
            parameters: field("parameters"),
            pattern: field("pattern"),
            right: field("right"),
            scope: field("scope"),
            superclass: field("superclass"),
            type_: field("type"),
            type_parameters: field("type_parameters"),
            value: field("value"),
        }
    }
}

/// Returns the lazily initialized [`JavaFieldIds`] table.
#[must_use]
pub(crate) fn fields() -> &'static JavaFieldIds {
    static FIELDS: OnceLock<JavaFieldIds> = OnceLock::new();
    FIELDS.get_or_init(JavaFieldIds::init)
}

#[cfg(test)]
mod tests {
    use core::num::NonZeroU16;

    use super::{fields, kinds, parse_with};
    use crate::language;

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "flat table asserting every cached tree-sitter-java kind ID is nonzero"
    )]
    fn all_cached_kind_ids_are_nonzero() {
        let ks = kinds();
        let ids = [
            ("annotated_type", ks.annotated_type),
            ("annotation", ks.annotation),
            (
                "annotation_type_declaration",
                ks.annotation_type_declaration,
            ),
            (
                "annotation_type_element_declaration",
                ks.annotation_type_element_declaration,
            ),
            ("argument_list", ks.argument_list),
            ("array_access", ks.array_access),
            ("array_creation_expression", ks.array_creation_expression),
            ("array_type", ks.array_type),
            ("assignment_expression", ks.assignment_expression),
            ("asterisk", ks.asterisk),
            ("binary_expression", ks.binary_expression),
            ("binary_integer_literal", ks.binary_integer_literal),
            ("block", ks.block),
            ("block_comment", ks.block_comment),
            ("boolean_type", ks.boolean_type),
            ("break_statement", ks.break_statement),
            ("cast_expression", ks.cast_expression),
            ("catch_clause", ks.catch_clause),
            ("catch_formal_parameter", ks.catch_formal_parameter),
            ("catch_type", ks.catch_type),
            ("character_literal", ks.character_literal),
            ("class_body", ks.class_body),
            ("class_declaration", ks.class_declaration),
            ("class_literal", ks.class_literal),
            (
                "compact_constructor_declaration",
                ks.compact_constructor_declaration,
            ),
            ("constant_declaration", ks.constant_declaration),
            ("constructor_declaration", ks.constructor_declaration),
            ("continue_statement", ks.continue_statement),
            (
                "decimal_floating_point_literal",
                ks.decimal_floating_point_literal,
            ),
            ("decimal_integer_literal", ks.decimal_integer_literal),
            ("dimensions", ks.dimensions),
            ("dimensions_expr", ks.dimensions_expr),
            ("enhanced_for_statement", ks.enhanced_for_statement),
            ("enum_body_declarations", ks.enum_body_declarations),
            ("enum_constant", ks.enum_constant),
            ("enum_declaration", ks.enum_declaration),
            (
                "explicit_constructor_invocation",
                ks.explicit_constructor_invocation,
            ),
            ("extends_interfaces", ks.extends_interfaces),
            ("false", ks.false_kw),
            ("field_access", ks.field_access),
            ("field_declaration", ks.field_declaration),
            ("floating_point_type", ks.floating_point_type),
            ("for_statement", ks.for_statement),
            ("formal_parameter", ks.formal_parameter),
            ("formal_parameters", ks.formal_parameters),
            ("generic_type", ks.generic_type),
            ("hex_floating_point_literal", ks.hex_floating_point_literal),
            ("hex_integer_literal", ks.hex_integer_literal),
            ("identifier", ks.identifier),
            ("import_declaration", ks.import_declaration),
            ("instanceof_expression", ks.instanceof_expression),
            ("integral_type", ks.integral_type),
            ("interface_declaration", ks.interface_declaration),
            ("lambda_expression", ks.lambda_expression),
            ("line_comment", ks.line_comment),
            ("local_variable_declaration", ks.local_variable_declaration),
            ("marker_annotation", ks.marker_annotation),
            ("method_declaration", ks.method_declaration),
            ("method_invocation", ks.method_invocation),
            ("method_reference", ks.method_reference),
            ("modifiers", ks.modifiers),
            ("null_literal", ks.null_literal),
            ("object_creation_expression", ks.object_creation_expression),
            ("octal_integer_literal", ks.octal_integer_literal),
            ("package_declaration", ks.package_declaration),
            ("parenthesized_expression", ks.parenthesized_expression),
            ("record_declaration", ks.record_declaration),
            ("record_pattern", ks.record_pattern),
            ("record_pattern_body", ks.record_pattern_body),
            ("record_pattern_component", ks.record_pattern_component),
            ("resource", ks.resource),
            ("return_statement", ks.return_statement),
            ("scoped_identifier", ks.scoped_identifier),
            ("scoped_type_identifier", ks.scoped_type_identifier),
            ("spread_parameter", ks.spread_parameter),
            ("static_initializer", ks.static_initializer),
            ("string_literal", ks.string_literal),
            ("super", ks.super_kw),
            ("super_interfaces", ks.super_interfaces),
            ("switch_block", ks.switch_block),
            (
                "switch_block_statement_group",
                ks.switch_block_statement_group,
            ),
            ("switch_rule", ks.switch_rule),
            ("ternary_expression", ks.ternary_expression),
            ("this", ks.this_kw),
            ("true", ks.true_kw),
            (
                "try_with_resources_statement",
                ks.try_with_resources_statement,
            ),
            ("type_arguments", ks.type_arguments),
            ("type_bound", ks.type_bound),
            ("type_identifier", ks.type_identifier),
            ("type_list", ks.type_list),
            ("type_parameter", ks.type_parameter),
            ("type_pattern", ks.type_pattern),
            ("unary_expression", ks.unary_expression),
            ("update_expression", ks.update_expression),
            ("variable_declarator", ks.variable_declarator),
            ("void_type", ks.void_type),
            ("wildcard", ks.wildcard),
        ];
        let zeros: Vec<&str> = ids
            .into_iter()
            .filter_map(|(name, id)| (id == 0).then_some(name))
            .collect();
        assert!(
            zeros.is_empty(),
            "tree-sitter-java returned 0 for kind_ids: {zeros:?}"
        );
    }

    #[test]
    fn all_cached_field_ids_are_nonzero() {
        let fs = fields();
        let ids = [
            ("alternative", fs.alternative),
            ("arguments", fs.arguments),
            ("array", fs.array),
            ("body", fs.body),
            ("consequence", fs.consequence),
            ("constructor", fs.constructor),
            ("dimensions", fs.dimensions),
            ("element", fs.element),
            ("field", fs.field),
            ("left", fs.left),
            ("name", fs.name),
            ("object", fs.object),
            ("operand", fs.operand),
            ("operator", fs.operator),
            ("parameters", fs.parameters),
            ("pattern", fs.pattern),
            ("right", fs.right),
            ("scope", fs.scope),
            ("superclass", fs.superclass),
            ("type", fs.type_),
            ("type_parameters", fs.type_parameters),
            ("value", fs.value),
        ];
        let zeros: Vec<&str> = ids
            .into_iter()
            .filter_map(|(name, id)| (id == 0).then_some(name))
            .collect();
        assert!(
            zeros.is_empty(),
            "tree-sitter-java returned 0 for field_ids: {zeros:?}"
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
        let valid_java = r#"
package com.example.demo;

import java.util.List;

/** Sample class with generics, lambdas, records, and annotations. */
@SuppressWarnings("unchecked")
public class Sample<T extends Comparable<T>> {
    private final List<T> items;

    public Sample(List<T> items) {
        this.items = items;
    }

    public int count(String prefix) {
        int n = 0;
        for (T item : items) {
            if (item instanceof String s && s.startsWith(prefix)) {
                n++;
            }
        }
        return n;
    }
}
"#;
        let (used_fallback, seated_nodes) = collect_seated(valid_java);
        assert!(
            !used_fallback,
            "valid Java should use fast seated-tree path"
        );
        assert_eq!(seated_nodes, collect_ts(valid_java));

        let broken_java = "public class Broken { void f( { int x = ; } }";
        let (used_fallback_err, seated_err_nodes) = collect_seated(broken_java);
        assert!(
            !used_fallback_err,
            "syntax-error Java should recover natively in seated-tree"
        );
        assert_eq!(seated_err_nodes, collect_ts(broken_java));
        assert!(
            seated_err_nodes.first().is_some_and(|root| root.8),
            "root should report has_error() == true on broken Java"
        );
    }
}
