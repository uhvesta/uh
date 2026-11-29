//! Direct `seated-tree` node, reusable cursor, and cached integer `kind_id` / `field_id`
//! helpers for fast Zig AST traversal without per-node UTF-8 conversion, string field lookups,
//! or per-node `Vec` allocations.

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
    /// Per-thread reusable `seated-tree` parser configured for Zig.
    static ZIG_PARSER: RefCell<Option<SeatedParser>> = const { RefCell::new(None) };
}

/// Parses Zig source text into a [`SeatedTree`] using a thread-local [`SeatedParser`] and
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
    ZIG_PARSER.with(|cell| {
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
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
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

    /// Returns `true` if this node is a named grammar node.
    #[must_use]
    pub(crate) fn is_named(self) -> bool {
        self.0.is_named()
    }

    /// Creates a [`TreeCursor`] rooted at this node.
    #[must_use]
    pub(crate) fn walk(self) -> TreeCursor<'tree> {
        self.0.walk()
    }

    /// Returns the parent of this node, if any.
    #[must_use]
    pub(crate) fn parent(self) -> Option<Self> {
        self.0.parent().map(Self)
    }

    /// Returns the child associated with the given cached grammar field ID.
    #[must_use]
    pub(crate) fn child_by_field_id(self, field_id: u16) -> Option<Self> {
        self.0.child_by_field_id(field_id).map(Self)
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

/// Visits every child (named and anonymous) of `node` in order using a single [`TreeCursor`].
pub(crate) fn for_each_child<'tree>(node: AstNode<'tree>, mut visit: impl FnMut(AstNode<'tree>)) {
    let mut cursor = node.walk();
    if cursor.goto_first_child() {
        loop {
            visit(AstNode(cursor.node()));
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

/// Returns the first named child of `node` matching `pred`, if any.
#[must_use]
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

/// Returns the first named child of `node`, if any.
#[must_use]
pub(crate) fn first_named_child(node: AstNode<'_>) -> Option<AstNode<'_>> {
    find_named_child(node, |_child| true)
}

/// Returns the last named child of `node`, if any.
#[must_use]
pub(crate) fn last_named_child(node: AstNode<'_>) -> Option<AstNode<'_>> {
    let mut last = None;
    for_each_named_child(node, |child| {
        last = Some(child);
    });
    last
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

/// Fields extracted from a Zig `function_declaration` in a single cursor pass.
#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct FnParts<'tree> {
    /// Function `name` field.
    pub(crate) name: Option<AstNode<'tree>>,
    /// Return `type` field.
    pub(crate) return_type: Option<AstNode<'tree>>,
    /// `parameters` child.
    pub(crate) parameters: Option<AstNode<'tree>>,
    /// Function `body` field.
    pub(crate) body: Option<AstNode<'tree>>,
    /// Whether `pub` or `export` modifier is present.
    pub(crate) is_public: bool,
}

/// Extracts header, parameters, visibility, and body from a `function_declaration` in one pass.
#[must_use]
pub(crate) fn fn_parts(node: AstNode<'_>) -> FnParts<'_> {
    let ks = kinds();
    let fs = fields();
    let mut parts = FnParts::default();
    let mut cursor = node.walk();
    if cursor.goto_first_child() {
        loop {
            let raw = cursor.node();
            let fid = cursor.field_id().map_or(0, NonZeroU16::get);
            let kid = raw.kind_id();
            if fid == fs.name && parts.name.is_none() {
                parts.name = Some(AstNode(raw));
            } else if fid == fs.type_ && parts.return_type.is_none() {
                parts.return_type = Some(AstNode(raw));
            } else if fid == fs.body && parts.body.is_none() {
                parts.body = Some(AstNode(raw));
                break;
            } else if raw.is_named() && kid == ks.parameters && parts.parameters.is_none() {
                parts.parameters = Some(AstNode(raw));
            } else if kid == ks.pub_kw || kid == ks.export_kw {
                parts.is_public = true;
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

/// Parts extracted from a Zig `variable_declaration` in a single cursor pass.
#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct VarDeclParts<'tree> {
    /// Whether `const` or `var` keyword is present.
    pub(crate) is_decl: bool,
    /// Whether `pub` visibility modifier is present.
    pub(crate) is_pub: bool,
    /// First `identifier` named child (the declared name).
    pub(crate) name: Option<AstNode<'tree>>,
    /// Optional explicit `type` field.
    pub(crate) ty: Option<AstNode<'tree>>,
    /// Optional initializer expression after `=`.
    pub(crate) value: Option<AstNode<'tree>>,
}

/// Extracts modifiers, name, type, and initializer from a `variable_declaration` in one pass.
#[must_use]
pub(crate) fn var_decl_parts(node: AstNode<'_>) -> VarDeclParts<'_> {
    let ks = kinds();
    let fs = fields();
    let mut parts = VarDeclParts::default();
    let mut seen_eq = false;
    let mut cursor = node.walk();
    if cursor.goto_first_child() {
        loop {
            let raw = cursor.node();
            let kid = raw.kind_id();
            let fid = cursor.field_id().map_or(0, NonZeroU16::get);
            if fid == fs.type_ && parts.ty.is_none() {
                parts.ty = Some(AstNode(raw));
            }
            if raw.is_named() {
                if parts.name.is_none() && kid == ks.identifier {
                    parts.name = Some(AstNode(raw));
                }
                if seen_eq && parts.value.is_none() && kid != ks.comment && kid != ks.block_label {
                    parts.value = Some(AstNode(raw));
                }
            } else if kid == ks.const_kw || kid == ks.var_kw {
                parts.is_decl = true;
            } else if kid == ks.pub_kw {
                parts.is_pub = true;
            } else if kid == ks.eq_tok {
                seen_eq = true;
            } else {
                // Other punctuation or keyword.
            }
            if !cursor.goto_next_sibling() {
                break;
            }
        }
    }
    parts
}

/// Visits every non-comment argument of a `call_expression` (every named child other than
/// the `function` field) in a single cursor pass.
pub(crate) fn for_each_call_arg<'tree>(
    node: AstNode<'tree>,
    mut visit: impl FnMut(AstNode<'tree>),
) {
    let comment_kind = kinds().comment;
    let fn_field = fields().function;
    let mut cursor = node.walk();
    if cursor.goto_first_child() {
        loop {
            let fid = cursor.field_id().map_or(0, NonZeroU16::get);
            if fid != fn_field {
                let child = cursor.node();
                if child.is_named() && child.kind_id() != comment_kind {
                    visit(AstNode(child));
                }
            }
            if !cursor.goto_next_sibling() {
                break;
            }
        }
    }
}

/// Visits every non-comment argument of a `builtin_function` call in a single cursor pass.
pub(crate) fn for_each_builtin_arg<'tree>(
    node: AstNode<'tree>,
    mut visit: impl FnMut(AstNode<'tree>),
) {
    let ks = kinds();
    let Some(args) = find_named_child(node, |child| child.kind_id() == ks.arguments) else {
        return;
    };
    for_each_named_child(args, |child| {
        if child.kind_id() != ks.comment {
            visit(child);
        }
    });
}

/// Returns the first non-comment argument of a `builtin_function` call, if any.
#[must_use]
pub(crate) fn first_builtin_arg(node: AstNode<'_>) -> Option<AstNode<'_>> {
    let ks = kinds();
    let args = find_named_child(node, |child| child.kind_id() == ks.arguments)?;
    find_named_child(args, |child| child.kind_id() != ks.comment)
}

/// Cached numeric `tree-sitter-zig` symbol IDs for hot-loop dispatch and leaf pruning.
#[derive(Debug, Clone, Copy)]
pub(crate) struct ZigKindIds {
    /// Cached `address_space` kind ID.
    pub(crate) address_space: u16,
    /// Cached `arguments` kind ID.
    pub(crate) arguments: u16,
    /// Cached `array_type` kind ID.
    pub(crate) array_type: u16,
    /// Cached `binary_expression` kind ID.
    pub(crate) binary_expression: u16,
    /// Cached `block` kind ID.
    pub(crate) block: u16,
    /// Cached `block_expression` kind ID (optional, `u16::MAX` if absent).
    pub(crate) block_expression: u16,
    /// Cached `block_label` kind ID.
    pub(crate) block_label: u16,
    /// Cached `boolean` kind ID.
    pub(crate) boolean: u16,
    /// Cached `break_expression` kind ID.
    pub(crate) break_expression: u16,
    /// Cached `break_label` kind ID.
    pub(crate) break_label: u16,
    /// Cached `builtin_function` kind ID.
    pub(crate) builtin_function: u16,
    /// Cached `builtin_identifier` kind ID.
    pub(crate) builtin_identifier: u16,
    /// Cached `builtin_type` kind ID.
    pub(crate) builtin_type: u16,
    /// Cached `byte_alignment` kind ID.
    pub(crate) byte_alignment: u16,
    /// Cached `call_expression` kind ID.
    pub(crate) call_expression: u16,
    /// Cached `catch_expression` kind ID.
    pub(crate) catch_expression: u16,
    /// Cached `character` kind ID (optional, `u16::MAX` if absent).
    pub(crate) character: u16,
    /// Cached `comment` kind ID.
    pub(crate) comment: u16,
    /// Cached `comptime_expression` kind ID (optional, `u16::MAX` if absent).
    pub(crate) comptime_expression: u16,
    /// Cached `comptime_type_expression` kind ID (optional, `u16::MAX` if absent).
    pub(crate) comptime_type_expression: u16,
    /// Cached `container_field` kind ID.
    pub(crate) container_field: u16,
    /// Cached `dereference_expression` kind ID.
    pub(crate) dereference_expression: u16,
    /// Cached `else_clause` kind ID (optional, `u16::MAX` if absent).
    pub(crate) else_clause: u16,
    /// Cached `enum_declaration` kind ID.
    pub(crate) enum_declaration: u16,
    /// Cached `error_set_declaration` kind ID.
    pub(crate) error_set_declaration: u16,
    /// Cached `error_union_type` kind ID.
    pub(crate) error_union_type: u16,
    /// Cached `escape_sequence` kind ID (optional, `u16::MAX` if absent).
    pub(crate) escape_sequence: u16,
    /// Cached `expression_statement` kind ID (optional, `u16::MAX` if absent).
    pub(crate) expression_statement: u16,
    /// Cached `field_expression` kind ID.
    pub(crate) field_expression: u16,
    /// Cached `float` kind ID.
    pub(crate) float: u16,
    /// Cached `for_expression` kind ID (optional, `u16::MAX` if absent).
    pub(crate) for_expression: u16,
    /// Cached `for_statement` kind ID.
    pub(crate) for_statement: u16,
    /// Cached `function_declaration` kind ID.
    pub(crate) function_declaration: u16,
    /// Cached `function_signature` kind ID.
    pub(crate) function_signature: u16,
    /// Cached `identifier` kind ID.
    pub(crate) identifier: u16,
    /// Cached `if_expression` kind ID (optional, `u16::MAX` if absent).
    pub(crate) if_expression: u16,
    /// Cached `if_statement` kind ID.
    pub(crate) if_statement: u16,
    /// Cached `if_type_expression` kind ID (optional, `u16::MAX` if absent).
    pub(crate) if_type_expression: u16,
    /// Cached `index_expression` kind ID.
    pub(crate) index_expression: u16,
    /// Cached `integer` kind ID.
    pub(crate) integer: u16,
    /// Cached `labeled_statement` kind ID (optional, `u16::MAX` if absent).
    pub(crate) labeled_statement: u16,
    /// Cached `labeled_type_expression` kind ID (optional, `u16::MAX` if absent).
    pub(crate) labeled_type_expression: u16,
    /// Cached `multiline_string` kind ID (optional, `u16::MAX` if absent).
    pub(crate) multiline_string: u16,
    /// Cached `nosuspend_expression` kind ID (optional, `u16::MAX` if absent).
    pub(crate) nosuspend_expression: u16,
    /// Cached `null_coercion_expression` kind ID (optional, `u16::MAX` if absent).
    pub(crate) null_coercion_expression: u16,
    /// Cached `nullable_type` kind ID.
    pub(crate) nullable_type: u16,
    /// Cached `opaque_declaration` kind ID.
    pub(crate) opaque_declaration: u16,
    /// Cached `parameter` kind ID.
    pub(crate) parameter: u16,
    /// Cached `parameters` kind ID.
    pub(crate) parameters: u16,
    /// Cached `parenthesized_expression` kind ID.
    pub(crate) parenthesized_expression: u16,
    /// Cached `payload` kind ID.
    pub(crate) payload: u16,
    /// Cached `pointer_type` kind ID.
    pub(crate) pointer_type: u16,
    /// Cached `range_expression` kind ID.
    pub(crate) range_expression: u16,
    /// Cached `return_expression` kind ID.
    pub(crate) return_expression: u16,
    /// Cached `slice_type` kind ID.
    pub(crate) slice_type: u16,
    /// Cached `string` kind ID.
    pub(crate) string: u16,
    /// Cached `string_content` kind ID (optional, `u16::MAX` if absent).
    pub(crate) string_content: u16,
    /// Cached `struct_declaration` kind ID.
    pub(crate) struct_declaration: u16,
    /// Cached `struct_initializer` kind ID.
    pub(crate) struct_initializer: u16,
    /// Cached `switch_case` kind ID.
    pub(crate) switch_case: u16,
    /// Cached `switch_expression` kind ID.
    pub(crate) switch_expression: u16,
    /// Cached `test_declaration` kind ID.
    pub(crate) test_declaration: u16,
    /// Cached `try_expression` kind ID.
    pub(crate) try_expression: u16,
    /// Cached `unary_expression` kind ID.
    pub(crate) unary_expression: u16,
    /// Cached `union_declaration` kind ID.
    pub(crate) union_declaration: u16,
    /// Cached `variable_declaration` kind ID.
    pub(crate) variable_declaration: u16,
    /// Cached `while_expression` kind ID (optional, `u16::MAX` if absent).
    pub(crate) while_expression: u16,
    /// Cached `while_statement` kind ID.
    pub(crate) while_statement: u16,
    // Anonymous token kinds
    /// Cached anonymous `const` keyword kind ID.
    pub(crate) const_kw: u16,
    /// Cached anonymous `var` keyword kind ID.
    pub(crate) var_kw: u16,
    /// Cached anonymous `pub` keyword kind ID.
    pub(crate) pub_kw: u16,
    /// Cached anonymous `export` keyword kind ID.
    pub(crate) export_kw: u16,
    /// Cached anonymous `=` token kind ID.
    pub(crate) eq_tok: u16,
    /// Cached anonymous `=>` token kind ID.
    pub(crate) arrow_tok: u16,
    /// Cached anonymous `else` keyword kind ID.
    pub(crate) else_kw: u16,
    /// Cached anonymous `...` token kind ID.
    pub(crate) ellipsis_tok: u16,
}

impl ZigKindIds {
    /// Resolves every node kind ID against `tree-sitter-zig`.
    fn init() -> Self {
        let lang = language();
        let id = |name: &str| lang.id_for_node_kind(name, true);
        let anon = |name: &str| lang.id_for_node_kind(name, false);
        let opt_id = |name: &str| {
            let raw = lang.id_for_node_kind(name, true);
            if raw == 0 { u16::MAX } else { raw }
        };
        Self {
            address_space: id("address_space"),
            arguments: id("arguments"),
            array_type: id("array_type"),
            binary_expression: id("binary_expression"),
            block: id("block"),
            block_expression: opt_id("block_expression"),
            block_label: id("block_label"),
            boolean: id("boolean"),
            break_expression: id("break_expression"),
            break_label: id("break_label"),
            builtin_function: id("builtin_function"),
            builtin_identifier: id("builtin_identifier"),
            builtin_type: id("builtin_type"),
            byte_alignment: id("byte_alignment"),
            call_expression: id("call_expression"),
            catch_expression: id("catch_expression"),
            character: opt_id("character"),
            comment: id("comment"),
            comptime_expression: opt_id("comptime_expression"),
            comptime_type_expression: opt_id("comptime_type_expression"),
            container_field: id("container_field"),
            dereference_expression: id("dereference_expression"),
            else_clause: opt_id("else_clause"),
            enum_declaration: id("enum_declaration"),
            error_set_declaration: id("error_set_declaration"),
            error_union_type: id("error_union_type"),
            escape_sequence: opt_id("escape_sequence"),
            expression_statement: opt_id("expression_statement"),
            field_expression: id("field_expression"),
            float: id("float"),
            for_expression: opt_id("for_expression"),
            for_statement: id("for_statement"),
            function_declaration: id("function_declaration"),
            function_signature: id("function_signature"),
            identifier: id("identifier"),
            if_expression: opt_id("if_expression"),
            if_statement: id("if_statement"),
            if_type_expression: opt_id("if_type_expression"),
            index_expression: id("index_expression"),
            integer: id("integer"),
            labeled_statement: opt_id("labeled_statement"),
            labeled_type_expression: opt_id("labeled_type_expression"),
            multiline_string: opt_id("multiline_string"),
            nosuspend_expression: opt_id("nosuspend_expression"),
            null_coercion_expression: opt_id("null_coercion_expression"),
            nullable_type: id("nullable_type"),
            opaque_declaration: id("opaque_declaration"),
            parameter: id("parameter"),
            parameters: id("parameters"),
            parenthesized_expression: id("parenthesized_expression"),
            payload: id("payload"),
            pointer_type: id("pointer_type"),
            range_expression: id("range_expression"),
            return_expression: id("return_expression"),
            slice_type: id("slice_type"),
            string: id("string"),
            string_content: opt_id("string_content"),
            struct_declaration: id("struct_declaration"),
            struct_initializer: id("struct_initializer"),
            switch_case: id("switch_case"),
            switch_expression: id("switch_expression"),
            test_declaration: id("test_declaration"),
            try_expression: id("try_expression"),
            unary_expression: id("unary_expression"),
            union_declaration: id("union_declaration"),
            variable_declaration: id("variable_declaration"),
            while_expression: opt_id("while_expression"),
            while_statement: id("while_statement"),
            const_kw: anon("const"),
            var_kw: anon("var"),
            pub_kw: anon("pub"),
            export_kw: anon("export"),
            eq_tok: anon("="),
            arrow_tok: anon("=>"),
            else_kw: anon("else"),
            ellipsis_tok: anon("..."),
        }
    }

    /// Returns `true` for container declaration node kinds.
    #[must_use]
    pub(crate) const fn is_container_kind(&self, kind_id: u16) -> bool {
        kind_id == self.struct_declaration
            || kind_id == self.enum_declaration
            || kind_id == self.union_declaration
            || kind_id == self.opaque_declaration
            || kind_id == self.error_set_declaration
    }

    /// Returns `true` if `kind_id` is a leaf, literal, or comment node that can never contain
    /// declarations, calls, bindings, or nested containers.
    #[must_use]
    pub(crate) const fn is_walk_leaf(&self, kind_id: u16) -> bool {
        kind_id == self.identifier
            || kind_id == self.builtin_identifier
            || kind_id == self.builtin_type
            || kind_id == self.integer
            || kind_id == self.float
            || kind_id == self.boolean
            || kind_id == self.string
            || kind_id == self.multiline_string
            || kind_id == self.character
            || kind_id == self.comment
            || kind_id == self.block_label
            || kind_id == self.break_label
            || kind_id == self.string_content
            || kind_id == self.escape_sequence
    }
}

/// Returns the lazily initialized [`ZigKindIds`] table.
#[must_use]
pub(crate) fn kinds() -> &'static ZigKindIds {
    static KINDS: OnceLock<ZigKindIds> = OnceLock::new();
    KINDS.get_or_init(ZigKindIds::init)
}

/// Cached numeric `tree-sitter-zig` field IDs for fast traversal.
#[derive(Debug, Clone, Copy)]
pub(crate) struct ZigFieldIds {
    /// Cached `body` field ID.
    pub(crate) body: u16,
    /// Cached `condition` field ID.
    pub(crate) condition: u16,
    /// Cached `error` field ID.
    pub(crate) error: u16,
    /// Cached `function` field ID.
    pub(crate) function: u16,
    /// Cached `left` field ID.
    pub(crate) left: u16,
    /// Cached `member` field ID.
    pub(crate) member: u16,
    /// Cached `name` field ID.
    pub(crate) name: u16,
    /// Cached `object` field ID.
    pub(crate) object: u16,
    /// Cached `ok` field ID.
    pub(crate) ok: u16,
    /// Cached `operator` field ID.
    pub(crate) operator: u16,
    /// Cached `right` field ID.
    pub(crate) right: u16,
    /// Cached `type` field ID.
    pub(crate) type_: u16,
}

impl ZigFieldIds {
    /// Resolves every grammar field ID against `tree-sitter-zig`.
    fn init() -> Self {
        let lang = language();
        let field = |name: &str| lang.field_id_for_name(name).map_or(0, NonZeroU16::get);
        Self {
            body: field("body"),
            condition: field("condition"),
            error: field("error"),
            function: field("function"),
            left: field("left"),
            member: field("member"),
            name: field("name"),
            object: field("object"),
            ok: field("ok"),
            operator: field("operator"),
            right: field("right"),
            type_: field("type"),
        }
    }
}

/// Returns the lazily initialized [`ZigFieldIds`] table.
#[must_use]
pub(crate) fn fields() -> &'static ZigFieldIds {
    static FIELDS: OnceLock<ZigFieldIds> = OnceLock::new();
    FIELDS.get_or_init(ZigFieldIds::init)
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
            "tree-sitter-zig returned 0 for {label}: {zeros:?}"
        );
    }

    #[test]
    fn all_cached_kind_ids_are_nonzero() {
        let ks = kinds();
        assert_nonzero(
            "kind_ids (named)",
            &[
                ("address_space", ks.address_space),
                ("arguments", ks.arguments),
                ("array_type", ks.array_type),
                ("binary_expression", ks.binary_expression),
                ("block", ks.block),
                ("block_label", ks.block_label),
                ("boolean", ks.boolean),
                ("break_expression", ks.break_expression),
                ("break_label", ks.break_label),
                ("builtin_function", ks.builtin_function),
                ("builtin_identifier", ks.builtin_identifier),
                ("builtin_type", ks.builtin_type),
                ("byte_alignment", ks.byte_alignment),
                ("call_expression", ks.call_expression),
                ("catch_expression", ks.catch_expression),
                ("comment", ks.comment),
                ("container_field", ks.container_field),
                ("dereference_expression", ks.dereference_expression),
                ("enum_declaration", ks.enum_declaration),
                ("error_set_declaration", ks.error_set_declaration),
                ("error_union_type", ks.error_union_type),
                ("field_expression", ks.field_expression),
                ("float", ks.float),
                ("for_statement", ks.for_statement),
                ("function_declaration", ks.function_declaration),
                ("function_signature", ks.function_signature),
                ("identifier", ks.identifier),
                ("if_statement", ks.if_statement),
                ("index_expression", ks.index_expression),
                ("integer", ks.integer),
                ("nullable_type", ks.nullable_type),
                ("opaque_declaration", ks.opaque_declaration),
                ("parameter", ks.parameter),
                ("parameters", ks.parameters),
                ("parenthesized_expression", ks.parenthesized_expression),
                ("payload", ks.payload),
                ("pointer_type", ks.pointer_type),
                ("range_expression", ks.range_expression),
                ("return_expression", ks.return_expression),
                ("slice_type", ks.slice_type),
                ("string", ks.string),
                ("struct_declaration", ks.struct_declaration),
                ("struct_initializer", ks.struct_initializer),
                ("switch_case", ks.switch_case),
                ("switch_expression", ks.switch_expression),
                ("test_declaration", ks.test_declaration),
                ("try_expression", ks.try_expression),
                ("unary_expression", ks.unary_expression),
                ("union_declaration", ks.union_declaration),
                ("variable_declaration", ks.variable_declaration),
                ("while_statement", ks.while_statement),
            ],
        );
        assert_nonzero(
            "kind_ids (anon)",
            &[
                ("const", ks.const_kw),
                ("var", ks.var_kw),
                ("pub", ks.pub_kw),
                ("export", ks.export_kw),
                ("=", ks.eq_tok),
                ("=>", ks.arrow_tok),
                ("else", ks.else_kw),
                ("...", ks.ellipsis_tok),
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
                ("condition", fs.condition),
                ("error", fs.error),
                ("function", fs.function),
                ("left", fs.left),
                ("member", fs.member),
                ("name", fs.name),
                ("object", fs.object),
                ("ok", fs.ok),
                ("operator", fs.operator),
                ("right", fs.right),
                ("type", fs.type_),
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
        let valid_zig = r#"
const std = @import("std");

pub const Counter = struct {
    n: usize = 0,

    pub fn add(self: *Counter, x: usize) usize {
        self.n += x;
        return self.n;
    }
};
"#;
        let (used_fallback, seated_nodes) = collect_seated(valid_zig);
        assert!(!used_fallback, "valid Zig should use fast seated-tree path");
        assert_eq!(seated_nodes, collect_ts(valid_zig));

        let broken_zig = "pub fn broken( { const x = ; }";
        let (used_fallback_err, seated_err_nodes) = collect_seated(broken_zig);
        assert!(
            !used_fallback_err,
            "syntax-error Zig should recover natively in seated-tree"
        );
        assert_eq!(seated_err_nodes, collect_ts(broken_zig));
        assert!(
            seated_err_nodes.first().is_some_and(|root| root.8),
            "root should report has_error() == true on broken Zig"
        );
    }
}
