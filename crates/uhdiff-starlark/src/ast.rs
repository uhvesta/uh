//! Direct `seated-tree` node, reusable cursor, and cached integer `kind_id` / `field_id`
//! helpers for fast Starlark AST traversal without per-node UTF-8 conversion, string field
//! lookups, or O(n^2) indexed child access.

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
    /// Per-thread reusable `seated-tree` parser configured for Starlark.
    static STARLARK_PARSER: RefCell<Option<SeatedParser>> = const { RefCell::new(None) };
}

/// Parses Starlark source text into a [`SeatedTree`] using a thread-local [`SeatedParser`] and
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
    STARLARK_PARSER.with(|cell| {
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

    /// Returns the 0-based start byte offset of this node.
    #[must_use]
    pub(crate) fn start_byte(self) -> usize {
        self.0.start_byte()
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

/// Visits every non-comment named child of `node` in order using a single [`TreeCursor`].
pub(crate) fn for_each_child<'tree>(node: AstNode<'tree>, mut visit: impl FnMut(AstNode<'tree>)) {
    let comment_kind = kinds().comment;
    let mut cursor = node.walk();
    if cursor.goto_first_child() {
        loop {
            let child = cursor.node();
            if child.is_named() && child.kind_id() != comment_kind {
                visit(AstNode(child));
            }
            if !cursor.goto_next_sibling() {
                break;
            }
        }
    }
}

/// Visits every non-comment named child of the node currently focused by `cursor`, restoring
/// `cursor` to that parent node before returning.
pub(crate) fn for_each_child_cursor<'tree>(
    cursor: &mut TreeCursor<'tree>,
    mut visit: impl FnMut(&mut TreeCursor<'tree>),
) {
    let comment_kind = kinds().comment;
    if cursor.goto_first_child() {
        loop {
            let child = cursor.node();
            if child.is_named() && child.kind_id() != comment_kind {
                visit(cursor);
            }
            if !cursor.goto_next_sibling() {
                break;
            }
        }
        let _: bool = cursor.goto_parent();
    }
}

/// Returns the first non-comment named child of `node`, if any.
#[must_use]
pub(crate) fn first_child(node: AstNode<'_>) -> Option<AstNode<'_>> {
    let comment_kind = kinds().comment;
    let mut cursor = node.walk();
    if cursor.goto_first_child() {
        loop {
            let child = cursor.node();
            if child.is_named() && child.kind_id() != comment_kind {
                return Some(AstNode(child));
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

/// Extracts `(name, parameters, body)` from a `function_definition` in a single cursor pass.
#[must_use]
pub(crate) fn def_parts(
    def: AstNode<'_>,
) -> (
    Option<AstNode<'_>>,
    Option<AstNode<'_>>,
    Option<AstNode<'_>>,
) {
    let fs = fields();
    let mut name = None;
    let mut params = None;
    let mut body = None;
    let mut cursor = def.walk();
    if cursor.goto_first_child() {
        loop {
            let fid = cursor.field_id().map_or(0, NonZeroU16::get);
            if fid == fs.name && name.is_none() {
                name = Some(AstNode(cursor.node()));
            } else if fid == fs.parameters && params.is_none() {
                params = Some(AstNode(cursor.node()));
            } else if fid == fs.body && body.is_none() {
                body = Some(AstNode(cursor.node()));
                if name.is_some() && params.is_some() {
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
    (name, params, body)
}

/// Cached numeric `tree-sitter-python` symbol IDs for Starlark hot-loop dispatch.
#[derive(Debug, Clone, Copy)]
pub(crate) struct StarlarkKindIds {
    /// Cached `assignment` kind ID.
    pub(crate) assignment: u16,
    /// Cached `attribute` kind ID.
    pub(crate) attribute: u16,
    /// Cached `augmented_assignment` kind ID.
    pub(crate) augmented_assignment: u16,
    /// Cached `binary_operator` kind ID.
    pub(crate) binary_operator: u16,
    /// Cached `dictionary_comprehension` kind ID.
    pub(crate) dictionary_comprehension: u16,
    /// Cached `generator_expression` kind ID.
    pub(crate) generator_expression: u16,
    /// Cached `list_comprehension` kind ID.
    pub(crate) list_comprehension: u16,
    /// Cached `list_pattern` kind ID.
    pub(crate) list_pattern: u16,
    /// Cached `set_comprehension` kind ID.
    pub(crate) set_comprehension: u16,
    /// Cached `subscript` kind ID.
    pub(crate) subscript: u16,
    /// Cached `conditional_expression` kind ID.
    pub(crate) conditional_expression: u16,
    /// Cached `parenthesized_expression` kind ID.
    pub(crate) parenthesized_expression: u16,
    /// Cached `break_statement` kind ID.
    pub(crate) break_statement: u16,
    /// Cached `call` kind ID.
    pub(crate) call: u16,
    /// Cached `comment` kind ID.
    pub(crate) comment: u16,
    /// Cached `continue_statement` kind ID.
    pub(crate) continue_statement: u16,
    /// Cached `default_parameter` kind ID.
    pub(crate) default_parameter: u16,
    /// Cached `dictionary` kind ID.
    pub(crate) dictionary: u16,
    /// Cached `dictionary_splat_pattern` kind ID.
    pub(crate) dictionary_splat_pattern: u16,
    /// Cached `ellipsis` kind ID.
    pub(crate) ellipsis: u16,
    /// Cached `escape_sequence` kind ID.
    pub(crate) escape_sequence: u16,
    /// Cached `expression_statement` kind ID.
    pub(crate) expression_statement: u16,
    /// Cached `false` kind ID.
    pub(crate) false_kw: u16,
    /// Cached `float` kind ID.
    pub(crate) float: u16,
    /// Cached `for_in_clause` kind ID.
    pub(crate) for_in_clause: u16,
    /// Cached `for_statement` kind ID.
    pub(crate) for_statement: u16,
    /// Cached `function_definition` kind ID.
    pub(crate) function_definition: u16,
    /// Cached `identifier` kind ID.
    pub(crate) identifier: u16,
    /// Cached `integer` kind ID.
    pub(crate) integer: u16,
    /// Cached `keyword_argument` kind ID.
    pub(crate) keyword_argument: u16,
    /// Cached `lambda` kind ID.
    pub(crate) lambda: u16,
    /// Cached `list` kind ID.
    pub(crate) list: u16,
    /// Cached `list_splat_pattern` kind ID.
    pub(crate) list_splat_pattern: u16,
    /// Cached `none` kind ID.
    pub(crate) none_kw: u16,
    /// Cached `pair` kind ID.
    pub(crate) pair: u16,
    /// Cached `pass_statement` kind ID.
    pub(crate) pass_statement: u16,
    /// Cached `pattern_list` kind ID.
    pub(crate) pattern_list: u16,
    /// Cached `string` kind ID.
    pub(crate) string: u16,
    /// Cached `string_content` kind ID.
    pub(crate) string_content: u16,
    /// Cached `string_end` kind ID.
    pub(crate) string_end: u16,
    /// Cached `string_start` kind ID.
    pub(crate) string_start: u16,
    /// Cached `true` kind ID.
    pub(crate) true_kw: u16,
    /// Cached `tuple` kind ID.
    pub(crate) tuple: u16,
    /// Cached `tuple_pattern` kind ID.
    pub(crate) tuple_pattern: u16,
    /// Cached `typed_default_parameter` kind ID.
    pub(crate) typed_default_parameter: u16,
    /// Cached `typed_parameter` kind ID.
    pub(crate) typed_parameter: u16,
}

impl StarlarkKindIds {
    /// Resolves every named node kind ID against `tree-sitter-python`.
    fn init() -> Self {
        let lang = language();
        let id = |name: &str| lang.id_for_node_kind(name, true);
        Self {
            assignment: id("assignment"),
            attribute: id("attribute"),
            augmented_assignment: id("augmented_assignment"),
            binary_operator: id("binary_operator"),
            dictionary_comprehension: id("dictionary_comprehension"),
            generator_expression: id("generator_expression"),
            list_comprehension: id("list_comprehension"),
            list_pattern: id("list_pattern"),
            set_comprehension: id("set_comprehension"),
            subscript: id("subscript"),
            conditional_expression: id("conditional_expression"),
            parenthesized_expression: id("parenthesized_expression"),
            break_statement: id("break_statement"),
            call: id("call"),
            comment: id("comment"),
            continue_statement: id("continue_statement"),
            default_parameter: id("default_parameter"),
            dictionary: id("dictionary"),
            dictionary_splat_pattern: id("dictionary_splat_pattern"),
            ellipsis: id("ellipsis"),
            escape_sequence: id("escape_sequence"),
            expression_statement: id("expression_statement"),
            false_kw: id("false"),
            float: id("float"),
            for_in_clause: id("for_in_clause"),
            for_statement: id("for_statement"),
            function_definition: id("function_definition"),
            identifier: id("identifier"),
            integer: id("integer"),
            keyword_argument: id("keyword_argument"),
            lambda: id("lambda"),
            list: id("list"),
            list_splat_pattern: id("list_splat_pattern"),
            none_kw: id("none"),
            pair: id("pair"),
            pass_statement: id("pass_statement"),
            pattern_list: id("pattern_list"),
            string: id("string"),
            string_content: id("string_content"),
            string_end: id("string_end"),
            string_start: id("string_start"),
            true_kw: id("true"),
            tuple: id("tuple"),
            tuple_pattern: id("tuple_pattern"),
            typed_default_parameter: id("typed_default_parameter"),
            typed_parameter: id("typed_parameter"),
        }
    }

    /// Returns `true` if `kind_id` is a leaf or no-call/no-binding node pruned during walks.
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
    /// nested expressions.
    #[must_use]
    pub(crate) fn is_plain_string(&self, node: AstNode<'_>, kind_id: u16, source: &str) -> bool {
        kind_id == self.string
            && source
                .as_bytes()
                .get(node.start_byte())
                .is_some_and(|&byte| byte == b'"' || byte == b'\'')
    }
}

/// Returns the lazily initialized [`StarlarkKindIds`] table.
#[must_use]
pub(crate) fn kinds() -> &'static StarlarkKindIds {
    static KINDS: OnceLock<StarlarkKindIds> = OnceLock::new();
    KINDS.get_or_init(StarlarkKindIds::init)
}

/// Cached numeric `tree-sitter-python` field IDs for Starlark traversal.
#[derive(Debug, Clone, Copy)]
pub(crate) struct StarlarkFieldIds {
    /// Cached `arguments` field ID.
    pub(crate) arguments: u16,
    /// Cached `attribute` field ID.
    pub(crate) attribute: u16,
    /// Cached `body` field ID.
    pub(crate) body: u16,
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
    /// Cached `parameters` field ID.
    pub(crate) parameters: u16,
    /// Cached `right` field ID.
    pub(crate) right: u16,
    /// Cached `value` field ID.
    pub(crate) value: u16,
}

impl StarlarkFieldIds {
    /// Resolves every grammar field ID against `tree-sitter-python`.
    fn init() -> Self {
        let lang = language();
        let field = |name: &str| lang.field_id_for_name(name).map_or(0, NonZeroU16::get);
        Self {
            arguments: field("arguments"),
            attribute: field("attribute"),
            body: field("body"),
            function: field("function"),
            key: field("key"),
            left: field("left"),
            name: field("name"),
            object: field("object"),
            parameters: field("parameters"),
            right: field("right"),
            value: field("value"),
        }
    }
}

/// Returns the lazily initialized [`StarlarkFieldIds`] table.
#[must_use]
pub(crate) fn fields() -> &'static StarlarkFieldIds {
    static FIELDS: OnceLock<StarlarkFieldIds> = OnceLock::new();
    FIELDS.get_or_init(StarlarkFieldIds::init)
}

#[cfg(test)]
mod tests {
    use super::{fields, kinds};

    #[test]
    fn all_cached_kind_ids_are_nonzero() {
        let ks = kinds();
        let ids = [
            ("assignment", ks.assignment),
            ("attribute", ks.attribute),
            ("augmented_assignment", ks.augmented_assignment),
            ("binary_operator", ks.binary_operator),
            ("dictionary_comprehension", ks.dictionary_comprehension),
            ("generator_expression", ks.generator_expression),
            ("list_comprehension", ks.list_comprehension),
            ("list_pattern", ks.list_pattern),
            ("set_comprehension", ks.set_comprehension),
            ("subscript", ks.subscript),
            ("conditional_expression", ks.conditional_expression),
            ("parenthesized_expression", ks.parenthesized_expression),
            ("break_statement", ks.break_statement),
            ("call", ks.call),
            ("comment", ks.comment),
            ("continue_statement", ks.continue_statement),
            ("default_parameter", ks.default_parameter),
            ("dictionary", ks.dictionary),
            ("dictionary_splat_pattern", ks.dictionary_splat_pattern),
            ("ellipsis", ks.ellipsis),
            ("escape_sequence", ks.escape_sequence),
            ("expression_statement", ks.expression_statement),
            ("false", ks.false_kw),
            ("float", ks.float),
            ("for_in_clause", ks.for_in_clause),
            ("for_statement", ks.for_statement),
            ("function_definition", ks.function_definition),
            ("identifier", ks.identifier),
            ("integer", ks.integer),
            ("keyword_argument", ks.keyword_argument),
            ("lambda", ks.lambda),
            ("list", ks.list),
            ("list_splat_pattern", ks.list_splat_pattern),
            ("none", ks.none_kw),
            ("pair", ks.pair),
            ("pass_statement", ks.pass_statement),
            ("pattern_list", ks.pattern_list),
            ("string", ks.string),
            ("string_content", ks.string_content),
            ("string_end", ks.string_end),
            ("string_start", ks.string_start),
            ("true", ks.true_kw),
            ("tuple", ks.tuple),
            ("tuple_pattern", ks.tuple_pattern),
            ("typed_default_parameter", ks.typed_default_parameter),
            ("typed_parameter", ks.typed_parameter),
        ];
        let zeros: Vec<&str> = ids
            .into_iter()
            .filter_map(|(name, id)| (id == 0).then_some(name))
            .collect();
        assert!(
            zeros.is_empty(),
            "tree-sitter-python returned 0 for kind_ids: {zeros:?}"
        );
    }

    #[test]
    fn all_cached_field_ids_are_nonzero() {
        let fs = fields();
        let ids = [
            ("arguments", fs.arguments),
            ("attribute", fs.attribute),
            ("body", fs.body),
            ("function", fs.function),
            ("key", fs.key),
            ("left", fs.left),
            ("name", fs.name),
            ("object", fs.object),
            ("parameters", fs.parameters),
            ("right", fs.right),
            ("value", fs.value),
        ];
        let zeros: Vec<&str> = ids
            .into_iter()
            .filter_map(|(name, id)| (id == 0).then_some(name))
            .collect();
        assert!(
            zeros.is_empty(),
            "tree-sitter-python returned 0 for field_ids: {zeros:?}"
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
        let valid_bzl = r#"
load("//tools:defs.bzl", "helper")

def _impl(ctx):
    return helper(ctx.label)

my_rule = rule(implementation = _impl)
"#;
        let (used_fallback, seated_nodes) = collect_seated(valid_bzl);
        assert!(
            !used_fallback,
            "valid Starlark should use fast seated-tree path"
        );
        assert_eq!(seated_nodes, collect_ts(valid_bzl));

        let broken_bzl = "def broken(:\n    return = +\n";
        let (used_fallback_err, seated_err_nodes) = collect_seated(broken_bzl);
        assert!(
            !used_fallback_err,
            "syntax-error Starlark should recover natively in seated-tree"
        );
        assert_eq!(seated_err_nodes, collect_ts(broken_bzl));
        assert!(
            seated_err_nodes.first().is_some_and(|root| root.8),
            "root should report has_error() == true on broken Starlark"
        );
    }
}
