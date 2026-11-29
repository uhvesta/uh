//! Thin, safe, language-agnostic wrapper around `tree-sitter`.

#![expect(
    clippy::exhaustive_enums,
    clippy::exhaustive_structs,
    reason = "internal workspace data types matched and constructed across uhdiff crates"
)]

use core::cell::RefCell;
use core::error::Error;
use core::fmt;
use core::iter;
use serde::Serialize;
use tree_sitter::{Language, Node, Parser, Tree};

thread_local! {
    /// Per-thread reusable Tree-sitter parser, avoiding C `TSParser` allocation per file.
    static THREAD_LOCAL_PARSER: RefCell<(Option<Language>, Parser)> =
        RefCell::new((None, Parser::new()));
}

/// A 1-based line and 0-based byte span within a source file.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub struct Span {
    /// 0-based exclusive end byte offset.
    pub end_byte: u32,
    /// 1-based inclusive end line.
    pub end_line: u32,
    /// 0-based start byte offset.
    pub start_byte: u32,
    /// 1-based inclusive start line.
    pub start_line: u32,
}

impl Span {
    /// Creates a new [`Span`] from 1-based line numbers and 0-based byte offsets.
    #[must_use]
    pub const fn new(start_line: u32, end_line: u32, start_byte: u32, end_byte: u32) -> Self {
        Self {
            end_byte,
            end_line,
            start_byte,
            start_line,
        }
    }
}

/// Errors produced while configuring or running the Tree-sitter parser.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ParseError {
    /// The grammar ABI version is incompatible with the linked Tree-sitter runtime.
    LanguageVersionMismatch,
    /// Tree-sitter returned `None` instead of a syntax tree.
    ParseFailed,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::LanguageVersionMismatch => {
                f.write_str("tree-sitter language ABI version mismatch")
            }
            Self::ParseFailed => f.write_str("tree-sitter failed to produce a syntax tree"),
        }
    }
}

#[expect(
    clippy::missing_trait_methods,
    reason = "ParseError has no underlying source and description/cause are deprecated"
)]
impl Error for ParseError {}

/// Reusable Tree-sitter parser handle configured for a specific grammar (backed by a
/// thread-local `tree_sitter::Parser` to avoid per-file allocator churn).
pub struct SourceParser {
    /// Target Tree-sitter grammar.
    language: Language,
}

impl fmt::Debug for SourceParser {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SourceParser").finish_non_exhaustive()
    }
}

impl SourceParser {
    /// Creates a new parser handle validated against the given Tree-sitter `language`.
    ///
    /// # Errors
    ///
    /// Returns [`ParseError::LanguageVersionMismatch`] if the grammar ABI does not
    /// match the linked `tree-sitter` runtime.
    pub fn new(language: &Language) -> Result<Self, ParseError> {
        THREAD_LOCAL_PARSER.with(|cell| {
            let mut guard = cell.borrow_mut();
            if guard.0.as_ref() != Some(language) {
                guard
                    .1
                    .set_language(language)
                    .map_err(|_err| ParseError::LanguageVersionMismatch)?;
                guard.0 = Some(language.clone());
            }
            Ok(Self {
                language: language.clone(),
            })
        })
    }

    /// Parses a UTF-8 source string into a concrete syntax tree.
    ///
    /// # Errors
    ///
    /// Returns [`ParseError::ParseFailed`] if Tree-sitter does not return a tree.
    pub fn parse(&mut self, source: &str) -> Result<ParsedTree, ParseError> {
        THREAD_LOCAL_PARSER.with(|cell| {
            let mut guard = cell.borrow_mut();
            if guard.0.as_ref() != Some(&self.language) {
                guard
                    .1
                    .set_language(&self.language)
                    .map_err(|_err| ParseError::LanguageVersionMismatch)?;
                guard.0 = Some(self.language.clone());
            }
            let tree = guard.1.parse(source, None).ok_or(ParseError::ParseFailed)?;
            Ok(ParsedTree { tree })
        })
    }
}

/// An owned concrete syntax tree produced by [`SourceParser`].
#[derive(Debug)]
pub struct ParsedTree {
    /// Underlying owned Tree-sitter syntax tree.
    tree: Tree,
}

impl ParsedTree {
    /// Returns the root node of the parsed tree.
    #[must_use]
    pub fn root_node(&self) -> SyntaxNode<'_> {
        SyntaxNode {
            node: self.tree.root_node(),
        }
    }
}

/// A borrowed node within a [`ParsedTree`].
#[derive(Debug, Clone, Copy)]
pub struct SyntaxNode<'tree> {
    /// Underlying borrowed Tree-sitter node.
    node: Node<'tree>,
}

impl<'tree> SyntaxNode<'tree> {
    /// Returns the child associated with the given grammar field name.
    #[must_use]
    pub fn child_by_field_name(self, field_name: &str) -> Option<Self> {
        self.node
            .child_by_field_name(field_name)
            .map(|node| Self { node })
    }

    /// Returns `true` if this node or any descendant contains a syntax error.
    #[must_use]
    pub fn has_error(self) -> bool {
        self.node.has_error()
    }

    /// Returns the grammar node kind (e.g. `"function_declaration"`).
    #[must_use]
    pub fn kind(self) -> &'tree str {
        self.node.kind()
    }

    /// Returns the `index`-th named child, if it exists.
    #[must_use]
    pub fn named_child(self, index: usize) -> Option<Self> {
        let idx = u32::try_from(index).ok()?;
        self.node.named_child(idx).map(|node| Self { node })
    }

    /// Returns the number of named children of this node.
    #[must_use]
    pub fn named_child_count(self) -> usize {
        self.node.named_child_count()
    }

    /// Iterates the named children of this node in order, walking one tree cursor
    /// instead of seeking each child by index.
    pub fn named_children(self) -> impl Iterator<Item = Self> {
        let mut cursor = self.node.walk();
        let mut done = !cursor.goto_first_child();
        iter::from_fn(move || {
            while !done {
                let node = cursor.node();
                done = !cursor.goto_next_sibling();
                if node.is_named() {
                    return Some(Self { node });
                }
            }
            None
        })
    }

    /// Returns the 1-based line and 0-based byte [`Span`] of this node.
    #[must_use]
    pub fn span(self) -> Span {
        let start_pt = self.node.start_position();
        let end_pt = self.node.end_position();
        Span {
            end_byte: u32::try_from(self.node.end_byte()).unwrap_or(u32::MAX),
            end_line: u32::try_from(end_pt.row)
                .unwrap_or(u32::MAX)
                .saturating_add(1),
            start_byte: u32::try_from(self.node.start_byte()).unwrap_or(u32::MAX),
            start_line: u32::try_from(start_pt.row)
                .unwrap_or(u32::MAX)
                .saturating_add(1),
        }
    }

    /// Returns the source slice covered by this node, or `""` if out of bounds.
    #[must_use]
    pub fn text(self, source: &str) -> &str {
        source
            .get(self.node.start_byte()..self.node.end_byte())
            .unwrap_or("")
    }
}
