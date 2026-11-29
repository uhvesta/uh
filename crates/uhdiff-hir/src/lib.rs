//! Language-agnostic HIR, stable IDs, string interning, parsing/discovery primitives,
//! progress tracking, and the language [`language::Adapter`] trait.

extern crate alloc;

pub mod edge;
pub mod fx;
pub mod hir;
pub mod ids;
pub mod intern;
pub mod language;
pub mod parse;
pub mod progress;

/// The newest tree-sitter grammar ABI version this build can load.
#[must_use]
pub const fn tree_sitter_abi_version() -> usize {
    tree_sitter::LANGUAGE_VERSION
}

#[cfg(test)]
mod tests {
    use tree_sitter::Parser;

    #[test]
    fn parser_starts_without_a_language() {
        assert!(Parser::new().language().is_none());
    }

    #[test]
    fn abi_version_is_set() {
        assert!(super::tree_sitter_abi_version() > 0);
    }
}
