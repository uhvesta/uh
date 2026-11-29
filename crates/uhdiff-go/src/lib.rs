//! Go language support for `uhdiff`.

mod ast;
mod body;
mod build_tags;
pub mod extract;

use std::path::Path;

use tree_sitter::Language;
use uhdiff_hir::hir;
use uhdiff_hir::language::{Adapter, LambdaTarget, Subtyping};
use uhdiff_hir::parse::treesitter::{ParseError, SourceParser};

/// Go built-in functions and primitive conversion names.
const GO_BUILTINS: &[&str] = &[
    "append", "bool", "byte", "cap", "clear", "close", "complex", "copy", "delete", "error",
    "float32", "float64", "imag", "int", "int16", "int32", "int64", "int8", "len", "make", "max",
    "min", "new", "panic", "print", "println", "real", "recover", "rune", "string", "uint",
    "uint16", "uint32", "uint64", "uint8", "uintptr",
];

/// [`Adapter`] implementation for Go.
#[derive(Debug, Clone, Copy, Default)]
#[non_exhaustive]
pub struct GoAdapter;

impl Adapter for GoAdapter {
    fn id(&self) -> &'static str {
        "go"
    }

    fn matches_path(&self, path: &Path) -> bool {
        path.extension().and_then(|ext| ext.to_str()) == Some("go")
    }

    fn is_test_path(&self, path: &Path) -> bool {
        path.file_name()
            .and_then(|name| name.to_str())
            .is_some_and(|name| name.ends_with("_test.go"))
    }

    fn extract(&self, source: &str) -> Result<hir::File, ParseError> {
        extract::file(source)
    }

    fn is_stdlib_import(&self, import_path: &str) -> bool {
        let first_seg = import_path.split('/').next().unwrap_or(import_path);
        !first_seg.is_empty() && !first_seg.contains('.')
    }

    fn is_builtin(&self, name: &str) -> bool {
        GO_BUILTINS.contains(&name)
    }

    /// `Error` is the only method of the predeclared `error` interface, so `err.Error()` on a
    /// value of type `error` is a builtin method call, not an unresolved one.
    fn library_lambda_param(&self, _target: LambdaTarget<'_>, _param_index: u32) -> Option<String> {
        None
    }

    fn is_builtin_method(&self, name: &str) -> bool {
        name == "Error"
    }

    fn is_stdlib_qualifier(&self, _qualifier: &str) -> bool {
        false
    }

    fn stdlib_supertypes(&self, _ty: &str) -> &'static [&'static str] {
        &[]
    }

    /// `_GOOS` / `_GOOS_GOARCH` file name suffixes and `//go:build` / `// +build` constraints.
    fn file_os_tags(&self, rel_path: &str, source: &str) -> Vec<String> {
        build_tags::os_tags(rel_path, source)
    }

    /// A Go package is a directory: lowercase identifiers are visible across its files.
    fn file_module(&self, rel_path: &str) -> Option<String> {
        Some(
            Path::new(rel_path)
                .parent()
                .map_or_default(|dir| dir.to_string_lossy().into_owned()),
        )
    }

    fn resolve_import(&self, _importer_rel_path: &str, _spec: &str) -> Option<String> {
        None
    }

    fn resolve_import_candidates(&self, importer_rel_path: &str, spec: &str) -> Vec<String> {
        self.resolve_import(importer_rel_path, spec)
            .into_iter()
            .collect()
    }

    /// Go has no implicit receiver: a bare `m()` inside a method is never `recv.m()`.
    fn implicit_self_bare_calls(&self) -> bool {
        false
    }

    /// Files of one directory form one package.
    fn bare_call_dir_fallback(&self) -> bool {
        true
    }

    /// A bare call names a function of its own package (or a builtin); never another package.
    fn bare_call_global_fallback(&self) -> bool {
        false
    }

    /// Embedding promotes methods but never overrides them.
    fn self_calls_dispatch_to_overrides(&self) -> bool {
        false
    }

    /// Interfaces are satisfied implicitly: no method records the interface it implements.
    fn trait_members_record_implements(&self) -> bool {
        false
    }

    /// No out-of-line module declarations: nothing links a `mod` item to a file (the default).
    fn mod_file_candidates(&self, _declarer_rel_path: &str, _name: &str) -> Vec<String> {
        Vec::new()
    }

    /// Two globs bringing in one name are ambiguous here; neither shadows the other.
    fn later_glob_imports_shadow(&self) -> bool {
        false
    }
    fn locals_type_uses_before_them(&self) -> bool {
        false
    }

    fn subtyping(&self) -> Subtyping {
        Subtyping::StructuralIdentical
    }

    fn overloading(&self) -> bool {
        true
    }

    fn overloads_accumulate_across_bases(&self) -> bool {
        false
    }
    fn package_function_values_reassignable(&self) -> bool {
        true
    }

    fn interface_literal_methods(&self, literal: &str) -> Option<Vec<hir::MethodSig>> {
        let file = extract::file(&format!("package p\n\ntype _ {literal}\n")).ok()?;
        let [decl] = file.types.as_slice() else {
            return None;
        };
        // An embedded interface (a nameless field) adds methods this list does not hold.
        (decl.kind == hir::TypeKind::Interface
            && !decl.method_sigs.is_empty()
            && decl.fields.iter().all(|field| field.name.is_some()))
        .then(|| decl.method_sigs.clone())
    }

    /// Every method is declared explicitly or promoted from an embedded field.
    fn types_have_provided_methods(&self) -> bool {
        false
    }

    /// Go has no nested types; synthetic anonymous-struct types are referenced by full name.
    fn nested_types_match_simple_name(&self) -> bool {
        false
    }

    fn module_imports_scope_unknown_types(&self) -> bool {
        false
    }

    fn bare_calls_search_imported_files(&self) -> bool {
        false
    }
}

/// Returns the Tree-sitter [`Language`] grammar for Go.
#[must_use]
pub fn language() -> Language {
    tree_sitter_go::LANGUAGE.into()
}

/// Creates a reusable [`SourceParser`] configured for Go source files.
///
/// # Errors
///
/// Returns [`ParseError::LanguageVersionMismatch`] if the `tree-sitter-go` grammar ABI
/// does not match the linked `tree-sitter` runtime.
pub fn new_parser() -> Result<SourceParser, ParseError> {
    SourceParser::new(&language())
}

#[cfg(test)]
mod tests {
    use uhdiff_hir::language::Adapter as _;

    use super::{GoAdapter, new_parser};

    #[test]
    fn error_is_the_builtin_method_of_error() {
        assert!(GoAdapter.is_builtin_method("Error"));
        assert!(!GoAdapter.is_builtin_method("Token"));
        assert!(!GoAdapter.is_builtin_method("String"));
    }

    #[test]
    fn parses_malformed_go_without_crashing() {
        let source = "package main\nfunc broken( {\n";

        let mut parser = new_parser().expect("Go grammar should load");
        let tree = parser.parse(source).expect("error-tolerant parse");
        let root = tree.root_node();

        assert_eq!(root.kind(), "source_file");
        assert!(root.has_error());
    }

    #[test]
    fn parses_valid_go_source() {
        let source = concat!(
            "package main\n",
            "\n",
            "import \"fmt\"\n",
            "\n",
            "func greet(name string) string {\n",
            "    return fmt.Sprintf(\"hello %s\", name)\n",
            "}\n",
        );

        let mut parser = new_parser().expect("Go grammar should load");
        let tree = parser.parse(source).expect("valid Go should parse");
        let root = tree.root_node();

        assert_eq!(root.kind(), "source_file");
        assert!(!root.has_error());
        assert_eq!(root.named_child_count(), 3);

        let pkg = root.named_child(0).expect("package clause");
        assert_eq!(pkg.kind(), "package_clause");

        let imp = root.named_child(1).expect("import declaration");
        assert_eq!(imp.kind(), "import_declaration");

        let func = root.named_child(2).expect("function declaration");
        assert_eq!(func.kind(), "function_declaration");
        assert_eq!(
            func.child_by_field_name("name")
                .expect("function name")
                .text(source),
            "greet"
        );
        assert_eq!(func.span().start_line, 5);
        assert_eq!(func.span().end_line, 7);
    }
}
