//! Go language support for `uhdiff`.

extern crate alloc;

mod ast;
mod body;
mod build_tags;
mod cgo;
pub mod extract;
mod flow;
mod stdlib;

use std::path::{Component, Path};

use tree_sitter::Language;
use uhdiff_hir::hir;
use uhdiff_hir::language::{
    Adapter, FinishedType, LambdaTarget, LibraryCall, Subtyping, TypeOracle,
};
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

    /// A `.go` file, except those the go tool never builds: a name starting with `_` or `.`
    /// (`_scratch.go`), or a file below a `testdata` directory or a directory whose name
    /// starts with `_` or `.` (`pkg/testdata/h.go`, `pkg/_old/h.go`): those directories are
    /// part of no package. `path` is relative to the workspace root, so the directories
    /// above it never count.
    fn matches_path(&self, path: &Path) -> bool {
        path.extension().and_then(|ext| ext.to_str()) == Some("go")
            && path
                .file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| !name.starts_with(['_', '.']))
            && path.parent().is_none_or(|dir| {
                dir.components().all(|component| match component {
                    Component::Normal(dir_name) => dir_name
                        .to_str()
                        .is_none_or(|text| text != "testdata" && !text.starts_with(['_', '.'])),
                    Component::Prefix(_)
                    | Component::RootDir
                    | Component::CurDir
                    | Component::ParentDir => true,
                })
            })
    }

    fn is_test_path(&self, path: &Path) -> bool {
        path.file_name()
            .and_then(|name| name.to_str())
            .is_some_and(|name| name.ends_with("_test.go"))
    }

    fn extract(&self, source: &str) -> Result<hir::File, ParseError> {
        extract::file(source)
    }

    /// A path whose first segment has no `.` (`fmt`, `net/http`), except cgo's pseudo-package
    /// `"C"`: its members are the C code of the cgo preamble and the libraries it links,
    /// never Go's standard library.
    fn is_stdlib_import(&self, import_path: &str) -> bool {
        let first_seg = import_path.split('/').next().unwrap_or(import_path);
        !first_seg.is_empty() && !first_seg.contains('.') && import_path != "C"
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

    /// Every name is declared in its package, imported, or a builtin.
    fn undeclared_bare_names_are_globals(&self) -> bool {
        false
    }

    fn is_global_object(&self, _name: &str) -> bool {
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
    fn stdlib_type_module(&self, _ty: &str) -> Option<&'static str> {
        None
    }

    /// A standard-library alias type (`os.FileInfo` = `io/fs.FileInfo`) is the type it names
    /// ([`stdlib::alias_of`]).
    fn stdlib_type_alias(&self, module: &str, ty: &str) -> Option<(&'static str, &'static str)> {
        stdlib::alias_of(module, ty)
    }

    /// The standard-library type a standard-library function or method returns, or a field or
    /// package variable holds ([`stdlib::member_type`]), so chains through it stay typed
    /// (`w.Header().Get(..)` reaches `ext::net/http.Header.Get`, `r.URL.Query().Get(..)`
    /// `ext::net/url.Values.Get`, `os.Stdout.Write(..)` `ext::os.File.Write`). `owner` is a
    /// package path or a package-qualified type (`net/http.Request`); a third-party package's
    /// members are unknown.
    fn external_member_return(
        &self,
        is_stdlib: bool,
        owner: &str,
        member: &str,
        slot: usize,
    ) -> Option<&'static str> {
        if !is_stdlib {
            return None;
        }
        stdlib::member_type(owner, member, slot)
    }

    /// An exported Go function is capitalized like a type: a call of one constructs nothing.
    fn capitalized_calls_construct(&self) -> bool {
        false
    }

    /// Answers whether the standard-library base `base` (`<import_path>.<TypeName>`) declares
    /// `method`, using [`stdlib::interface_members`], [`stdlib::type_methods`], and
    /// [`stdlib::member_type`]. Third-party or unmodelled external bases stay `None`.
    fn external_base_member(&self, base: &str, method: &str) -> Option<bool> {
        let (pkg, ty) = base.rsplit_once('.')?;
        if !self.is_stdlib_import(pkg) {
            return None;
        }
        let (canon_pkg, canon_ty) = stdlib::alias_of(pkg, ty).unwrap_or((pkg, ty));
        if let Some(members) = stdlib::interface_members(canon_pkg, canon_ty) {
            return Some(members.iter().any(|&(name, ..)| name == method));
        }
        if let Some(methods) = stdlib::type_methods(canon_pkg, canon_ty) {
            return Some(methods.contains(&method));
        }
        let canon_owner = format!("{canon_pkg}.{canon_ty}");
        stdlib::member_type(&canon_owner, method, 0).map(|_| true)
    }

    /// No standard-library method sets are modelled: unknown (`false`), the default.
    fn lacks_stdlib_member(&self, _target: &str) -> bool {
        false
    }

    /// No standard-library signatures are modelled: unknown (`false`), the default.
    fn stdlib_result_is_input(&self, _target: &str) -> bool {
        false
    }

    /// Library subtyping is not modelled: unknown (`None`), the default.
    fn library_subtype(&self, _sub: &str, _base: &str) -> Option<bool> {
        None
    }

    /// Library member types by type argument are not modelled: `None`, the default.
    fn library_member_type(
        &self,
        _owner: &str,
        _receiver_type: &str,
        _step: &str,
        _arg_types: Option<&[Option<&str>]>,
    ) -> Option<String> {
        None
    }

    /// Library parameter types are not modelled: `None`, the default.
    fn library_param_type(&self, _call: LibraryCall<'_>, _arg_index: usize) -> Option<String> {
        None
    }

    /// The extractor writes no deferred type expressions: `None`, the default.
    fn finish_type(
        &self,
        _expr: &str,
        _callee: &str,
        _file: u32,
        _oracle: &mut dyn TypeOracle,
    ) -> Option<FinishedType> {
        None
    }

    /// The language has no declaration stubs: none, the default.
    fn declaration_stub_for(&self, _rel_path: &str) -> Vec<String> {
        Vec::new()
    }

    /// Type arguments are not inferred from a call's arguments: none, the default.
    fn infer_type_arguments(
        &self,
        type_params: &[&str],
        _pairs: &[(&str, &str)],
    ) -> Vec<Option<String>> {
        vec![None; type_params.len()]
    }

    fn provided_method_trait(&self, _method: &str) -> Option<&'static str> {
        None
    }
    fn enum_provided_method(&self, _method: &str) -> Option<(&'static str, bool)> {
        None
    }
    fn external_module_members_are_namespaces(&self) -> bool {
        false
    }
    fn later_glob_imports_shadow(&self) -> bool {
        false
    }
    fn glob_import_exports(&self, name: &str) -> bool {
        !name.is_empty()
    }
    fn index_reads_declared_element(&self) -> bool {
        false
    }
    fn is_builtin_type(&self, _name: &str) -> bool {
        false
    }
    fn is_builtin_type_method(&self, method: &str) -> bool {
        self.is_builtin_method(method)
    }
    fn module_member_spec(&self, _spec: &str) -> Option<(String, String)> {
        None
    }
    fn external_type_identity(
        &self,
        _written: &str,
        _import: (&str, Option<&str>, Option<&str>),
    ) -> Option<(String, Option<String>)> {
        None
    }
    fn injected_definition_files(&self, _file_path: &str, _marker: &str) -> Vec<String> {
        Vec::new()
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

    fn injected_binding_prefix(&self) -> Option<&'static str> {
        None
    }

    fn library_functional_arity(&self, _type_name: &str) -> Option<usize> {
        None
    }

    fn universal_object_method_origin(&self, _method: &str) -> Option<&'static str> {
        None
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
    fn ignored_directories_and_files_are_not_go_sources() {
        use std::path::Path;
        for built in ["main.go", "pkg/h.go", "a/b/c_test.go", "internal/x/y.go"] {
            assert!(GoAdapter.matches_path(Path::new(built)), "{built}");
        }
        for ignored in [
            "_scratch.go",
            "pkg/.h.go",
            "pkg/testdata/h.go",
            "testdata/x/y.go",
            "pkg/_old/h.go",
            ".git/h.go",
            "pkg/h.txt",
        ] {
            assert!(!GoAdapter.matches_path(Path::new(ignored)), "{ignored}");
        }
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

    #[test]
    fn external_base_member_distinguishes_stdlib_interfaces_and_aliases() {
        assert_eq!(
            GoAdapter.external_base_member("io.Reader", "Read"),
            Some(true)
        );
        assert_eq!(
            GoAdapter.external_base_member("io.Reader", "Write"),
            Some(false)
        );
        assert_eq!(
            GoAdapter.external_base_member("io.Closer", "Close"),
            Some(true)
        );
        assert_eq!(
            GoAdapter.external_base_member("os.FileInfo", "ModTime"),
            Some(true)
        );
        assert_eq!(
            GoAdapter.external_base_member("os.FileInfo", "Bogus"),
            Some(false)
        );
        assert_eq!(
            GoAdapter.external_base_member("io/fs.DirEntry", "Info"),
            Some(true)
        );
        assert_eq!(
            GoAdapter.external_base_member("os.Signal", "Signal"),
            Some(true)
        );
        assert_eq!(
            GoAdapter.external_base_member("context.Context", "Done"),
            Some(true)
        );
        assert_eq!(
            GoAdapter.external_base_member("sync.Mutex", "Lock"),
            Some(true)
        );
        assert_eq!(
            GoAdapter.external_base_member("sync.Mutex", "Wait"),
            Some(false)
        );
        assert_eq!(
            GoAdapter.external_base_member("github.com/acme/pkg.Type", "Foo"),
            None
        );
    }
}
