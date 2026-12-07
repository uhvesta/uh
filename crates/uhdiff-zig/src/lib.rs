//! Zig language support for `uhdiff`.

extern crate alloc;

mod ast;
pub mod extract;

use std::path::Path;

use tree_sitter::{Language, Parser};
use uhdiff_hir::hir;
use uhdiff_hir::language::{
    Adapter, FinishedType, LambdaTarget, LibraryCall, Subtyping, TypeOracle,
};
use uhdiff_hir::parse::treesitter::ParseError;

/// Returns the Tree-sitter [`Language`] for Zig.
#[must_use]
pub fn language() -> Language {
    tree_sitter_zig::LANGUAGE.into()
}

/// Creates a raw Tree-sitter [`Parser`] loaded with the Zig grammar.
///
/// # Errors
///
/// Returns [`ParseError::LanguageVersionMismatch`] if the `tree-sitter-zig` grammar ABI
/// does not match the linked `tree-sitter` runtime.
pub fn new_parser() -> Result<Parser, ParseError> {
    let mut parser = Parser::new();
    parser
        .set_language(&language())
        .map_err(|_err| ParseError::LanguageVersionMismatch)?;
    Ok(parser)
}

/// [`Adapter`] implementation for Zig.
#[derive(Debug, Clone, Copy, Default)]
#[non_exhaustive]
pub struct ZigAdapter;

impl Adapter for ZigAdapter {
    fn id(&self) -> &'static str {
        "zig"
    }

    /// A member of an `@import`ed Zig module may itself be a namespace (`std.mem.eql`): the
    /// default `true`.
    fn external_module_members_are_namespaces(&self) -> bool {
        true
    }

    /// Zig has no constructors (`Foo.init()` is an ordinary call): the default `false`.
    fn capitalized_calls_construct(&self) -> bool {
        false
    }

    /// Zig has no inheritance: unknown (`None`), the default.
    fn external_base_member(&self, _base: &str, _method: &str) -> Option<bool> {
        None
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

    fn matches_path(&self, path: &Path) -> bool {
        path.extension().and_then(|ext| ext.to_str()) == Some("zig")
    }

    fn is_test_path(&self, path: &Path) -> bool {
        let text = path.to_string_lossy();
        let in_test_dir = text.contains("/tests/") || text.starts_with("tests/");
        in_test_dir
            || path
                .file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| name.ends_with("_test.zig"))
    }

    fn extract(&self, source: &str) -> Result<hir::File, ParseError> {
        extract::file(source)
    }

    fn is_stdlib_import(&self, import_path: &str) -> bool {
        import_path == "std"
            || import_path == "builtin"
            || import_path.starts_with("std.")
            || import_path.starts_with("builtin.")
    }

    fn is_builtin(&self, _name: &str) -> bool {
        // `@`-builtins are never emitted as call sites, and Zig has no other
        // predeclared callable names.
        false
    }

    fn library_lambda_param(&self, _target: LambdaTarget<'_>, _param_index: u32) -> Option<String> {
        None
    }

    fn is_builtin_method(&self, _name: &str) -> bool {
        false
    }

    fn is_stdlib_qualifier(&self, qualifier: &str) -> bool {
        qualifier == "std" || qualifier == "builtin"
    }

    fn stdlib_supertypes(&self, _ty: &str) -> &'static [&'static str] {
        &[]
    }

    fn file_os_tags(&self, _rel_path: &str, source: &str) -> Vec<String> {
        // Zig has no per-file build constraints; a file-level `pub fn available() bool` gate on
        // `builtin.os.tag` (platform-specific backends) marks a file used only on those OSes.
        availability_os_tags(source)
    }

    fn resolve_import(&self, importer_rel_path: &str, spec: &str) -> Option<String> {
        resolve_relative_import(importer_rel_path, spec)
    }

    fn resolve_import_candidates(&self, importer_rel_path: &str, spec: &str) -> Vec<String> {
        self.resolve_import(importer_rel_path, spec)
            .into_iter()
            .collect()
    }

    fn file_module(&self, _rel_path: &str) -> Option<String> {
        // Zig modules are build-system roots; the file's directory is a fine approximation.
        None
    }

    fn implicit_self_bare_calls(&self) -> bool {
        // Every container-level decl is in lexical scope inside the container body, so a
        // bare `helper()` inside a struct method names a sibling decl.
        true
    }

    fn package_function_values_reassignable(&self) -> bool {
        false
    }
    fn bare_call_dir_fallback(&self) -> bool {
        // Every Zig file is its own struct; sibling files are only reachable via @import.
        false
    }

    fn bare_call_global_fallback(&self) -> bool {
        // Bare names resolve lexically only; there is no implicit cross-file scope.
        false
    }

    fn undeclared_bare_names_are_globals(&self) -> bool {
        false
    }

    fn is_global_object(&self, _name: &str) -> bool {
        false
    }

    fn self_calls_dispatch_to_overrides(&self) -> bool {
        // Zig has no inheritance or virtual dispatch.
        false
    }
    fn subtyping(&self) -> Subtyping {
        Subtyping::Structural
    }

    fn overloading(&self) -> bool {
        true
    }

    fn overloads_accumulate_across_bases(&self) -> bool {
        false
    }

    fn types_have_provided_methods(&self) -> bool {
        // Methods are exactly the container's fn decls (no traits, derives or extensions).
        false
    }

    fn nested_types_match_simple_name(&self) -> bool {
        // Nested container decls are resolved lexically to `Outer.Inner` by the extractor,
        // so bare names must not match nested types and shadow top-level or re-exported types.
        false
    }

    fn module_imports_scope_unknown_types(&self) -> bool {
        // `@import` binds a name; it never splices unqualified names into scope.
        false
    }

    /// Members do not record the trait or interface they implement (the default).
    fn trait_members_record_implements(&self) -> bool {
        false
    }

    /// No out-of-line module declarations: nothing links a `mod` item to a file (the default).
    fn mod_file_candidates(&self, _declarer_rel_path: &str, _name: &str) -> Vec<String> {
        Vec::new()
    }

    /// Two globs bringing in one name are ambiguous here; neither shadows the other.
    fn stdlib_type_alias(&self, _module: &str, _ty: &str) -> Option<(&'static str, &'static str)> {
        None
    }
    fn stdlib_type_module(&self, _ty: &str) -> Option<&'static str> {
        None
    }
    fn external_member_return(
        &self,
        _is_stdlib: bool,
        _owner: &str,
        _member: &str,
        _slot: usize,
    ) -> Option<&'static str> {
        None
    }
    fn provided_method_trait(&self, _method: &str) -> Option<&'static str> {
        None
    }
    fn enum_provided_method(&self, _method: &str) -> Option<(&'static str, bool)> {
        None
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
    fn interface_literal_methods(&self, _literal: &str) -> Option<Vec<hir::MethodSig>> {
        None
    }

    fn bare_calls_search_imported_files(&self) -> bool {
        // Imported files' decls are reached only through the import binding.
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

/// Returns the OS tags (Go `GOOS` vocabulary) of a file whose root `pub fn available() bool`
/// is a pure `builtin.os.tag` test: `return builtin.os.tag == .linux;`, a leading
/// `if (comptime builtin.os.tag != .linux) return false;`, or a `switch (builtin.os.tag)` whose
/// `=> true` arms list the OSes. Anything else yields no tags (the file builds everywhere).
fn availability_os_tags(source: &str) -> Vec<String> {
    const HEADER: &str = "\npub fn available() bool {";
    let Some(start) = source.find(HEADER) else {
        return Vec::new();
    };
    let rest = source
        .get(start.saturating_add(HEADER.len())..)
        .unwrap_or("");
    let body = rest
        .split("\n}")
        .next()
        .unwrap_or("")
        .replace("builtin.target.os.tag", "builtin.os.tag");
    let mut zig_tags: Vec<&str> = Vec::new();
    if body.contains("switch (builtin.os.tag)") {
        for raw_line in body.lines() {
            let code = raw_line.split("//").next().unwrap_or("");
            if let Some((arms, result)) = code.split_once("=>")
                && result.trim().trim_end_matches(',') == "true"
            {
                zig_tags.extend(arms.split(',').filter_map(enum_literal));
            }
        }
    } else {
        if body.matches("builtin.os.tag").count() != 1 {
            return Vec::new();
        }
        let after = body
            .split("builtin.os.tag")
            .nth(1)
            .unwrap_or("")
            .trim_start();
        if let Some(tag) = after.strip_prefix("==").and_then(enum_literal)
            && body.trim_start().starts_with("return builtin.os.tag")
        {
            zig_tags.push(tag);
        } else if let Some((test, tail)) = after.split_once(')')
            && tail.trim_start().starts_with("return false;")
            && let Some(tag) = test.strip_prefix("!=").and_then(enum_literal)
        {
            zig_tags.push(tag);
        } else {
            return Vec::new();
        }
    }
    let mut tags: Vec<String> = zig_tags
        .into_iter()
        .map(|tag| {
            match tag {
                "macos" => "darwin",
                "ios" | "visionos" | "tvos" | "watchos" => "ios",
                "wasi" => "wasip1",
                other => other,
            }
            .to_owned()
        })
        .collect();
    tags.sort();
    tags.dedup();
    tags
}

/// Returns the name of an enum literal such as ` .linux ` (`None` for anything else).
fn enum_literal(text: &str) -> Option<&str> {
    let name = text.trim().trim_end_matches(';').strip_prefix('.')?;
    (!name.is_empty()
        && name
            .chars()
            .all(|ch| ch.is_ascii_alphanumeric() || ch == '_'))
    .then_some(name)
}

/// Resolves a relative `@import("../x.zig")` against the importing file's directory.
///
/// Returns `None` for package imports (`std`, `builtin`, build-system modules), which
/// do not name a file, and for paths that would escape the repository root.
#[must_use]
pub fn resolve_relative_import(importer_rel_path: &str, spec: &str) -> Option<String> {
    if !Path::new(spec)
        .extension()
        .is_some_and(|ext| ext.eq_ignore_ascii_case("zig"))
    {
        return None;
    }
    let mut segments: Vec<&str> = importer_rel_path.split('/').collect();
    let _file_name = segments.pop();
    for segment in spec.split('/') {
        match segment {
            "" | "." => {}
            ".." => {
                let _parent = segments.pop()?;
            }
            _ => segments.push(segment),
        }
    }
    Some(segments.join("/"))
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use uhdiff_hir::language::Adapter as _;

    use super::{ZigAdapter, availability_os_tags, new_parser, resolve_relative_import};

    #[test]
    fn parses_valid_zig_source() {
        let source = "const std = @import(\"std\");\npub fn main() void {}\n";
        let mut parser = new_parser().expect("Zig grammar should load");
        let tree = parser.parse(source, None).expect("valid Zig should parse");
        assert_eq!(tree.root_node().kind(), "source_file");
        assert!(!tree.root_node().has_error());
    }

    #[test]
    fn availability_gates_become_os_tags() {
        let linux = "const builtin = @import(\"builtin\");\npub fn available() bool {\n    return builtin.os.tag == .linux;\n}\n";
        assert_eq!(availability_os_tags(linux), vec!["linux"]);
        let uring = "x\npub fn available() bool {\n    if (comptime builtin.os.tag != .linux) return false;\n    return probe();\n}\n";
        assert_eq!(availability_os_tags(uring), vec!["linux"]);
        let kqueue = "x\npub fn available() bool {\n    return switch (builtin.os.tag) {\n        // apple\n        .ios, .macos => true,\n        .freebsd => true,\n        else => false,\n    };\n}\n";
        assert_eq!(
            availability_os_tags(kqueue),
            vec!["darwin", "freebsd", "ios"]
        );
        let mixed = "x\npub fn available() bool {\n    return builtin.os.tag == .linux or builtin.os.tag == .wasi;\n}\n";
        let none: Vec<String> = Vec::new();
        assert_eq!(availability_os_tags(mixed), none);
        assert_eq!(availability_os_tags("pub fn main() void {}\n"), none);
    }

    #[test]
    fn classifies_test_paths() {
        let adapter = ZigAdapter;
        assert!(adapter.is_test_path(Path::new("src/foo_test.zig")));
        assert!(adapter.is_test_path(Path::new("pkg/tests/a.zig")));
        assert!(!adapter.is_test_path(Path::new("src/loop.zig")));
        assert!(adapter.matches_path(Path::new("src/loop.zig")));
        assert!(!adapter.matches_path(Path::new("src/loop.c")));
    }

    #[test]
    fn resolves_relative_file_imports() {
        assert_eq!(
            resolve_relative_import("src/backend/epoll.zig", "../posix.zig").as_deref(),
            Some("src/posix.zig")
        );
        assert_eq!(
            resolve_relative_import("src/main.zig", "watcher/stream.zig").as_deref(),
            Some("src/watcher/stream.zig")
        );
        assert_eq!(resolve_relative_import("main.zig", "../x.zig"), None);
        assert_eq!(resolve_relative_import("src/main.zig", "std"), None);
    }

    #[test]
    fn std_and_builtin_are_stdlib() {
        let adapter = ZigAdapter;
        assert!(adapter.is_stdlib_import("std"));
        assert!(adapter.is_stdlib_import("builtin"));
        assert!(!adapter.is_stdlib_import("xev"));
    }
}
