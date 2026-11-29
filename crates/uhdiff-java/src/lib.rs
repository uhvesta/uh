//! Java language support for `uhdiff`.

#![expect(
    clippy::multiple_inherent_impl,
    reason = "the lowerer's methods are split by concern across modules"
)]

extern crate alloc;

mod ast;
mod body;
pub mod extract;
#[cfg(test)]
mod extract_tests;
mod fx;
mod lombok;
mod names;

use std::path::Path;

use tree_sitter::Language;
use uhdiff_hir::hir;
use uhdiff_hir::language::{Adapter, LambdaTarget, Subtyping};
use uhdiff_hir::parse::treesitter::{ParseError, SourceParser};

/// [`Adapter`] implementation for Java.
#[derive(Debug, Clone, Copy, Default)]
#[non_exhaustive]
pub struct JavaAdapter;

impl Adapter for JavaAdapter {
    fn id(&self) -> &'static str {
        "java"
    }

    fn matches_path(&self, path: &Path) -> bool {
        path.extension().and_then(|ext| ext.to_str()) == Some("java")
    }

    fn is_test_path(&self, path: &Path) -> bool {
        let path_str = path.to_string_lossy();
        if path_str.contains("/src/main/") || path_str.starts_with("src/main/") {
            return false;
        }
        let in_test_dir = path_str.contains("/src/test/")
            || path_str.starts_with("src/test/")
            || path_str.contains("/javatests/")
            || path_str.starts_with("javatests/");
        let has_test_name = path
            .file_name()
            .and_then(|name| name.to_str())
            .is_some_and(|name| name.ends_with("Test.java") || name.starts_with("Test"));
        in_test_dir || has_test_name
    }

    fn extract(&self, source: &str) -> Result<hir::File, ParseError> {
        extract::file(source)
    }

    fn is_stdlib_import(&self, import_path: &str) -> bool {
        import_path.starts_with("java.")
            || import_path.starts_with("javax.")
            || import_path.starts_with("sun.")
    }

    fn is_builtin(&self, name: &str) -> bool {
        matches!(
            name,
            "super"
                | "this"
                | "AssertionError"
                | "Error"
                | "Exception"
                | "IOException"
                | "IllegalArgumentException"
                | "IllegalStateException"
                | "IndexOutOfBoundsException"
                | "InterruptedException"
                | "NullPointerException"
                | "Object"
                | "RuntimeException"
                | "String"
                | "StringBuffer"
                | "StringBuilder"
                | "Thread"
                | "UnsupportedOperationException"
        )
    }

    /// A JDK functional interface's single abstract method parameter, or the element a JDK
    /// collection, map, `Optional` or stream (reached through element-preserving steps)
    /// passes to a known consumer method's lambda; `None` for any other signature.
    fn library_lambda_param(&self, target: LambdaTarget<'_>, param_index: u32) -> Option<String> {
        body::library_lambda_param(target, param_index)
    }

    fn is_builtin_method(&self, name: &str) -> bool {
        matches!(
            name,
            "add"
                | "addAll"
                | "append"
                | "asList"
                | "build"
                | "charAt"
                | "clear"
                | "close"
                | "collect"
                | "compareTo"
                | "computeIfAbsent"
                | "contains"
                | "containsKey"
                | "containsValue"
                | "endsWith"
                | "entrySet"
                | "equals"
                | "equalsIgnoreCase"
                | "filter"
                | "findFirst"
                | "flatMap"
                | "forEach"
                | "format"
                | "get"
                | "getClass"
                | "getKey"
                | "getMessage"
                | "getName"
                | "getOrDefault"
                | "getValue"
                | "hashCode"
                | "indexOf"
                | "isEmpty"
                | "isPresent"
                | "iterator"
                | "join"
                | "keySet"
                | "length"
                | "map"
                | "matches"
                | "notify"
                | "notifyAll"
                | "of"
                | "orElse"
                | "orElseGet"
                | "orElseThrow"
                | "put"
                | "putAll"
                | "putIfAbsent"
                | "remove"
                | "replace"
                | "replaceAll"
                | "size"
                | "sort"
                | "split"
                | "startsWith"
                | "stream"
                | "substring"
                | "toArray"
                | "toList"
                | "toLowerCase"
                | "toSet"
                | "toString"
                | "toUpperCase"
                | "trim"
                | "valueOf"
                | "values"
                | "wait"
        )
    }

    fn is_stdlib_qualifier(&self, qualifier: &str) -> bool {
        matches!(
            qualifier,
            "Arrays"
                | "Boolean"
                | "Byte"
                | "Character"
                | "Class"
                | "Collections"
                | "Collectors"
                | "CompletableFuture"
                | "Double"
                | "Duration"
                | "Enum"
                | "Files"
                | "Float"
                | "Instant"
                | "Integer"
                | "List"
                | "Long"
                | "Map"
                | "Math"
                | "Objects"
                | "Optional"
                | "Paths"
                | "Pattern"
                | "Runtime"
                | "Set"
                | "Short"
                | "Stream"
                | "String"
                | "System"
                | "Thread"
                | "TimeUnit"
                | "UUID"
        )
    }

    fn file_os_tags(&self, _rel_path: &str, _source: &str) -> Vec<String> {
        // Java has no per-file platform conditions.
        Vec::new()
    }

    fn stdlib_supertypes(&self, _ty: &str) -> &'static [&'static str] {
        &[]
    }

    fn resolve_import(&self, _importer_rel_path: &str, _spec: &str) -> Option<String> {
        // Java imports name packages and types, which the core matches by key.
        None
    }

    fn resolve_import_candidates(&self, importer_rel_path: &str, spec: &str) -> Vec<String> {
        self.resolve_import(importer_rel_path, spec)
            .into_iter()
            .collect()
    }

    fn file_module(&self, _rel_path: &str) -> Option<String> {
        // The module of a Java file is its declared package, which is the core's fallback.
        None
    }

    fn implicit_self_bare_calls(&self) -> bool {
        // A bare `m()` inside a class is `this.m()` (or an enclosing class's method).
        true
    }

    fn package_function_values_reassignable(&self) -> bool {
        false
    }
    fn bare_call_dir_fallback(&self) -> bool {
        // Java has no free functions; every bare call is a method of an enclosing type or a
        // static import, which the adapter qualifies itself.
        false
    }

    fn bare_call_global_fallback(&self) -> bool {
        false
    }

    /// A method does not record the interface it implements (no `implements` per member):
    /// overriding is found through the class's declared supertypes.
    fn trait_members_record_implements(&self) -> bool {
        false
    }

    /// Java has no module-declaration files: a package is its directory.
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
    fn interface_literal_methods(&self, _literal: &str) -> Option<Vec<hir::MethodSig>> {
        None
    }

    fn self_calls_dispatch_to_overrides(&self) -> bool {
        // Non-static, non-private Java methods are virtual.
        true
    }
    fn subtyping(&self) -> Subtyping {
        Subtyping::Nominal
    }

    fn overloading(&self) -> bool {
        true
    }

    fn overloads_accumulate_across_bases(&self) -> bool {
        true
    }

    fn types_have_provided_methods(&self) -> bool {
        // Every class inherits `java.lang.Object`'s methods, and workspace classes often extend
        // library classes whose methods the HIR does not list.
        true
    }

    fn nested_types_match_simple_name(&self) -> bool {
        // Inherited and imported member types are referenced by their simple name.
        true
    }

    fn module_imports_scope_unknown_types(&self) -> bool {
        // On-demand imports (`import com.foo.*;`) put unqualified type names in scope.
        true
    }

    fn bare_calls_search_imported_files(&self) -> bool {
        false
    }
}

/// Returns the Tree-sitter [`Language`] grammar for Java.
#[must_use]
pub fn language() -> Language {
    tree_sitter_java::LANGUAGE.into()
}

/// Creates a reusable [`SourceParser`] configured for Java source files.
///
/// # Errors
///
/// Returns [`ParseError::LanguageVersionMismatch`] if the `tree-sitter-java` grammar ABI
/// does not match the linked `tree-sitter` runtime.
pub fn new_parser() -> Result<SourceParser, ParseError> {
    SourceParser::new(&language())
}

#[cfg(test)]
mod tests {
    use super::{JavaAdapter, new_parser};
    use uhdiff_hir::language::{Adapter as _, LambdaTarget};

    #[test]
    fn types_library_lambda_params_only_from_known_signatures() {
        let call = |receiver_type, steps: &[&str], method, arg_count, param_index| {
            JavaAdapter.library_lambda_param(
                LambdaTarget::LibraryCall {
                    receiver_type,
                    steps,
                    method,
                    arg_count,
                    arg_index: arg_count.saturating_sub(1),
                },
                param_index,
            )
        };
        let functional = |type_text, param_index| {
            JavaAdapter.library_lambda_param(LambdaTarget::Functional { type_text }, param_index)
        };
        let option = Some("a/Option".to_owned());
        // `Consumer<? super Option>` and `BiFunction<A, B, R>`.
        assert_eq!(
            functional("java/util/function/Consumer<? super a/Option>", 0),
            option
        );
        assert_eq!(
            functional(
                "java/util/function/BiFunction<a/F, java/lang/Boolean, java/lang/String>",
                1
            ),
            Some("java/lang/Boolean".to_owned())
        );
        assert_eq!(functional("java/util/function/Supplier<a/Option>", 0), None);
        // `options.stream().filter(..).map(o -> ..)`, `forEach`, `opt.ifPresent(..)`.
        let options = "java/util/Collection<a/Option>";
        assert_eq!(
            call(options, &["stream()", "filter(o -> o.ok())"], "map", 1, 0),
            option
        );
        assert_eq!(call(options, &[], "forEach", 1, 0), option);
        assert_eq!(
            call("java/util/Optional<a/Option>", &[], "ifPresent", 1, 0),
            option
        );
        assert_eq!(
            call(
                "java/util/stream/Stream<a/Option>",
                &["sorted()"],
                "anyMatch",
                1,
                0
            ),
            option
        );
        // `map(..)` changes the element; a lower-bounded element is only an `Object`; a type
        // parameter has no class to place; `Comparator.comparingInt` is not a known chain.
        assert_eq!(
            call(options, &["stream()", "map(o -> o.key())"], "forEach", 1, 0),
            None
        );
        assert_eq!(
            call("java/util/List<? super a/Option>", &[], "forEach", 1, 0),
            None
        );
        assert_eq!(call("java/util/List<T>", &[], "forEach", 1, 0), None);
        assert_eq!(call(options, &[], "forEach", 2, 0), None);
        assert_eq!(
            call("java/util/Comparator", &[], "comparingInt", 1, 0),
            None
        );
    }

    #[test]
    fn parses_valid_java_source() {
        let source = "package com.acme;\nclass Main { void run() {} }\n";
        let mut parser = new_parser().expect("Java grammar should load");
        let tree = parser.parse(source).expect("valid Java should parse");
        assert_eq!(tree.root_node().kind(), "program");
        assert!(!tree.root_node().has_error());
    }
}
