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
mod jdk;
mod jdk_api;
mod lombok;
mod names;

use std::path::Path;

use tree_sitter::Language;
use uhdiff_hir::hir;
use uhdiff_hir::language::{
    Adapter, FinishedType, LambdaTarget, LibraryCall, Subtyping, TypeOracle,
};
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
        let in_test_dir =
            path_str
                .split('/')
                .collect::<Vec<_>>()
                .windows(2)
                .any(|pair| match pair {
                    [parent, dir] => {
                        *dir == "javatests" || *parent == "src" && is_test_source_set(dir)
                    }
                    _ => false,
                })
                || path_str.starts_with("javatests/")
                || is_root_test_dir(&path_str);
        let has_test_name = path
            .file_name()
            .and_then(|name| name.to_str())
            .and_then(|name| name.strip_suffix(".java"))
            .is_some_and(is_test_class_name);
        in_test_dir || has_test_name
    }

    fn extract(&self, source: &str) -> Result<hir::File, ParseError> {
        extract::file(source)
    }

    fn is_stdlib_import(&self, import_path: &str) -> bool {
        is_jdk_package(import_path)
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
        // A qualified type name or key (`java/util/TimerTask`) is placed by its package.
        if qualifier.contains(['.', '/']) {
            return is_jdk_package(&qualifier.replace(['/', '$'], "."));
        }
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

    fn undeclared_bare_names_are_globals(&self) -> bool {
        false
    }

    fn is_global_object(&self, _name: &str) -> bool {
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
    fn stdlib_type_alias(&self, _module: &str, _ty: &str) -> Option<(&'static str, &'static str)> {
        None
    }
    fn stdlib_type_module(&self, _ty: &str) -> Option<&'static str> {
        None
    }

    /// The JDK type a common JDK method returns ([`jdk::member_return`]), so a chain through
    /// JDK values names each step's own type: `list.stream().count()` is
    /// `ext::java.util.stream.Stream.count`.
    fn external_member_return(
        &self,
        is_stdlib: bool,
        owner: &str,
        member: &str,
        slot: usize,
    ) -> Option<&'static str> {
        (is_stdlib && slot == 0)
            .then(|| jdk::member_return(owner, member))
            .flatten()
    }
    /// A JDK type's methods are fixed and read from the JDK's API table
    /// ([`names::jdk_type_declares`]); those of a library type, or of a JDK type the table
    /// does not have, are unknown.
    fn external_base_member(&self, base: &str, method: &str) -> Option<bool> {
        let raw = names::strip_generics_str(base.trim());
        let key = if raw.contains('/') {
            raw.to_owned()
        } else {
            names::fqn_to_key(raw)
        };
        names::jdk_type_declares(&key, method)
    }

    /// A method the JDK's API table shows a JDK type neither declares nor inherits
    /// ([`jdk::lacks_member`]): `java.lang.Runnable.missing` is no boundary, the call's
    /// receiver type was misjudged or the code does not compile.
    fn lacks_stdlib_member(&self, target: &str) -> bool {
        jdk::lacks_member(target)
    }

    /// A method the JDK's API table has ([`jdk::has_member`]): the table holds its whole
    /// signature, so what it returns is untyped only when a type argument was lost on the
    /// way (`Optional<T>.get()` for an `Optional` of unknown `T`), never because the JDK
    /// made a value of a type nothing describes.
    fn stdlib_result_is_input(&self, target: &str) -> bool {
        jdk::has_member(target)
    }

    /// JDK subtyping from the JDK's API table ([`jdk::is_subtype`]): known when the table has
    /// `sub`, whose supertype chain it then holds whole. A declaration that names no
    /// supertype has `java.lang.Object` above it, and, when it is an enum, a record or an
    /// annotation type, what those are by themselves (`Enum`, `Comparable`, `Record`,
    /// `Annotation`, ..): unknown here, where the declaration's kind is not told.
    fn library_subtype(&self, sub: &str, base: &str) -> Option<bool> {
        let base_key = jdk::type_key(base);
        if sub.trim().is_empty() {
            if base_key == names::OBJECT {
                return Some(true);
            }
            let implied = [
                names::ENUM,
                names::RECORD,
                "java/lang/annotation/Annotation",
            ]
            .iter()
            .any(|kind| jdk::is_subtype(kind, &base_key) != Some(false));
            return (!implied).then_some(false);
        }
        jdk::is_subtype(&jdk::type_key(sub), &base_key)
    }

    /// The type of a member of a JDK value by its type arguments ([`jdk::member_type`]):
    /// `java/util/Optional<com/acme/Pet>` + `get()` is `com/acme/Pet`.
    fn library_member_type(
        &self,
        owner: &str,
        receiver_type: &str,
        step: &str,
        arg_types: Option<&[Option<&str>]>,
    ) -> Option<String> {
        jdk::member_type(owner, receiver_type, step, arg_types)
    }

    /// The parameter a JDK call's argument is passed for, from the JDK's API table
    /// ([`jdk::param_type`]): `java/util/function/Function<com/acme/Pet, ?>` for the argument
    /// of `map(..)` on a `Stream<Pet>`.
    fn library_param_type(&self, call: LibraryCall<'_>, arg_index: usize) -> Option<String> {
        jdk::param_type(call, arg_index)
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

    /// Type arguments by unifying each parameter's declared type with its argument's
    /// ([`jdk::infer`]): a JDK type is seen as its supertypes, and a lambda's result as what
    /// the function type of a JDK functional interface returns.
    fn infer_type_arguments(
        &self,
        type_params: &[&str],
        pairs: &[(&str, &str)],
    ) -> Vec<Option<String>> {
        jdk::infer(type_params, pairs)
    }

    /// `java.lang.Object`'s methods (`toString`, `hashCode`, `getClass`, ..), which every
    /// class has without declaring them, are `java.lang.Object`'s.
    fn provided_method_trait(&self, method: &str) -> Option<&'static str> {
        names::OBJECT_METHODS
            .contains(&method)
            .then_some("java.lang.Object")
    }
    /// A member of a Java class read without a call is a field (`Foo.BAR`), never a package:
    /// the extractor already splits a qualified name into its package and class, so a call
    /// on a library field is unresolved unless the field's type is known.
    fn external_module_members_are_namespaces(&self) -> bool {
        false
    }
    /// Java constructs only with `new`: `Foo()` is a method call, never a construction.
    fn capitalized_calls_construct(&self) -> bool {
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

    fn enum_provided_method(&self, method: &str) -> Option<(&'static str, bool)> {
        // The compiler's `valueOf(String)` and `values()`, and `java.lang.Enum`'s own methods.
        match method {
            "valueOf" => Some(("java.lang.Enum", true)),
            "values" | "name" | "ordinal" | "compareTo" | "getDeclaringClass" => {
                Some(("java.lang.Enum", false))
            }
            _ => None,
        }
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

    fn injected_binding_prefix(&self) -> Option<&'static str> {
        None
    }

    fn library_functional_arity(&self, type_name: &str) -> Option<usize> {
        jdk::functional_arity(type_name)
    }

    fn universal_object_method_origin(&self, method: &str) -> Option<&'static str> {
        names::OBJECT_METHODS
            .contains(&method)
            .then_some("java.lang.Object")
    }
}

/// The `javax.` packages the JDK itself ships (Java SE modules). Every other `javax.`
/// package (`javax.servlet`, `javax.persistence`, `javax.inject`, `javax.ws.rs`, ...) is a
/// Jakarta EE or other library jar.
const JDK_JAVAX: &[&str] = &[
    "javax.accessibility",
    "javax.annotation.processing",
    "javax.crypto",
    "javax.imageio",
    "javax.lang.model",
    "javax.management",
    "javax.naming",
    "javax.net",
    "javax.print",
    "javax.rmi.ssl",
    "javax.script",
    "javax.security.auth",
    "javax.security.cert",
    "javax.security.sasl",
    "javax.smartcardio",
    "javax.sound",
    "javax.sql",
    "javax.swing",
    "javax.tools",
    "javax.transaction.xa",
    "javax.xml",
];

/// Non-`java`/`javax` package roots the JDK ships as public, supported API.
const JDK_OTHER: &[&str] = &[
    "com.sun.jdi",
    "com.sun.management",
    "com.sun.net.httpserver",
    "com.sun.nio.sctp",
    "com.sun.security.auth",
    "com.sun.source",
    "com.sun.tools.attach",
    "com.sun.tools.javac",
    "jdk",
    "netscape.javascript",
    "org.ietf.jgss",
    "org.w3c.dom",
    "org.xml.sax",
    "sun",
];

/// Whether the dotted `path` (a package, or a type or member in one) belongs to the JDK:
/// `java.*`, the JDK's own `javax.*` packages, `jdk.*`, `sun.*` and the JDK's other
/// supported packages. The Java EE packages Java 11 removed from the JDK (JEP 320:
/// `javax.xml.bind`, `javax.xml.ws`, `javax.xml.soap`) are libraries now.
fn is_jdk_package(path: &str) -> bool {
    let under = |root: &&str| {
        path.strip_prefix(*root)
            .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
    };
    if REMOVED_JAVAX.iter().any(under) {
        return false;
    }
    path.starts_with("java.") || JDK_JAVAX.iter().any(under) || JDK_OTHER.iter().any(under)
}

/// `javax.xml` packages the JDK shipped until Java 11 removed them (JEP 320); they are
/// Jakarta EE library jars now.
const REMOVED_JAVAX: &[&str] = &["javax.xml.bind", "javax.xml.soap", "javax.xml.ws"];

/// Whether `dir`, directly under `src/`, is a Maven or Gradle test source set: `test`, one
/// named like `integrationTest` or `androidTest`, `testFixtures`, or `it`.
fn is_test_source_set(dir: &str) -> bool {
    dir == "test"
        || dir == "testFixtures"
        || dir == "it"
        || dir.starts_with("test-")
        || dir.starts_with("test_")
        || dir.len() > "Test".len() && dir.ends_with("Test")
}

/// Whether `path` lies under a `test/` or `tests/` directory outside any `src/` tree: the
/// test root of an Ant, `NetBeans` or plain `javac` layout (`test/com/acme/OldTest.java`
/// beside `src/com/acme/Old.java`), at the repository root or a module's.
fn is_root_test_dir(path: &str) -> bool {
    let mut dirs: Vec<&str> = path.split('/').collect();
    let _file = dirs.pop();
    dirs.iter()
        .take_while(|dir| **dir != "src")
        .any(|dir| matches!(*dir, "test" | "tests"))
}

/// Whether a class name (a `.java` file stem) follows a test-class naming convention:
/// Maven Surefire's and Failsafe's `Test*`, `*Test`, `*Tests`, `*TestCase`, `*IT` and
/// `*ITCase`, where a `Test` prefix starts a word (`TestParser`, not `Testimonial`).
fn is_test_class_name(name: &str) -> bool {
    let prefixed = name
        .strip_prefix("Test")
        .and_then(|rest| rest.chars().next())
        .is_some_and(|next| next.is_ascii_uppercase() || next == '_');
    prefixed
        || ["Test", "Tests", "TestCase", "IT", "ITCase"]
            .iter()
            .any(|suffix| name.ends_with(suffix))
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
    use std::path::Path;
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
            // A JDK type is named by its path, which no file need import.
            Some("java.lang.Boolean".to_owned())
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

    /// JAVA-11: Maven and Gradle test source sets and Surefire/Failsafe class-name patterns
    /// mark test code; a `Test` prefix must start a word.
    #[test]
    fn marks_test_source_sets_and_test_class_names() {
        let is_test = |path: &str| JavaAdapter.is_test_path(Path::new(path));
        for test in [
            "core/src/test/java/com/acme/Svc.java",
            "src/test/java/com/acme/Svc.java",
            "core/src/integrationTest/java/com/acme/Svc.java",
            "core/src/androidTest/java/com/acme/Svc.java",
            "core/src/testFixtures/java/com/acme/Svc.java",
            "core/src/it/java/com/acme/Svc.java",
            "javatests/com/acme/Svc.java",
            "java/com/acme/ServiceTest.java",
            "java/com/acme/ServiceTests.java",
            "java/com/acme/ServiceIT.java",
            "java/com/acme/ServiceITCase.java",
            "java/com/acme/TestParser.java",
            "test/com/acme/Old.java",
            "tests/com/acme/Old.java",
            "core/test/com/acme/Old.java",
            "src/test-integration/java/com/acme/Svc.java",
        ] {
            assert!(is_test(test), "{test} is test code");
        }
        for prod in [
            "java/com/acme/TestimonialService.java",
            "java/com/acme/Testing.java",
            "core/src/main/java/com/acme/TestDataFactory.java",
            "core/src/main/java/com/acme/ServiceTest.java",
            "core/src/latest/java/com/acme/Svc.java",
            "src/com/acme/test/Fixtures.java",
            "src/main/java/com/acme/tests/Fixtures.java",
        ] {
            assert!(!is_test(prod), "{prod} is not test code");
        }
    }

    /// JAVA-12: the JDK's own packages are the standard library; Jakarta EE and other
    /// `javax.` jars are dependencies.
    #[test]
    fn classifies_jdk_packages_as_stdlib() {
        for jdk in [
            "java.util.List",
            "javax.swing.JFrame",
            "javax.xml.parsers",
            "javax.annotation.processing.Processor",
            "jdk.jfr.Recording",
            "com.sun.net.httpserver.HttpServer",
            "sun.misc.Unsafe",
            "org.w3c.dom.Node",
        ] {
            assert!(JavaAdapter.is_stdlib_import(jdk), "{jdk} is the JDK's");
        }
        for library in [
            "javax.servlet.http.HttpServletRequest",
            "javax.persistence.EntityManager",
            "javax.inject.Inject",
            "javax.ws.rs.GET",
            "javax.annotation.Nullable",
            "jdkfoo.Bar",
            "com.sun.jersey.Api",
            "javax.xml.bind.JAXBContext",
            "javax.xml.ws.Service",
            "javax.xml.soap.SOAPMessage",
        ] {
            assert!(
                !JavaAdapter.is_stdlib_import(library),
                "{library} is a library"
            );
        }
        assert!(JavaAdapter.is_stdlib_qualifier("java/util/TimerTask"));
        assert!(!JavaAdapter.is_stdlib_qualifier("org/mockito/Mockito"));
    }

    #[test]
    fn exposes_object_method_origins_and_functional_arities() {
        assert_eq!(
            JavaAdapter.universal_object_method_origin("toString"),
            Some("java.lang.Object")
        );
        assert_eq!(
            JavaAdapter.universal_object_method_origin("getClass"),
            Some("java.lang.Object")
        );
        assert_eq!(JavaAdapter.universal_object_method_origin("size"), None);
        assert_eq!(
            JavaAdapter.library_functional_arity("java.lang.Runnable"),
            Some(0)
        );
        assert_eq!(
            JavaAdapter.library_functional_arity("java.util.function.Function<String, Integer>"),
            Some(1)
        );
        assert_eq!(
            JavaAdapter.library_functional_arity("java/util/function/BiFunction"),
            Some(2)
        );
        assert_eq!(
            JavaAdapter.library_functional_arity("java.lang.String"),
            None
        );
        assert_eq!(JavaAdapter.injected_binding_prefix(), None);
    }
}
