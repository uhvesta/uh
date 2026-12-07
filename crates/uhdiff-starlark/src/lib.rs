//! Starlark (`.bzl`, `BUILD`, `WORKSPACE`) language support for `uhdiff`.

extern crate alloc;

pub(crate) mod ast;
pub mod extract;

use std::path::Path;

use tree_sitter::Language;
use uhdiff_hir::hir;
use uhdiff_hir::language::{
    Adapter, FinishedType, LambdaTarget, LibraryCall, Subtyping, TypeOracle,
};
use uhdiff_hir::parse::treesitter::{ParseError, SourceParser};

/// Starlark language built-in functions.
const STARLARK_BUILTINS: &[&str] = &[
    "abs",
    "all",
    "any",
    "bool",
    "dict",
    "dir",
    "enumerate",
    "fail",
    "float",
    "getattr",
    "hasattr",
    "hash",
    "int",
    "len",
    "list",
    "max",
    "min",
    "print",
    "range",
    "repr",
    "reversed",
    "set",
    "sorted",
    "str",
    "tuple",
    "type",
    "zip",
];

/// Bazel's predeclared `.bzl` / `BUILD` globals: rule-definition functions, global
/// functions and built-in providers (<https://bazel.build/rules/lib/globals>).
const BAZEL_GLOBALS: &[&str] = &[
    "AnalysisTestResultInfo",
    "CcInfo",
    "CcToolchainConfigInfo",
    "DebugPackageInfo",
    "DefaultInfo",
    "ExecutionInfo",
    "InstrumentedFilesInfo",
    "JavaInfo",
    "JavaPluginInfo",
    "Label",
    "OutputGroupInfo",
    "PackageSpecificationInfo",
    "ProtoInfo",
    "PyInfo",
    "PyRuntimeInfo",
    "RunEnvironmentInfo",
    "analysis_test_transition",
    "archive_override",
    "aspect",
    "attr",
    "bazel_dep",
    "bind",
    "config_setting",
    "configuration_field",
    "depset",
    "exec_group",
    "exec_transition",
    "exports_files",
    "filegroup",
    "flag_alias",
    "genrule",
    "git_override",
    "glob",
    "include",
    "inject_repo",
    "licenses",
    "local_path_override",
    "macro",
    "materializer_rule",
    "module",
    "module_extension",
    "multiple_version_override",
    "native",
    "override_repo",
    "package",
    "package_group",
    "package_name",
    "provider",
    "register_execution_platforms",
    "register_toolchains",
    "repo_name",
    "repository_name",
    "repository_rule",
    "rule",
    "select",
    "single_version_override",
    "struct",
    "subpackages",
    "subrule",
    "tag_class",
    "test_suite",
    "toolchain",
    "toolchain_type",
    "transition",
    "use_extension",
    "use_repo",
    "use_repo_rule",
    "visibility",
    "workspace",
];

/// The [`BAZEL_GLOBALS`] that are native rules: a BUILD file calling one instantiates a
/// target of that rule (`native.genrule`), unlike global functions (`glob`, `package`).
const NATIVE_RULE_GLOBALS: &[&str] = &[
    "config_setting",
    "filegroup",
    "genrule",
    "test_suite",
    "toolchain",
    "toolchain_type",
];

/// Whether a bare module-level call of `name` (not defined or loaded in the file) is a
/// Starlark builtin or a Bazel global function rather than a native rule: in a BUILD,
/// `WORKSPACE` or `MODULE.bazel` file every other predeclared callable name is a native
/// rule (`cc_library`, `genrule`, `local_repository`), i.e. `native.<name>`.
pub(crate) fn is_global_function(name: &str) -> bool {
    STARLARK_BUILTINS.contains(&name)
        || (BAZEL_GLOBALS.contains(&name) && !NATIVE_RULE_GLOBALS.contains(&name))
}

/// Methods of Starlark's built-in types (`str`, `list`, `dict`, `depset`) and of Bazel's
/// built-in objects (`Args`, `actions`, `runfiles`, `File`).
const STARLARK_BUILTIN_METHODS: &[&str] = &[
    "add",
    "add_all",
    "add_joined",
    "append",
    "args",
    "capitalize",
    "clear",
    "codepoints",
    "count",
    "declare_directory",
    "declare_file",
    "declare_symlink",
    "elems",
    "endswith",
    "expand_location",
    "expand_template",
    "extend",
    "find",
    "format",
    "get",
    "index",
    "insert",
    "isalnum",
    "isalpha",
    "isdigit",
    "islower",
    "isspace",
    "istitle",
    "isupper",
    "items",
    "join",
    "keys",
    "lower",
    "lstrip",
    "merge",
    "merge_all",
    "partition",
    "pop",
    "popitem",
    "remove",
    "removeprefix",
    "removesuffix",
    "replace",
    "rfind",
    "rindex",
    "rpartition",
    "rsplit",
    "rstrip",
    "run",
    "run_shell",
    "set_param_file_format",
    "setdefault",
    "split",
    "splitlines",
    "startswith",
    "strip",
    "symlink",
    "template_dict",
    "title",
    "to_list",
    "update",
    "upper",
    "use_param_file",
    "values",
    "write",
];

/// Bazel's predeclared global modules (`native.glob`, `config.bool`, `platform_common.X`)
/// and the implicit context objects passed to implementation functions.
const BAZEL_MODULES: &[&str] = &[
    "apple_common",
    "attr",
    "bazel",
    "cc_common",
    "config",
    "config_common",
    "coverage_common",
    "ctx",
    "java_common",
    "json",
    "module_ctx",
    "native",
    "platform_common",
    "proto",
    "proto_common",
    "repository_ctx",
    "testing",
];

/// Functions of Bazel's rule context (<https://bazel.build/rules/lib/builtins/ctx>).
const CTX_FUNCTIONS: &[&str] = &[
    "coverage_instrumented",
    "expand_location",
    "expand_make_variables",
    "new_file",
    "package_relative_label",
    "resolve_command",
    "resolve_tools",
    "runfiles",
    "target_platform_has_constraint",
    "tokenize",
];

/// Functions of `ctx.actions` (<https://bazel.build/rules/lib/builtins/actions>).
const CTX_ACTIONS_FUNCTIONS: &[&str] = &[
    "args",
    "declare_directory",
    "declare_file",
    "declare_shareable_artifact",
    "declare_symlink",
    "do_nothing",
    "expand_template",
    "map_directory",
    "run",
    "run_shell",
    "symlink",
    "template_dict",
    "transform_info_file",
    "transform_version_file",
    "write",
];

/// Functions of a `Label` (`ctx.label.relative(..)`).
const LABEL_FUNCTIONS: &[&str] = &["relative", "same_package_label"];

/// Bazel's configuration fragments (`ctx.fragments.cpp`,
/// <https://bazel.build/rules/lib/fragments>); their members vary by Bazel version.
const CTX_FRAGMENTS: &[&str] = &[
    "apple",
    "bazel_android",
    "bazel_py",
    "coverage",
    "cpp",
    "j2objc",
    "java",
    "objc",
    "platform",
    "proto",
    "py",
];

/// Functions of a repository rule's context
/// (<https://bazel.build/rules/lib/builtins/repository_ctx>).
const REPOSITORY_CTX_FUNCTIONS: &[&str] = &[
    "delete",
    "download",
    "download_and_extract",
    "execute",
    "extract",
    "file",
    "getenv",
    "patch",
    "path",
    "read",
    "rename",
    "repo_metadata",
    "report_progress",
    "symlink",
    "template",
    "watch",
    "watch_tree",
    "which",
];

/// Functions of a module extension's context
/// (<https://bazel.build/rules/lib/builtins/module_ctx>).
const MODULE_CTX_FUNCTIONS: &[&str] = &[
    "download",
    "download_and_extract",
    "execute",
    "extension_metadata",
    "extract",
    "file",
    "getenv",
    "is_dev_dependency",
    "path",
    "read",
    "report_progress",
    "watch",
    "which",
];

/// Whether `member` is a function Bazel's API has at the attribute path `path` of a
/// context object of type `ty` (`ctx`, `repository_ctx`, `module_ctx`): `ctx.runfiles`,
/// `ctx.actions.run`, `ctx.label.relative`, any member of a configuration fragment
/// (`ctx.fragments.cpp.<member>`), `repository_ctx.execute`. Anything else on a value that
/// is such a context only by its name is no API call.
pub(crate) fn ctx_api_member(ty: &str, path: &[&str], member: &str) -> bool {
    match (ty, path) {
        ("ctx", []) => CTX_FUNCTIONS.contains(&member),
        ("ctx", ["actions"]) => CTX_ACTIONS_FUNCTIONS.contains(&member),
        ("ctx", ["label"]) => LABEL_FUNCTIONS.contains(&member),
        ("ctx", ["fragments", fragment]) => CTX_FRAGMENTS.contains(fragment),
        ("repository_ctx", []) => REPOSITORY_CTX_FUNCTIONS.contains(&member),
        ("module_ctx", []) => MODULE_CTX_FUNCTIONS.contains(&member),
        _ => false,
    }
}

/// Whether a file named `name` is Starlark by its name alone (an allow-list; Bazel's file
/// names are case-sensitive): `BUILD`, `BUILD.bazel`, `WORKSPACE`, `WORKSPACE.bazel`,
/// `WORKSPACE.bzlmod`, `MODULE.bazel`, `REPO.bazel`, a module file fragment
/// (`deps.MODULE.bazel`), or a build file written for another repository (the `build_file`
/// of a repository rule) in one of the forms that say so in the name: `zlib.BUILD`,
/// `zlib.BUILD.bazel`, `BUILD.zlib.bazel`. A bare `BUILD.<suffix>` is not one: that is how
/// test data and golden files are named (gazelle's `BUILD.in` / `BUILD.out`, `BUILD.want`,
/// `BUILD.golden`, `BUILD.old`), as are templates and other tools' files (`BUILD.gn`,
/// `BUILD.tpl`).
fn is_starlark_file_name(name: &str) -> bool {
    matches!(
        name,
        "BUILD"
            | "BUILD.bazel"
            | "WORKSPACE"
            | "WORKSPACE.bazel"
            | "WORKSPACE.bzlmod"
            | "MODULE.bazel"
            | "REPO.bazel"
    ) || name
        .strip_suffix(".MODULE.bazel")
        .is_some_and(|stem| !stem.is_empty())
        || name
            .strip_suffix(".BUILD.bazel")
            .or_else(|| name.strip_suffix(".BUILD"))
            .is_some_and(|stem| !stem.is_empty())
        || name
            .strip_prefix("BUILD.")
            .and_then(|rest| rest.strip_suffix(".bazel"))
            .is_some_and(|repo| !repo.is_empty())
}

/// [`Adapter`] implementation for Starlark (`.bzl`, `BUILD`, `WORKSPACE`).
#[derive(Debug, Clone, Copy, Default)]
#[non_exhaustive]
pub struct StarlarkAdapter;

impl Adapter for StarlarkAdapter {
    fn id(&self) -> &'static str {
        "starlark"
    }

    /// A `load`ed Starlark symbol may be a struct whose fields are called
    /// (`native.cc_library`), so it is treated as a namespace: the default `true`.
    fn external_module_members_are_namespaces(&self) -> bool {
        true
    }

    /// Capitalized Starlark names are providers and macros, both called like functions, so a
    /// capitalized call is not taken as a construction: the default `false`.
    fn capitalized_calls_construct(&self) -> bool {
        false
    }

    /// Starlark has no inheritance: unknown (`None`), the default.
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
        let name = path
            .file_name()
            .and_then(|name| name.to_str())
            .unwrap_or("");
        if is_starlark_file_name(name) {
            return true;
        }
        matches!(
            path.extension().and_then(|ext| ext.to_str()),
            Some("bzl" | "star")
        )
    }

    fn is_test_path(&self, path: &Path) -> bool {
        // A `tests/` or `testdata/` directory anywhere in the path, the workspace root's
        // included (`testdata/x.bzl` has no leading separator).
        let in_tests_dir = path
            .parent()
            .into_iter()
            .flat_map(Path::components)
            .any(|part| matches!(part.as_os_str().to_str(), Some("tests" | "testdata")));
        let has_test_name = path
            .file_name()
            .and_then(|name| name.to_str())
            .is_some_and(|name| name.ends_with("_test.bzl") || name.ends_with("_tests.bzl"));
        in_tests_dir || has_test_name
    }

    fn extract(&self, source: &str) -> Result<hir::File, ParseError> {
        extract::file(source)
    }

    fn is_stdlib_import(&self, import_path: &str) -> bool {
        import_path.starts_with("@bazel_tools//")
    }

    fn is_builtin(&self, name: &str) -> bool {
        STARLARK_BUILTINS.contains(&name) || BAZEL_GLOBALS.contains(&name)
    }

    fn library_lambda_param(&self, _target: LambdaTarget<'_>, _param_index: u32) -> Option<String> {
        None
    }

    fn is_builtin_method(&self, name: &str) -> bool {
        STARLARK_BUILTIN_METHODS.contains(&name)
    }

    fn is_stdlib_qualifier(&self, qualifier: &str) -> bool {
        BAZEL_MODULES.contains(&qualifier)
    }

    fn stdlib_supertypes(&self, _ty: &str) -> &'static [&'static str] {
        &[]
    }

    /// Starlark files have no OS build constraints.
    fn file_os_tags(&self, _rel_path: &str, _source: &str) -> Vec<String> {
        Vec::new()
    }

    fn file_module(&self, _rel_path: &str) -> Option<String> {
        None
    }

    /// `//pkg:f.bzl` (also `@//`, `@@//`) is `pkg/f.bzl`; a package-relative `:f.bzl` is
    /// `f.bzl` in the loading file's directory. Other repositories' labels are external.
    fn resolve_import(&self, importer_rel_path: &str, spec: &str) -> Option<String> {
        resolve_label(importer_rel_path, spec).into_iter().next()
    }

    /// A package-relative label lives in the loading file's package: its own directory or,
    /// when that directory has no `BUILD` file, the nearest ancestor that does.
    fn resolve_import_candidates(&self, importer_rel_path: &str, spec: &str) -> Vec<String> {
        resolve_label(importer_rel_path, spec)
    }

    /// Starlark has no classes, so there is no implicit receiver.
    fn implicit_self_bare_calls(&self) -> bool {
        false
    }

    /// Every `.bzl` file is its own module: other files' names arrive only via `load()`.
    fn package_function_values_reassignable(&self) -> bool {
        false
    }
    fn bare_call_dir_fallback(&self) -> bool {
        false
    }

    /// A bare name that is neither defined nor loaded is a builtin (or an error): it never
    /// means some other file's function.
    fn bare_call_global_fallback(&self) -> bool {
        false
    }

    /// An undeclared name is a builtin the adapter lists, or a rule of an unresolved `load`.
    fn undeclared_bare_names_are_globals(&self) -> bool {
        false
    }

    fn is_global_object(&self, _name: &str) -> bool {
        false
    }

    /// No classes, no overriding.
    fn self_calls_dispatch_to_overrides(&self) -> bool {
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
        false
    }

    /// Starlark types (structs, providers) never nest.
    fn nested_types_match_simple_name(&self) -> bool {
        false
    }

    /// `load()` binds names explicitly; nothing is in scope wholesale.
    fn module_imports_scope_unknown_types(&self) -> bool {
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
    /// Only assignments bind locals, so no use reads a later one; one declared after a use
    /// hides outer bindings of its name there (the core's Python and Starlark rule).
    fn locals_type_uses_before_them(&self) -> bool {
        false
    }
    fn interface_literal_methods(&self, _literal: &str) -> Option<Vec<hir::MethodSig>> {
        None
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

/// Maps a `load()` label to the repo-relative files it may name, most likely first.
///
/// `//pkg:f.bzl` (or `@//`, `@@//`, legacy `//pkg/f.bzl`) is `pkg/f.bzl`; a package-relative
/// `:f.bzl` (or bare `f.bzl`) is `f.bzl` under the loading file's directory, then under each
/// ancestor (the package may be an ancestor without a `BUILD` file in between). Labels of
/// other repositories map to nothing.
///
/// This sees one file only. The index, which sees the workspace, settles what a
/// main-repository label is relative to (the nearest directory holding a `MODULE.bazel` or
/// `WORKSPACE` file, for a ruleset's nested example workspaces), which other repository
/// names are workspace directories (`module(repo_name =)`, `local_path_override`), and that
/// a `build_file` overlay's labels name the repository it is written for.
#[must_use]
pub fn resolve_label(importer_rel_path: &str, spec: &str) -> Vec<String> {
    let label = spec.trim();
    let main = label
        .strip_prefix("@@//")
        .or_else(|| label.strip_prefix("@//"))
        .or_else(|| label.strip_prefix("//"));
    if let Some(rest) = main {
        let path = match rest.split_once(':') {
            Some(("", target)) => target.to_owned(),
            Some((pkg, target)) => format!("{}/{target}", pkg.trim_end_matches('/')),
            None => rest.to_owned(),
        };
        return vec![path];
    }
    if label.starts_with('@') || label.is_empty() {
        return Vec::new();
    }
    let target = label.trim_start_matches(':');
    let mut dir = importer_rel_path
        .rsplit_once('/')
        .map_or("", |(parent, _file)| parent);
    let mut candidates = Vec::new();
    loop {
        candidates.push(if dir.is_empty() {
            target.to_owned()
        } else {
            format!("{dir}/{target}")
        });
        if dir.is_empty() {
            break;
        }
        dir = dir.rsplit_once('/').map_or("", |(parent, _child)| parent);
    }
    candidates
}

/// Returns the Tree-sitter [`Language`] grammar used to parse Starlark.
#[must_use]
pub fn language() -> Language {
    tree_sitter_python::LANGUAGE.into()
}

/// Creates a reusable [`SourceParser`] configured for Starlark files.
///
/// # Errors
///
/// Returns [`ParseError::LanguageVersionMismatch`] if the grammar ABI does not match.
pub fn new_parser() -> Result<SourceParser, ParseError> {
    SourceParser::new(&language())
}

#[cfg(test)]
mod tests {
    use super::resolve_label;

    #[test]
    fn resolves_main_repo_and_package_relative_labels() {
        assert_eq!(
            resolve_label("x/BUILD", "//lib:paths.bzl"),
            ["lib/paths.bzl"]
        );
        assert_eq!(
            resolve_label("x/BUILD", "@//lib/sub:a/b.bzl"),
            ["lib/sub/a/b.bzl"]
        );
        assert_eq!(resolve_label("x/BUILD", "@@//:defs.bzl"), ["defs.bzl"]);
        assert_eq!(
            resolve_label("rules/private/x.bzl", ":y.bzl"),
            ["rules/private/y.bzl", "rules/y.bzl", "y.bzl"]
        );
        assert_eq!(resolve_label("x.bzl", ":y.bzl"), ["y.bzl"]);
        assert_eq!(
            resolve_label("x/BUILD", "@rules_cc//cc:defs.bzl"),
            Vec::<String>::new()
        );
    }

    #[test]
    fn root_level_test_directories_are_test_paths() {
        use super::{Adapter as _, StarlarkAdapter};
        use std::path::Path;

        let adapter = StarlarkAdapter::default();
        for path in [
            "testdata/x.bzl",
            "tests/x.bzl",
            "pkg/testdata/x.bzl",
            "pkg/tests/sub/x.bzl",
            "pkg/defs_test.bzl",
        ] {
            assert!(adapter.is_test_path(Path::new(path)), "{path}");
        }
        for path in [
            "pkg/defs.bzl",
            "mytestdata/x.bzl",
            "pkg/tests.bzl",
            "testdata.bzl",
        ] {
            assert!(!adapter.is_test_path(Path::new(path)), "{path}");
        }
    }
}
