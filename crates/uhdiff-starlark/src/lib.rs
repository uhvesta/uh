//! Starlark (`.bzl`, `BUILD`, `WORKSPACE`) language support for `uhdiff`.

extern crate alloc;

pub(crate) mod ast;
pub mod extract;

use std::path::Path;

use tree_sitter::Language;
use uhdiff_hir::hir;
use uhdiff_hir::language::{Adapter, LambdaTarget, Subtyping};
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
    "aspect",
    "attr",
    "bazel_dep",
    "config_setting",
    "configuration_field",
    "depset",
    "exec_group",
    "exec_transition",
    "exports_files",
    "filegroup",
    "genrule",
    "glob",
    "include",
    "licenses",
    "macro",
    "materializer_rule",
    "module",
    "module_extension",
    "native",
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
];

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

/// [`Adapter`] implementation for Starlark (`.bzl`, `BUILD`, `WORKSPACE`).
#[derive(Debug, Clone, Copy, Default)]
#[non_exhaustive]
pub struct StarlarkAdapter;

impl Adapter for StarlarkAdapter {
    fn id(&self) -> &'static str {
        "starlark"
    }

    fn matches_path(&self, path: &Path) -> bool {
        let name = path
            .file_name()
            .and_then(|name| name.to_str())
            .unwrap_or("");
        if matches!(
            name,
            "BUILD" | "BUILD.bazel" | "WORKSPACE" | "WORKSPACE.bazel" | "MODULE.bazel"
        ) {
            return true;
        }
        matches!(
            path.extension().and_then(|ext| ext.to_str()),
            Some("bzl" | "star")
        )
    }

    fn is_test_path(&self, path: &Path) -> bool {
        let path_str = path.to_string_lossy();
        let in_tests_dir = path_str.contains("/tests/")
            || path_str.starts_with("tests/")
            || path_str.contains("/testdata/");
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
    fn later_glob_imports_shadow(&self) -> bool {
        false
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
}

/// Maps a `load()` label to the repo-relative files it may name, most likely first.
///
/// `//pkg:f.bzl` (or `@//`, `@@//`, legacy `//pkg/f.bzl`) is `pkg/f.bzl`; a package-relative
/// `:f.bzl` (or bare `f.bzl`) is `f.bzl` under the loading file's directory, then under each
/// ancestor (the package may be an ancestor without a `BUILD` file in between). Labels of
/// other repositories map to nothing.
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
}
