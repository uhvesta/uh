//! Rust language support for `uhdiff`.

extern crate alloc;

mod ast;
mod body;
mod context;
pub mod extract;

use std::path::Path;

use tree_sitter::Language;
use uhdiff_hir::hir;
use uhdiff_hir::language::{Adapter, LambdaTarget, Subtyping};
use uhdiff_hir::parse::treesitter::{ParseError, SourceParser};

/// Common Rust macros and prelude builtins.
const RUST_BUILTINS: &[&str] = &[
    "assert!",
    "assert_eq!",
    "assert_ne!",
    "dbg!",
    "drop",
    "eprint!",
    "eprintln!",
    "format!",
    "panic!",
    "print!",
    "println!",
    "todo!",
    "unimplemented!",
    "unreachable!",
    "vec!",
    "write!",
    "writeln!",
];

/// [`Adapter`] implementation for Rust.
#[derive(Debug, Clone, Copy, Default)]
#[non_exhaustive]
pub struct RustAdapter;

impl Adapter for RustAdapter {
    fn id(&self) -> &'static str {
        "rust"
    }

    fn matches_path(&self, path: &Path) -> bool {
        path.extension().and_then(|ext| ext.to_str()) == Some("rs")
    }

    fn is_test_path(&self, path: &Path) -> bool {
        let path_str = path.to_string_lossy();
        // Cargo's test targets: integration tests and benchmarks (plus their fixtures).
        let in_tests_dir = ["tests", "benches", "testdata"].iter().any(|dir| {
            path_str.starts_with(&format!("{dir}/")) || path_str.contains(&format!("/{dir}/"))
        });
        let has_test_name = path
            .file_name()
            .and_then(|name| name.to_str())
            .is_some_and(|name| name.ends_with("_test.rs") || name.ends_with("_tests.rs"));
        in_tests_dir || has_test_name
    }

    fn file_os_tags(&self, _rel_path: &str, _source: &str) -> Vec<String> {
        Vec::new()
    }

    fn stdlib_supertypes(&self, ty: &str) -> &'static [&'static str] {
        match ty {
            "Vec" => &["slice"],
            "PathBuf" => &["Path"],
            "OsString" => &["OsStr"],
            "CString" => &["CStr"],
            _ => &[],
        }
    }

    /// The crate a file belongs to: the directory holding its `src/` root (`"impl"` for
    /// `impl/src/lib.rs`), else (`tests/`, `examples/`, `build.rs`) the file's directory.
    fn file_module(&self, rel_path: &str) -> Option<String> {
        let path = format!("/{rel_path}");
        let end = path.rfind("/src/").or_else(|| path.rfind('/'))?;
        Some(path.get(1..end).unwrap_or_default().to_owned())
    }

    fn resolve_import(&self, _importer_rel_path: &str, _spec: &str) -> Option<String> {
        None
    }

    /// Crate-internal module paths (`crate::x`, `self::x`, `super::x`) map to the module's
    /// files; other crates are external.
    fn resolve_import_candidates(&self, importer_rel_path: &str, spec: &str) -> Vec<String> {
        context::internal_import_candidates(importer_rel_path, spec)
    }

    fn mod_file_candidates(&self, declarer_rel_path: &str, name: &str) -> Vec<String> {
        context::mod_file_candidates(declarer_rel_path, name)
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

    fn implicit_self_bare_calls(&self) -> bool {
        false
    }

    fn package_function_values_reassignable(&self) -> bool {
        false
    }
    fn bare_call_dir_fallback(&self) -> bool {
        false
    }

    fn bare_call_global_fallback(&self) -> bool {
        true
    }

    fn self_calls_dispatch_to_overrides(&self) -> bool {
        false
    }
    /// A type implements a trait only through an `impl Trait for T` block.
    fn subtyping(&self) -> Subtyping {
        Subtyping::Nominal
    }

    fn types_have_provided_methods(&self) -> bool {
        true
    }

    /// A trait `impl` records its trait on every member; an inherent `impl` records none.
    fn trait_members_record_implements(&self) -> bool {
        true
    }

    /// A type may hold several methods of one name, one per trait it implements
    /// (`impl From<A> for X` and `impl From<B> for X`).
    fn overloading(&self) -> bool {
        true
    }

    fn overloads_accumulate_across_bases(&self) -> bool {
        false
    }

    fn nested_types_match_simple_name(&self) -> bool {
        true
    }

    fn module_imports_scope_unknown_types(&self) -> bool {
        false
    }

    fn bare_calls_search_imported_files(&self) -> bool {
        false
    }

    fn extract(&self, source: &str) -> Result<hir::File, ParseError> {
        extract::file(source)
    }

    fn is_stdlib_import(&self, import_path: &str) -> bool {
        matches!(
            import_path.split("::").next(),
            Some("std" | "core" | "alloc" | "proc_macro")
        )
    }

    fn is_builtin(&self, name: &str) -> bool {
        RUST_BUILTINS.contains(&name)
            || matches!(
                name,
                "cfg!"
                    | "compile_error!"
                    | "concat!"
                    | "debug_assert!"
                    | "debug_assert_eq!"
                    | "debug_assert_ne!"
                    | "env!"
                    | "include!"
                    | "include_bytes!"
                    | "include_str!"
                    | "matches!"
                    | "option_env!"
                    | "stringify!"
                    | "Some"
                    | "Ok"
                    | "Err"
            )
    }

    fn library_lambda_param(&self, target: LambdaTarget<'_>, param_index: u32) -> Option<String> {
        if let LambdaTarget::Functional { type_text } = target {
            fn_type_param(type_text, param_index)
        } else {
            None
        }
    }

    fn is_builtin_method(&self, name: &str) -> bool {
        matches!(
            name,
            "as_bytes"
                | "as_deref"
                | "as_mut"
                | "as_ref"
                | "as_str"
                | "chars"
                | "clone"
                | "cloned"
                | "collect"
                | "contains"
                | "copied"
                | "ends_with"
                | "enumerate"
                | "expect"
                | "extend"
                | "filter"
                | "filter_map"
                | "find"
                | "first"
                | "flat_map"
                | "flatten"
                | "fold"
                | "get"
                | "get_mut"
                | "insert"
                | "into"
                | "into_iter"
                | "is_empty"
                | "is_err"
                | "is_none"
                | "is_ok"
                | "is_some"
                | "is_some_and"
                | "iter"
                | "iter_mut"
                | "join"
                | "kind"
                | "last"
                | "len"
                | "lines"
                | "map"
                | "map_err"
                | "map_or"
                | "map_or_else"
                | "next"
                | "ok"
                | "ok_or"
                | "ok_or_else"
                | "or_default"
                | "or_else"
                | "or_insert"
                | "or_insert_with"
                | "parse"
                | "pop"
                | "push"
                | "push_str"
                | "remove"
                | "replace"
                | "sort"
                | "split"
                | "starts_with"
                | "strip_prefix"
                | "strip_suffix"
                | "take"
                | "to_owned"
                | "to_string"
                | "trim"
                | "unwrap"
                | "unwrap_or"
                | "unwrap_or_default"
                | "unwrap_or_else"
                | "values"
                | "zip"
        )
    }

    fn is_stdlib_qualifier(&self, qualifier: &str) -> bool {
        matches!(
            qualifier,
            "std"
                | "core"
                | "alloc"
                | "proc_macro"
                | "Path"
                | "PathBuf"
                | "String"
                | "Vec"
                | "Box"
                | "Rc"
                | "Arc"
                | "Option"
                | "Result"
                | "LockResult"
                | "Iterator"
                | "HashMap"
                | "HashSet"
                | "BTreeMap"
                | "BTreeSet"
                | "VecDeque"
                | "Command"
                | "File"
                | "Metadata"
                | "ReadDir"
                | "DirEntry"
                | "SystemTime"
                | "TcpListener"
                | "TcpStream"
                | "Fmt"
                | "fmt"
                | "io"
                | "fs"
                | "env"
                | "mem"
                | "ptr"
                | "slice"
                | "slice_u8"
                | "tuple"
                | "str"
                | "bool"
                | "char"
                | "u8"
                | "u16"
                | "u32"
                | "u64"
                | "u128"
                | "usize"
                | "i8"
                | "i16"
                | "i32"
                | "i64"
                | "i128"
                | "isize"
                | "f32"
                | "f64"
                | "process"
                | "thread"
                | "sync"
                | "time"
        )
    }
}

/// Extracts the `param_index`-th parameter type from a lowered Rust function type
/// (`"func(WorkerThread) -> Result"` -> `Some("WorkerThread")` for index 0).
pub(crate) fn fn_type_param(type_text: &str, param_index: u32) -> Option<String> {
    let trimmed = type_text.trim();
    let rest = trimmed
        .strip_prefix("func(")
        .or_else(|| trimmed.strip_prefix("fn("))?;
    let mut depth: u32 = 1;
    let mut close_pos = None;
    for (byte_idx, ch) in rest.char_indices() {
        match ch {
            '(' | '<' | '[' | '{' => depth = depth.saturating_add(1),
            ')' | '>' | ']' | '}' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    close_pos = Some(byte_idx);
                    break;
                }
            }
            _ => {}
        }
    }
    let param_list = rest.get(..close_pos?)?;
    let target_idx = usize::try_from(param_index).ok()?;
    let mut parts = Vec::new();
    let mut part_start: usize = 0;
    let mut nest: u32 = 0;
    for (byte_idx, ch) in param_list.char_indices() {
        match ch {
            '(' | '<' | '[' | '{' => nest = nest.saturating_add(1),
            ')' | '>' | ']' | '}' => nest = nest.saturating_sub(1),
            ',' if nest == 0 => {
                if let Some(segment) = param_list.get(part_start..byte_idx) {
                    parts.push(segment.trim());
                }
                part_start = byte_idx.saturating_add(1);
            }
            _ => {}
        }
    }
    if let Some(tail) = param_list.get(part_start..) {
        let trimmed_tail = tail.trim();
        if !trimmed_tail.is_empty() {
            parts.push(trimmed_tail);
        }
    }
    let found = parts.get(target_idx).copied()?;
    if found.is_empty()
        || found == "_"
        || (found.contains('#')
            && !found.ends_with("#assoc")
            && !found.ends_with("#ext")
            && !found.ends_with("#generic"))
    {
        return None;
    }
    Some(found.strip_suffix("#ext").unwrap_or(found).to_owned())
}

/// Extracts the return-type slots from a lowered Rust function type
/// (`"func(A) -> Ret"` -> `Some(vec!["Ret"])`, `"func() -> (Option, T, T)"` -> `Some(vec!["Option", "T", "T"])`).
pub(crate) fn fn_type_return(type_text: &str) -> Option<Vec<String>> {
    let trimmed = type_text.trim();
    let rest = trimmed
        .strip_prefix("func(")
        .or_else(|| trimmed.strip_prefix("fn("))?;
    let mut depth: u32 = 1;
    let mut close_pos = None;
    for (byte_idx, ch) in rest.char_indices() {
        match ch {
            '(' | '<' | '[' | '{' => depth = depth.saturating_add(1),
            ')' | '>' | ']' | '}' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    close_pos = Some(byte_idx);
                    break;
                }
            }
            _ => {}
        }
    }
    let after_params = rest.get(close_pos?.saturating_add(1)..)?.trim();
    let ret_part = after_params.strip_prefix("->")?.trim();
    if ret_part.is_empty() || ret_part == "_" || ret_part == "()" {
        return None;
    }
    if let Some(inner) = ret_part
        .strip_prefix('(')
        .and_then(|tail| tail.strip_suffix(')'))
    {
        let mut slots = Vec::new();
        let mut part_start: usize = 0;
        let mut nest: u32 = 0;
        for (byte_idx, ch) in inner.char_indices() {
            match ch {
                '(' | '<' | '[' | '{' => nest = nest.saturating_add(1),
                ')' | '>' | ']' | '}' => nest = nest.saturating_sub(1),
                ',' if nest == 0 => {
                    if let Some(segment) = inner.get(part_start..byte_idx) {
                        slots.push(segment.trim().to_owned());
                    }
                    part_start = byte_idx.saturating_add(1);
                }
                _ => {}
            }
        }
        if let Some(tail) = inner.get(part_start..) {
            let trimmed_tail = tail.trim();
            if !trimmed_tail.is_empty() {
                slots.push(trimmed_tail.to_owned());
            }
        }
        if slots.is_empty() {
            return None;
        }
        return Some(slots);
    }
    Some(vec![ret_part.to_owned()])
}

/// Returns the Tree-sitter [`Language`] grammar for Rust.
#[must_use]
pub fn language() -> Language {
    tree_sitter_rust::LANGUAGE.into()
}

/// Creates a reusable [`SourceParser`] configured for Rust source files.
///
/// # Errors
///
/// Returns [`ParseError::LanguageVersionMismatch`] if the `tree-sitter-rust` grammar ABI
/// does not match the linked `tree-sitter` runtime.
pub fn new_parser() -> Result<SourceParser, ParseError> {
    SourceParser::new(&language())
}

#[cfg(test)]
mod tests {
    use uhdiff_hir::hir::CallableKind;
    use uhdiff_hir::language::Adapter as _;

    use super::{RustAdapter, new_parser};

    #[test]
    fn records_where_macros_are_in_textual_scope() {
        let source = concat!(
            "macro_rules! tri { ($e:expr) => { $e } }\n",
            "#[macro_use]\n",
            "mod macros;\n",
            "pub mod de;\n",
            "#[path = \"x/y.rs\"]\n",
            "mod elsewhere;\n",
            "mod inline { mod hidden; }\n",
        );
        let hir = RustAdapter
            .extract(source)
            .expect("valid Rust should extract");
        let decls: Vec<(&str, bool, bool)> = hir
            .mod_decls
            .iter()
            .map(|decl| (decl.name.as_str(), decl.inline, decl.macro_use))
            .collect();
        assert_eq!(
            decls,
            vec![
                ("macros", false, true),
                ("de", false, false),
                ("inline", true, false)
            ]
        );
        let tri = hir.callables.first().map(|callable| callable.kind);
        assert_eq!(tri, Some(CallableKind::Macro));
    }

    #[test]
    fn finds_an_out_of_line_modules_files() {
        let files = |declarer: &str| RustAdapter.mod_file_candidates(declarer, "de");
        assert_eq!(files("src/lib.rs"), ["src/de.rs", "src/de/mod.rs"]);
        assert_eq!(
            files("src/read/mod.rs"),
            ["src/read/de.rs", "src/read/de/mod.rs"]
        );
        assert_eq!(
            files("src/read.rs"),
            ["src/read/de.rs", "src/read/de/mod.rs"]
        );
        assert_eq!(
            files("src/bin/tool.rs"),
            ["src/bin/de.rs", "src/bin/de/mod.rs"]
        );
        assert_eq!(files("tests/it.rs"), ["tests/de.rs", "tests/de/mod.rs"]);
        assert_eq!(
            files("src/tests/it.rs"),
            ["src/tests/it/de.rs", "src/tests/it/de/mod.rs"]
        );
        assert_eq!(
            files("x/lib.rs"),
            ["x/de.rs", "x/de/mod.rs", "x/lib/de.rs", "x/lib/de/mod.rs"]
        );
    }

    #[test]
    fn parses_valid_rust_source() {
        let source = "fn main() { println!(\"hi\"); }\n";
        let mut parser = new_parser().expect("Rust grammar should load");
        let tree = parser.parse(source).expect("valid Rust should parse");
        assert_eq!(tree.root_node().kind(), "source_file");
        assert!(!tree.root_node().has_error());
    }

    #[test]
    fn lowers_range_map_collect_into_wildcard_vec() {
        let source = concat!(
            "pub struct Job;\n",
            "impl Job { pub fn new() -> Self { Self } pub fn execute(&self) {} }\n",
            "pub fn f(n: usize) {\n",
            "    let jobs: Vec<_> = (0..n).map(|_| Job::new()).collect();\n",
            "    jobs.iter().for_each(|j| j.execute());\n",
            "}\n",
        );
        let hir = RustAdapter.extract(source).expect("valid Rust");
        let bindings: Vec<_> = hir
            .bindings
            .iter()
            .map(|binding| {
                (
                    &binding.name,
                    &binding.source,
                    binding.scope_span,
                    binding.span,
                )
            })
            .collect();
        assert!(
            bindings.iter().any(|(name, src, _, _)| {
                *name == "jobs#elem" && format!("{src:?}").contains("#elem")
            }) && bindings.iter().any(|(name, src, _, _)| {
                name.starts_with("#t")
                    && name.ends_with("#elem")
                    && format!("{src:?}").contains("Job.new()")
            }),
            "unexpected bindings: {bindings:#?}"
        );
    }
}
