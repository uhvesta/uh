//! Rust language support for `uhdiff`.

extern crate alloc;

mod ast;
mod body;
mod context;
mod defer;
pub mod extract;
mod std_returns;
mod std_sigs;

use std::path::Path;

use tree_sitter::Language;
use uhdiff_hir::hir;
use uhdiff_hir::language::{
    Adapter, FinishedType, LAMBDA_RESULT, LambdaTarget, LibraryCall, Subtyping, TypeOracle,
};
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

/// The std types more than one module path names (`std` re-exporting `core` and `alloc`,
/// a type's own module beside its parent): see `RustAdapter::stdlib_type_alias`.
const STD_FACADE_TYPES: &[&str] = &[
    "Vec",
    "String",
    "Box",
    "Option",
    "Result",
    "Rc",
    "Arc",
    "Cow",
    "HashMap",
    "HashSet",
    "BTreeMap",
    "BTreeSet",
    "VecDeque",
    "Cell",
    "RefCell",
    "OnceCell",
    "Duration",
    "Range",
    "RangeInclusive",
    "Formatter",
    "Hash",
    "Hasher",
    "Borrow",
    "AtomicBool",
    "AtomicU8",
    "AtomicU16",
    "AtomicU32",
    "AtomicU64",
    "AtomicUsize",
    "AtomicI32",
    "AtomicI64",
    "AtomicIsize",
    "NonZeroU8",
    "NonZeroU16",
    "NonZeroU32",
    "NonZeroU64",
    "NonZeroUsize",
    "Peekable",
    "ToString",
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
            .is_some_and(|name| {
                // RUST-11 (partial): `#[cfg(test)] mod tests;` / `mod test_utils;` files.
                name.ends_with("_test.rs")
                    || name.ends_with("_tests.rs")
                    || matches!(name, "tests.rs" | "test_utils.rs")
            });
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

    fn undeclared_bare_names_are_globals(&self) -> bool {
        false
    }

    fn is_global_object(&self, _name: &str) -> bool {
        false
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
                | "OsStr"
                | "OsString"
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

    /// RUST3-5: `std` re-exports the types of `core` and `alloc` under the same sub-path
    /// (`alloc::collections::BTreeMap` is `std::collections::BTreeMap`), and a type's own
    /// module re-exports it one level up (`std::collections::btree_map::BTreeMap`). One
    /// type has one id: that of the module [`Self::stdlib_type_module`] names. A same-named
    /// type of another module (`core::sync::atomic::Ordering` beside `core::cmp::Ordering`)
    /// is a different type and keeps its own.
    fn stdlib_type_alias(&self, module: &str, ty: &str) -> Option<(&'static str, &'static str)> {
        let name = STD_FACADE_TYPES
            .iter()
            .copied()
            .find(|known| *known == ty)?;
        let canonical = self.stdlib_type_module(name)?;
        if canonical == module {
            return None;
        }
        let tail = |path: &'_ str| path.split_once("::").map(|(_, rest)| rest.to_owned());
        let written = tail(module)?;
        let declared = tail(canonical)?;
        (written == declared
            || written
                .strip_prefix(declared.as_str())
                .is_some_and(|rest| rest.starts_with("::")))
        .then_some((canonical, name))
    }
    fn stdlib_type_module(&self, ty: &str) -> Option<&'static str> {
        if let Some(module) = extract::prelude_module(ty) {
            return Some(module);
        }
        if context::is_primitive(ty) {
            return Some("core::primitive");
        }
        Some(match ty {
            "Path" | "PathBuf" => "std::path",
            "Rc" => "std::rc",
            "Arc" | "LockResult" | "Mutex" | "RwLock" | "OnceLock" | "Condvar" | "LazyLock" => {
                "std::sync"
            }
            "HashMap" | "HashSet" | "BTreeMap" | "BTreeSet" | "VecDeque" | "BinaryHeap" => {
                "std::collections"
            }
            "Command" | "Child" | "ChildStdin" | "ChildStdout" | "ChildStderr" | "Stdio"
            | "ExitStatus" | "Output" => "std::process",
            "File" | "Metadata" | "ReadDir" | "DirEntry" | "FileType" | "Permissions"
            | "OpenOptions" => "std::fs",
            "OsStr" | "OsString" | "CStr" | "CString" => "std::ffi",
            "Entry" | "OccupiedEntry" | "VacantEntry" => "std::collections::hash_map",
            "SystemTime" | "SystemTimeError" | "Instant" => "std::time",
            "TcpListener" | "TcpStream" => "std::net",
            "Sender" | "Receiver" | "SyncSender" => "std::sync::mpsc",
            "slice" | "slice_u8" => "core::slice",
            "Hash" | "Hasher" | "BuildHasherDefault" => "core::hash",
            "Formatter" | "Arguments" | "Debug" | "Display" | "DebugStruct" | "DebugTuple"
            | "DebugList" | "DebugSet" | "DebugMap" => "core::fmt",
            "Ordering" => "core::cmp",
            "BufReader" | "BufWriter" | "Write" | "Read" | "BufRead" | "Stdin" | "Stdout"
            | "Stderr" | "StdinLock" | "StdoutLock" | "StderrLock" | "Lines" | "Cursor" => {
                "std::io"
            }
            "JoinHandle" | "Scope" | "ScopedJoinHandle" | "LocalKey" => "std::thread",
            "AtomicBool" | "AtomicU8" | "AtomicU16" | "AtomicU32" | "AtomicU64" | "AtomicUsize"
            | "AtomicI32" | "AtomicI64" | "AtomicIsize" => "core::sync::atomic",
            "Range" | "RangeInclusive" => "core::ops",
            "NonZeroU8" | "NonZeroU16" | "NonZeroU32" | "NonZeroU64" | "NonZeroUsize" => {
                "core::num"
            }
            "Borrow" => "core::borrow",
            "Peekable" => "core::iter",
            "Cow" => "alloc::borrow",
            "Duration" => "core::time",
            "Cell" | "RefCell" | "OnceCell" => "core::cell",
            _ => return None,
        })
    }

    fn external_member_return(
        &self,
        is_stdlib: bool,
        owner: &str,
        member: &str,
        slot: usize,
    ) -> Option<&'static str> {
        std_returns::external_member_return(is_stdlib, owner, member, slot)
    }
    fn external_module_members_are_namespaces(&self) -> bool {
        // `std::io::Error`: a module's member may itself be a module.
        true
    }

    fn capitalized_calls_construct(&self) -> bool {
        // `Type::new(..)` constructs through a path, never a capitalized bare call.
        false
    }

    fn external_base_member(&self, _base: &str, _method: &str) -> Option<bool> {
        // A library trait or type may have any method through its impls.
        None
    }

    /// RUST3-R3 / RUST3-5: the std types whose method sets [`std_sigs::lacks_member`]
    /// lists (`Vec`, `String`, `str`, slices, `Option`, `Result`, the integers), and the
    /// crate roots, which declare no functions (`ext::core.rev`).
    fn lacks_stdlib_member(&self, target: &str) -> bool {
        std_sigs::lacks_member(target)
    }

    /// Returns `true` for standard transparent container, combinator, and interior-mutability
    /// slot accessors whose result comes from a workspace input rather than originating in std.
    fn stdlib_result_is_input(&self, target: &str) -> bool {
        is_transparent_stdlib_accessor(target)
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

    /// Declared parameter type for standard higher-order methods (`Option::map`, `Vec::retain`,
    /// `Iterator::map`, `LocalKey::with_borrow_mut`, `Scope::spawn`, etc.).
    fn library_param_type(&self, call: LibraryCall<'_>, arg_index: usize) -> Option<String> {
        rust_library_param_type(call, arg_index)
    }

    /// Infers generic type arguments for `type_params` by unifying `(param_pattern, arg_type)`
    /// pairs across references, generic containers, tuples, and `func(...)/Fn*` signatures.
    fn infer_type_arguments(
        &self,
        type_params: &[&str],
        pairs: &[(&str, &str)],
    ) -> Vec<Option<String>> {
        rust_infer_type_arguments(type_params, pairs)
    }

    /// Finishes a receiver type the extractor left to the workspace ([`defer`]).
    fn finish_type(
        &self,
        expr: &str,
        callee: &str,
        file: u32,
        oracle: &mut dyn TypeOracle,
    ) -> Option<FinishedType> {
        defer::finish(expr, callee, file, oracle)
    }

    /// The language has no declaration stubs: none, the default.
    fn declaration_stub_for(&self, _rel_path: &str) -> Vec<String> {
        Vec::new()
    }

    fn provided_method_trait(&self, method: &str) -> Option<&'static str> {
        Some(match method {
            "default" => "Default",
            "clone" | "clone_from" => "Clone",
            "to_string" => "ToString",
            "to_owned" => "ToOwned",
            "eq" | "ne" => "PartialEq",
            "partial_cmp" | "lt" | "le" | "gt" | "ge" => "PartialOrd",
            "cmp" | "max" | "min" | "clamp" => "Ord",
            "hash" => "Hash",
            "into" => "Into",
            "try_into" => "TryInto",
            "from" => "From",
            "try_from" => "TryFrom",
            _ => return None,
        })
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

/// Returns `true` for standard transparent container, combinator, and slot accessors whose
/// result comes from a typed workspace input rather than originating inside stdlib.
fn is_transparent_stdlib_accessor(target: &str) -> bool {
    let Some((head, method)) = target.rsplit_once('.') else {
        return false;
    };
    let (module, ty) = head
        .rsplit_once('.')
        .or_else(|| head.rsplit_once("::"))
        .map_or((head, None), |(mod_part, type_part)| {
            (mod_part, Some(type_part))
        });
    let is_std_mod = matches!(module.split("::").next(), Some("core" | "std" | "alloc"));
    if !is_std_mod {
        return false;
    }
    match (ty, method) {
        (
            Some("Option"),
            "get_or_insert_with"
            | "get_or_insert"
            | "get_or_insert_default"
            | "insert"
            | "unwrap"
            | "expect"
            | "unwrap_or"
            | "unwrap_or_else"
            | "unwrap_or_default"
            | "unwrap_unchecked"
            | "as_ref"
            | "as_mut"
            | "as_deref"
            | "as_deref_mut"
            | "take"
            | "replace"
            | "filter"
            | "map"
            | "and_then"
            | "or"
            | "or_else"
            | "ok_or"
            | "ok_or_else",
        )
        | (
            Some("Result"),
            "unwrap" | "expect" | "unwrap_or" | "unwrap_or_else" | "unwrap_or_default"
            | "unwrap_unchecked" | "as_ref" | "as_mut" | "as_deref" | "as_deref_mut" | "ok" | "err"
            | "map" | "and_then" | "or" | "or_else",
        )
        | (
            Some("LocalKey"),
            "with" | "try_with" | "with_borrow" | "with_borrow_mut" | "take" | "replace",
        )
        | (
            Some("RefCell"),
            "borrow" | "borrow_mut" | "into_inner" | "take" | "replace" | "get_mut",
        )
        | (Some("Cell"), "get" | "take" | "replace" | "into_inner")
        | (
            Some("OnceCell" | "OnceLock"),
            "get" | "get_mut" | "get_or_init" | "take" | "into_inner",
        )
        | (
            Some("Mutex" | "RwLock"),
            "lock" | "try_lock" | "read" | "write" | "try_read" | "try_write" | "into_inner"
            | "get_mut",
        )
        | (
            Some("Vec" | "VecDeque" | "slice"),
            "get" | "get_mut" | "first" | "last" | "pop" | "iter" | "iter_mut" | "into_iter",
        )
        | (
            Some("HashMap" | "BTreeMap"),
            "get" | "get_mut" | "remove" | "iter" | "iter_mut" | "into_iter" | "values"
            | "values_mut",
        )
        | (
            Some("Iterator" | "Peekable"),
            "next" | "find" | "find_map" | "map" | "filter" | "filter_map" | "flat_map" | "flatten"
            | "collect" | "peek" | "peek_mut",
        ) => true,
        (None, "get" | "get_mut" | "first" | "last" | "iter" | "iter_mut")
            if module == "core::slice" || module == "std::slice" =>
        {
            true
        }
        _ => false,
    }
}

/// Splits top-level comma-separated arguments inside `text` (respecting `<...>`, `(...)`,
/// `[...]`).
fn split_top_level_types(text: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut start = 0_usize;
    let mut depth = 0_u32;
    for (idx, ch) in text.char_indices() {
        match ch {
            '<' | '(' | '[' | '{' => depth = depth.saturating_add(1),
            '>' | ')' | ']' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                if let Some(seg) = text.get(start..idx).map(str::trim)
                    && !seg.is_empty()
                {
                    parts.push(seg);
                }
                start = idx.saturating_add(1);
            }
            _ => {}
        }
    }
    if let Some(tail) = text.get(start..).map(str::trim)
        && !tail.is_empty()
    {
        parts.push(tail);
    }
    parts
}

/// Extracts `(base_head, type_args)` from a potentially generic type text.
fn split_head_and_args(raw: &str) -> (&str, Vec<&str>) {
    let ref_stripped = strip_rust_ref(raw);
    let trimmed = ref_stripped
        .strip_suffix("#ext")
        .unwrap_or(ref_stripped)
        .trim();
    let Some(open) = trimmed.find('<') else {
        return (trimmed, Vec::new());
    };
    if !trimmed.ends_with('>') {
        return (trimmed, Vec::new());
    }
    let head = trimmed.get(..open).unwrap_or(trimmed).trim();
    let inner = trimmed
        .get(open.saturating_add(1)..trimmed.len().saturating_sub(1))
        .unwrap_or("");
    let args = split_top_level_types(inner)
        .into_iter()
        .filter(|arg| !arg.starts_with('\''))
        .collect();
    (head, args)
}

/// Strips leading Rust reference (`&`, `&mut `, `&'a `, `&'a mut `), `impl `, and `dyn `.
fn strip_rust_ref(mut text: &str) -> &str {
    loop {
        text = text.trim();
        if let Some(rest) = text.strip_prefix('&') {
            let after_ref = rest.trim_start();
            if let Some(after_lt) = after_ref.strip_prefix('\'') {
                let len = after_lt
                    .bytes()
                    .take_while(|byte| byte.is_ascii_alphanumeric() || *byte == b'_')
                    .count();
                text = after_lt.get(len..).unwrap_or("").trim_start();
            } else {
                text = after_ref;
            }
            if let Some(after_mut) = text.strip_prefix("mut")
                && after_mut
                    .bytes()
                    .next()
                    .is_some_and(|byte| byte.is_ascii_whitespace())
            {
                text = after_mut;
            }
            continue;
        }
        if let Some(rest) = text
            .strip_prefix("impl ")
            .or_else(|| text.strip_prefix("dyn "))
        {
            text = rest;
            continue;
        }
        return text;
    }
}

/// Normalizes a type head by stripping `#ext` and module prefixes (`core::option.Option` -> `Option`).
fn normalized_head_name(head: &str) -> &str {
    let clean = head.strip_suffix("#ext").unwrap_or(head).trim();
    clean.rsplit(['.', ':']).next().unwrap_or(clean)
}

/// Implementation of [`Adapter::library_param_type`] for Rust std higher-order methods.
fn rust_library_param_type(call: LibraryCall<'_>, arg_index: usize) -> Option<String> {
    let owner = normalized_head_name(call.owner);
    let (_, recv_args) = split_head_and_args(call.receiver_type);
    let first = recv_args.first().copied();
    let second = recv_args.get(1).copied();
    match (owner, call.method, arg_index) {
        (
            "Option",
            "map" | "and_then" | "filter" | "is_some_and" | "is_none_or" | "inspect" | "take_if"
            | "map_or_default",
            0,
        )
        | ("Option" | "Result", "map_or" | "map_or_else", 1)
        | (
            "Vec" | "VecDeque" | "slice" | "HashSet" | "BTreeSet",
            "retain"
            | "retain_mut"
            | "sort_by_key"
            | "sort_unstable_by_key"
            | "sort_by_cached_key"
            | "binary_search_by"
            | "partition_point"
            | "dedup_by_key"
            | "chunk_by"
            | "split"
            | "rsplit",
            0,
        )
        | (
            "Iterator" | "Peekable" | "Range" | "RangeInclusive",
            "map" | "filter" | "filter_map" | "flat_map" | "for_each" | "any" | "all" | "find"
            | "find_map" | "position" | "rposition" | "skip_while" | "take_while" | "map_while"
            | "inspect" | "max_by_key" | "min_by_key" | "partition" | "try_for_each",
            0,
        )
        | ("LocalKey", "with" | "try_with", 0) => Some(format!("func({}) -> ?", first?)),
        ("Option", "get_or_insert_with" | "unwrap_or_else", 0) | ("Scope", "spawn", 0) => {
            Some("func() -> ?".to_owned())
        }
        ("Result", "map" | "and_then" | "is_ok_and" | "inspect" | "map_or_default", 0) => {
            Some(format!("func({}) -> ?", first?))
        }
        (
            "Result",
            "map_err" | "or_else" | "unwrap_or_else" | "is_err_and" | "inspect_err" | "map_or_else",
            0,
        ) => Some(format!("func({}) -> ?", second?)),
        ("Vec" | "VecDeque" | "slice", "sort_by" | "sort_unstable_by" | "dedup_by", 0) => {
            let elem = first?;
            Some(format!("func({elem}, {elem}) -> Ordering"))
        }
        (
            "Iterator" | "Peekable" | "Range" | "RangeInclusive",
            "max_by" | "min_by" | "reduce",
            0,
        ) => {
            let elem = first?;
            Some(format!("func({elem}, {elem}) -> ?"))
        }
        ("Iterator" | "Peekable" | "Range" | "RangeInclusive", "fold", 1) => {
            let acc = call.arg_types.first().copied().flatten()?;
            Some(format!("func({acc}, {}) -> ?", first?))
        }
        ("LocalKey", "with_borrow" | "with_borrow_mut", 0) => {
            let inner = first?;
            let (cell_head, cell_args) = split_head_and_args(inner);
            let target = if matches!(normalized_head_name(cell_head), "RefCell" | "Cell") {
                cell_args.first().copied()?
            } else {
                inner
            };
            Some(format!("func({target}) -> ?"))
        }
        _ => None,
    }
}

/// Extracts `(params_slice, return_type)` from `func(A, B) -> R` / `FnOnce(A) -> R` / `fn(A) -> R`.
fn split_callable_sig(raw: &str) -> Option<(Vec<&str>, Option<&str>)> {
    let trimmed = strip_rust_ref(raw);
    let open = trimmed.find('(')?;
    let prefix = trimmed.get(..open)?.trim();
    if !matches!(
        prefix,
        "func" | "fn" | "Fn" | "FnMut" | "FnOnce" | "core::ops::Fn" | "std::ops::Fn"
    ) && !prefix.ends_with("::Fn")
        && !prefix.ends_with("::FnMut")
        && !prefix.ends_with("::FnOnce")
    {
        return None;
    }
    let after_open = trimmed.get(open.saturating_add(1)..)?;
    let mut depth = 1_u32;
    let mut close = None;
    for (idx, ch) in after_open.char_indices() {
        match ch {
            '(' | '<' | '[' | '{' => depth = depth.saturating_add(1),
            ')' | '>' | ']' | '}' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    close = Some(idx);
                    break;
                }
            }
            _ => {}
        }
    }
    let close_pos = close?;
    let param_str = after_open.get(..close_pos)?;
    let params = split_top_level_types(param_str);
    let rest = after_open.get(close_pos.saturating_add(1)..)?.trim();
    let ret_part = rest.strip_prefix("->").map(str::trim);
    Some((params, ret_part))
}

/// Binding state during generic argument unification.
#[derive(Debug, Clone)]
enum TypeBinding {
    /// Not yet constrained.
    Unbound,
    /// Uniquely bound to one concrete type string.
    Bound(String),
    /// Conflicting types seen across multiple argument sites.
    Conflict,
}

impl TypeBinding {
    /// Converts a resolved binding into `Some(ty)`, yielding `None` when unbound or conflicted.
    fn into_option(self) -> Option<String> {
        match self {
            Self::Bound(ty) => Some(ty),
            Self::Unbound | Self::Conflict => None,
        }
    }
}

/// Unifies `(param, arg)` into `bindings`.
fn unify_type_pair(param: &str, arg: &str, type_params: &[&str], bindings: &mut [TypeBinding]) {
    let clean_param = strip_rust_ref(param);
    let clean_arg = strip_rust_ref(arg);
    if clean_param.is_empty() || clean_arg.is_empty() || clean_arg == "?" || clean_arg == "_" {
        return;
    }
    let param_name = clean_param.strip_suffix("#generic").unwrap_or(clean_param);
    if let Some(idx) = type_params.iter().position(|tp| *tp == param_name) {
        if clean_arg.starts_with(hir::LAMBDA_ARG) {
            return;
        }
        let concrete = clean_arg.strip_suffix("#generic").unwrap_or(clean_arg);
        if let Some(slot) = bindings.get_mut(idx) {
            match slot {
                TypeBinding::Unbound => *slot = TypeBinding::Bound(concrete.to_owned()),
                TypeBinding::Bound(prev) if prev != concrete => *slot = TypeBinding::Conflict,
                TypeBinding::Bound(_) | TypeBinding::Conflict => {}
            }
        }
        return;
    }
    if let Some((p_params, p_ret_opt)) = split_callable_sig(clean_param) {
        if let Some(lambda_ret) = clean_arg
            .strip_prefix(hir::LAMBDA_ARG)
            .and_then(|rest| rest.strip_prefix(LAMBDA_RESULT))
        {
            if let Some(p_ret) = p_ret_opt {
                if let Some(slots) = fn_type_return(clean_param)
                    && let Some(full) = slots.first()
                {
                    unify_type_pair(full, lambda_ret, type_params, bindings);
                } else {
                    unify_type_pair(p_ret, lambda_ret, type_params, bindings);
                }
            }
            return;
        }
        if let Some((a_params, a_ret_opt)) = split_callable_sig(clean_arg) {
            if p_params.len() == a_params.len() {
                for (pp, ap) in p_params.iter().zip(a_params) {
                    unify_type_pair(pp, ap, type_params, bindings);
                }
            }
            if let (Some(pr), Some(ar)) = (p_ret_opt, a_ret_opt) {
                unify_type_pair(pr, ar, type_params, bindings);
            }
        }
        return;
    }
    if let Some(p_inner) = clean_param
        .strip_prefix('(')
        .and_then(|rest| rest.strip_suffix(')'))
        && let Some(a_inner) = clean_arg
            .strip_prefix('(')
            .and_then(|rest| rest.strip_suffix(')'))
    {
        let p_elems = split_top_level_types(p_inner);
        let a_elems = split_top_level_types(a_inner);
        if p_elems.len() == a_elems.len() {
            for (pe, ae) in p_elems.iter().zip(a_elems) {
                unify_type_pair(pe, ae, type_params, bindings);
            }
        }
        return;
    }
    let (p_head, p_args) = split_head_and_args(clean_param);
    let (a_head, a_args) = split_head_and_args(clean_arg);
    if !p_args.is_empty()
        && !a_args.is_empty()
        && normalized_head_name(p_head) == normalized_head_name(a_head)
    {
        for (pa, aa) in p_args.iter().zip(a_args) {
            unify_type_pair(pa, aa, type_params, bindings);
        }
    }
}

/// Implementation of [`Adapter::infer_type_arguments`] for Rust.
fn rust_infer_type_arguments(type_params: &[&str], pairs: &[(&str, &str)]) -> Vec<Option<String>> {
    let mut bindings = vec![TypeBinding::Unbound; type_params.len()];
    for &(param, arg) in pairs {
        unify_type_pair(param, arg, type_params, &mut bindings);
    }
    bindings.into_iter().map(TypeBinding::into_option).collect()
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

    /// RUST-11 (partial): the files `#[cfg(test)] mod tests;` and `mod test_utils;` pull in
    /// are test files; a same-stem production file is not.
    #[test]
    fn cfg_test_module_files_are_test_paths() {
        use std::path::Path;
        for path in [
            "src/tests.rs",
            "src/foo/tests.rs",
            "src/test_utils.rs",
            "src/x/tests/mod.rs",
        ] {
            assert!(
                RustAdapter.is_test_path(Path::new(path)),
                "{path} should be a test path"
            );
        }
        for path in ["src/lib.rs", "src/testsuite.rs", "src/attests.rs"] {
            assert!(
                !RustAdapter.is_test_path(Path::new(path)),
                "{path} is not a test path"
            );
        }
    }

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
                // Located by path, under a name no module path spells.
                ("#path:x/y.rs", false, false),
                ("inline", true, false),
                ("#nested:inline/hidden", false, false),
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
                    && format!("{src:?}").contains("type_name: \"Job\"")
            }),
            "unexpected bindings: {bindings:#?}"
        );
    }

    #[test]
    fn adapter_stdlib_result_is_input_and_library_param_type() {
        assert!(RustAdapter.stdlib_result_is_input("std::thread::LocalKey.with_borrow_mut"));
        assert!(RustAdapter.stdlib_result_is_input("core::option::Option.get_or_insert_with"));
        assert!(RustAdapter.stdlib_result_is_input("alloc::vec::Vec.pop"));
        assert!(!RustAdapter.stdlib_result_is_input("alloc::vec::Vec.push"));
        assert!(!RustAdapter.stdlib_result_is_input("std::thread::current"));
        assert!(!RustAdapter.stdlib_result_is_input("crate::foo::bar"));

        let call = super::LibraryCall {
            owner: "LocalKey",
            method: "with_borrow_mut",
            receiver_type: "std::thread.LocalKey<RefCell<Option<Memo>>>#ext",
            arg_types: &[],
            expected: None,
        };
        assert_eq!(
            RustAdapter.library_param_type(call, 0).as_deref(),
            Some("func(Option<Memo>) -> ?")
        );

        let opt_call = super::LibraryCall {
            owner: "core::option.Option#ext",
            method: "get_or_insert_with",
            receiver_type: "Option<Memo>",
            arg_types: &[],
            expected: None,
        };
        assert_eq!(
            RustAdapter.library_param_type(opt_call, 0).as_deref(),
            Some("func() -> ?")
        );
    }

    #[test]
    fn adapter_infer_type_arguments_unifies_closure_and_rejects_conflict() {
        let lambda_marker = format!("{}{}", super::hir::LAMBDA_ARG, super::LAMBDA_RESULT);
        let lambda_arg = format!("{lambda_marker}Report");
        let inferred = RustAdapter.infer_type_arguments(
            &["T", "R"],
            &[
                ("Vec<T#generic>", "Vec<Item>"),
                ("func(T#generic) -> Result<R#generic, Err>", &lambda_arg),
            ],
        );
        assert_eq!(inferred, vec![Some("Item".to_owned()), None]);

        let closure_ret =
            RustAdapter.infer_type_arguments(&["R"], &[("func(Tree) -> R#generic", &lambda_arg)]);
        assert_eq!(closure_ret, vec![Some("Report".to_owned())]);

        let conflict =
            RustAdapter.infer_type_arguments(&["T"], &[("T#generic", "Foo"), ("T#generic", "Bar")]);
        assert_eq!(conflict, vec![None]);
    }

    #[test]
    fn t1_block_local_types_are_scoped_and_isolated() {
        let source = concat!(
            "mod disk {\n",
            "    pub struct Config;\n",
            "}\n",
            "use self::disk::Config;\n",
            "pub fn outer(c: &Config) {\n",
            "    c.apply();\n",
            "}\n",
            "pub fn local() {\n",
            "    struct Config;\n",
            "    impl Config { fn apply(&self) {} }\n",
            "    let c = Config;\n",
            "    c.apply();\n",
            "}\n",
        );
        let hir = RustAdapter.extract(source).expect("valid Rust");
        assert!(
            hir.types.iter().any(|ty| ty.name == "local.Config"),
            "missing local.Config in {:?}",
            hir.types
        );
        assert!(
            hir.callables
                .iter()
                .any(|call| call.owner_type.as_deref() == Some("local.Config")
                    && call.name == "apply"),
            "missing local.Config.apply in {:?}",
            hir.callables
        );
        assert!(
            !hir.callables
                .iter()
                .any(|call| call.owner_type.as_deref() == Some("Config") && call.name == "apply"),
            "block-local impl leaked onto file-level Config: {:?}",
            hir.callables
        );
    }

    #[test]
    fn t2_call_arg_types_and_lambda_result_binding() {
        let source = concat!(
            "pub struct Node;\n",
            "pub fn first_named_child(_n: &Node) -> Option<Node> { Some(Node) }\n",
            "pub fn parse_with<R>(f: impl FnOnce() -> R) -> R { f() }\n",
            "pub fn run(opt: Option<Node>) {\n",
            "    let _ = opt.as_ref().and_then(first_named_child);\n",
            "    let _ = parse_with(|| Node);\n",
            "}\n",
        );
        let hir = RustAdapter.extract(source).expect("valid Rust");
        assert!(
            hir.calls.iter().any(|call| call.callee == "parse_with"
                && call.arg_types == [Some(super::hir::LAMBDA_ARG.to_owned())]),
            "missing parse_with lambda arg_type in {:?}",
            hir.calls
        );
        assert!(
            hir.bindings
                .iter()
                .any(|binding| binding.name.starts_with("<lambda:")),
            "missing lambda_result_binding in {:?}",
            hir.bindings
        );
    }

    #[test]
    fn t3_thread_local_nested_types_and_const_block() {
        let source = concat!(
            "use std::cell::RefCell;\n",
            "pub struct Memo;\n",
            "impl Memo { pub fn reset(&mut self) {} }\n",
            "thread_local! {\n",
            "    pub(crate) static M1: RefCell<Option<Memo>> = const { RefCell::new(None) };\n",
            "}\n",
            "pub fn use_tl() {\n",
            "    M1.with_borrow_mut(|slot| {\n",
            "        slot.get_or_insert_with(|| Memo).reset();\n",
            "    });\n",
            "}\n",
        );
        let hir = RustAdapter.extract(source).expect("valid Rust");
        let memo_nested = hir.bindings.iter().any(|binding| {
            binding.name == "M1#elem#elem" && format!("{:?}", binding.source).contains("\"Memo\"")
        });
        assert!(
            memo_nested,
            "missing nested M1#elem#elem -> Memo in {:?}",
            hir.bindings
        );
    }

    #[test]
    fn t4_macro_namespace_dollar_crate_and_remap_safety() {
        let source = r#"
use anyhow::{anyhow, ensure};
use std::env;

mod macros {
    #[macro_export]
    macro_rules! ensure {
        ($cond:expr) => {
            if !$cond {
                return $crate::__private::Err($crate::__private::format_args!("boom"));
            }
            let values: Vec<String> = Vec::new();
            let raw: Box<[u8]> = Box::new([]);
            let _ = (values, raw);
        };
    }

    macro_rules! hidden {
        () => {};
    }
}

pub fn run() {
    ensure!(true);
    let _ = env!("CARGO_PKG_NAME");
    let _ = anyhow!("oops");
}
"#;
        let hir = RustAdapter.extract(source).expect("valid Rust");
        let ensure_macro = hir
            .callables
            .iter()
            .find(|callable| callable.kind == CallableKind::Macro && callable.name == "ensure")
            .expect("ensure macro");
        assert_eq!(ensure_macro.visibility, super::hir::Visibility::Public);

        let hidden_macro = hir
            .callables
            .iter()
            .find(|callable| callable.kind == CallableKind::Macro && callable.name == "hidden")
            .expect("hidden macro");
        assert_eq!(hidden_macro.visibility, super::hir::Visibility::File);

        assert!(
            !hir.imports
                .iter()
                .any(|imp| imp.path.contains("__private") || imp.path == "std::iter"),
            "synthetic macro lowering must not leak __private or L1 buffer-slice imports: {:?}",
            hir.imports
        );
        assert!(
            !hir.calls.iter().any(|call| {
                call.callee == "Err"
                    && call
                        .qualifier
                        .as_deref()
                        .is_some_and(|qual| qual.contains("__private"))
            }),
            "$crate::__private::Err must be suppressed inside macro transcriber: {:?}",
            hir.calls
        );

        let run_idx = hir
            .callables
            .iter()
            .position(|callable| callable.name == "run")
            .expect("run fn");
        let run_macros: Vec<(&str, Option<&str>)> = hir
            .calls
            .iter()
            .filter(|call| call.enclosing_callable == Some(run_idx) && call.macro_invocation)
            .map(|call| (call.callee.as_str(), call.qualifier.as_deref()))
            .collect();
        assert!(
            run_macros.contains(&("ensure", None)),
            "imported non-std ensure! should emit unqualified macro call: {run_macros:?}"
        );
        assert!(
            run_macros.contains(&("env!", Some("std"))),
            "imported std::env! should emit canonical std macro call: {run_macros:?}"
        );
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "covers ?, From, Into, FromStr, Display, Default, and derive in one fixture"
    )]
    fn t5_conversions_hir_emissions_and_derive_node_free() {
        let source = r#"
use std::fmt;
use std::io;
use std::str::FromStr;

pub type AppResult<T> = std::result::Result<T, HighErr>;
pub struct LowErr;
pub struct HighErr;
pub struct SrcA;
pub struct SrcB;
pub struct Target(i32);
pub struct Cfg;
#[derive(Default)]
pub struct DerivedDefault;
pub struct ManualDefault {
    pub count: i32,
    pub target: Target,
}

impl From<LowErr> for HighErr {
    fn from(_err: LowErr) -> Self {
        HighErr
    }
}
impl From<SrcA> for Target {
    fn from(_src: SrcA) -> Self {
        Target(1)
    }
}
impl From<SrcB> for Target {
    fn from(_src: SrcB) -> Self {
        Target(2)
    }
}
impl FromStr for Cfg {
    type Err = HighErr;
    fn from_str(_raw: &str) -> Result<Self, Self::Err> {
        Ok(Cfg)
    }
}
impl fmt::Display for HighErr {
    fn fmt(&self, _fmt: &mut fmt::Formatter<'_>) -> fmt::Result {
        Ok(())
    }
}
impl Default for ManualDefault {
    fn default() -> Self {
        ManualDefault {
            count: 0,
            target: Target(0),
        }
    }
}

fn low() -> Result<(), LowErr> {
    Ok(())
}
fn high() -> Result<(), HighErr> {
    Ok(())
}
fn takes_target(_target: Target) {}

pub fn test_conversions(
    src_a: SrcA,
    src_b: SrcB,
    raw: &str,
    err: HighErr,
    derived: DerivedDefault,
    path: &std::path::Path,
) -> AppResult<()> {
    low()?;
    high()?;
    let _: Target = src_a.into();
    takes_target(src_b.into());
    let _ = Target::from(SrcA);
    let _parsed = raw.parse::<Cfg>()?;
    let _manual = ManualDefault {
        count: 1,
        ..Default::default()
    };
    let _field = ManualDefault {
        count: 2,
        target: SrcA.into(),
    };
    let _d: DerivedDefault = Default::default();
    let _s1 = err.to_string();
    let _s2 = derived.to_string();
    let _p = path.display().to_string();
    Ok(())
}

pub fn external_try() -> io::Result<()> {
    let _ = std::fs::read("x")?;
    Ok(())
}
"#;
        let hir = RustAdapter.extract(source).expect("valid Rust");
        assert!(
            !hir.callables
                .iter()
                .any(|callable| callable.owner_type.as_deref() == Some("DerivedDefault")),
            "#[derive(Default)] must stay node-free"
        );

        let tc_idx = hir
            .callables
            .iter()
            .position(|callable| callable.name == "test_conversions")
            .expect("test_conversions fn");
        let tc_calls: Vec<&super::hir::CallSite> = hir
            .calls
            .iter()
            .filter(|call| call.enclosing_callable == Some(tc_idx))
            .collect();
        let from_low_count = tc_calls
            .iter()
            .filter(|call| {
                call.callee == "from"
                    && call.via_trait.as_deref() == Some("From")
                    && call.arg_types == [Some("LowErr".to_owned())]
            })
            .count();
        assert_eq!(
            from_low_count, 1,
            "distinct ? conversion should emit From::from(LowErr), identical high()? must not: {tc_calls:?}"
        );
        assert!(
            !tc_calls.iter().any(|call| {
                call.callee == "from"
                    && call.via_trait.as_deref() == Some("From")
                    && call.arg_types == [Some("HighErr".to_owned())]
            }),
            "identical E == F on high()? must not emit From::from"
        );
        assert!(
            tc_calls.iter().any(|call| {
                call.callee == "from_str" && call.via_trait.as_deref() == Some("FromStr")
            }),
            "raw.parse::<Cfg>() should emit FromStr::from_str: {tc_calls:?}"
        );
        assert!(
            tc_calls
                .iter()
                .any(|call| call.callee == "fmt" && call.via_trait.as_deref() == Some("Display")),
            "err.to_string() on manual Display impl should emit Display::fmt: {tc_calls:?}"
        );
        assert!(
            tc_calls.iter().any(|call| {
                call.callee == "to_string"
                    && call.qualifier.as_deref() == Some("alloc::string::ToString")
            }),
            "path.display().to_string() should canonicalize to alloc::string::ToString: {tc_calls:?}"
        );
        let src_a_froms = tc_calls
            .iter()
            .filter(|call| call.callee == "from" && call.arg_types == [Some("SrcA".to_owned())])
            .count();
        assert!(
            src_a_froms >= 3,
            "let, Target::from, and struct field .into() should record arg_types=[Some(\"SrcA\")]: {tc_calls:?}"
        );

        let ext_idx = hir
            .callables
            .iter()
            .position(|callable| callable.name == "external_try")
            .expect("external_try fn");
        assert!(
            !hir.calls
                .iter()
                .any(|call| call.enclosing_callable == Some(ext_idx) && call.callee == "from"),
            "external-to-external io::Result? must not emit synthetic From::from"
        );
    }

    #[test]
    fn t6_operator_owner_is_ref_and_receiver_is_ref() {
        let source = "
use std::ops::{Add, AddAssign, Neg};

pub struct Vec2(i32);

impl Add for Vec2 {
    type Output = Vec2;
    fn add(self, other: Vec2) -> Vec2 {
        Vec2(self.0 + other.0)
    }
}
impl Add for &Vec2 {
    type Output = Vec2;
    fn add(self, other: &Vec2) -> Vec2 {
        Vec2(self.0 + other.0)
    }
}
impl Neg for &mut Vec2 {
    type Output = Vec2;
    fn neg(self) -> Vec2 {
        Vec2(-self.0)
    }
}
impl AddAssign for Vec2 {
    fn add_assign(&mut self, other: Vec2) {
        self.0 += other.0;
    }
}

pub fn use_ops(val: Vec2, rref: &Vec2, mref: &mut Vec2) {
    let local_val = Vec2(1);
    let _ = local_val + val;
    let _ = rref + &Vec2(2);
    let _ = -mref;
    let mut mut_val = Vec2(3);
    mut_val += Vec2(4);
}
";
        let hir = RustAdapter.extract(source).expect("valid Rust");
        let val_add = hir
            .callables
            .iter()
            .find(|callable| {
                callable.name == "add"
                    && callable.owner_type.as_deref() == Some("Vec2")
                    && !callable.owner_is_ref
            })
            .expect("impl Add for Vec2");
        assert!(!val_add.owner_is_ref);
        let ref_add = hir
            .callables
            .iter()
            .find(|callable| {
                callable.name == "add"
                    && callable.owner_type.as_deref() == Some("Vec2")
                    && callable.owner_is_ref
            })
            .expect("impl Add for &Vec2");
        assert!(ref_add.owner_is_ref);
        let mut_neg = hir
            .callables
            .iter()
            .find(|callable| callable.name == "neg")
            .expect("impl Neg for &mut Vec2");
        assert!(mut_neg.owner_is_ref);

        let ops_idx = hir
            .callables
            .iter()
            .position(|callable| callable.name == "use_ops")
            .expect("use_ops fn");
        let ops: Vec<(&str, Option<bool>)> = hir
            .calls
            .iter()
            .filter(|call| call.enclosing_callable == Some(ops_idx) && call.callee.starts_with('#'))
            .map(|call| (call.callee.as_str(), call.receiver_is_ref))
            .collect();
        assert!(ops.contains(&("#add", Some(false))), "value +: {ops:?}");
        assert!(ops.contains(&("#add", Some(true))), "ref +: {ops:?}");
        assert!(ops.contains(&("#neg", Some(true))), "mut ref -: {ops:?}");
        assert!(
            ops.contains(&("#add_assign", None)),
            "+= must leave receiver_is_ref as None: {ops:?}"
        );
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "verifies Child, Peekable, Box<[u8]>, Cow, bitwise u64, field call, and a.Config"
    )]
    fn t8_std_sigs_field_call_and_config_normalization() {
        let source = r#"
use std::borrow::Cow;
use std::process::{Child, Stdio};

pub mod a {
    pub struct Config;
}
pub trait Describe {
    fn describe(&self);
}
impl Describe for crate::a::Config {
    fn describe(&self) {}
}

pub struct Handler {
    pub run: fn(i32),
}
impl Handler {
    pub fn run(&self, _val: i32) {}
    pub fn dispatch(&self, x: i32) {
        (self.run)(x);
    }
}

pub struct Ws;
fn make_cow<'a>(ws: &'a Ws) -> Cow<'a, Ws> {
    Cow::Borrowed(ws)
}

pub fn check_std(
    mut child: Child,
    items: Vec<i32>,
    bytes: Box<[u8]>,
    ws: &Ws,
    iter_s: std::slice::Iter<'_, u8>,
    iter_v: std::vec::IntoIter<u8>,
) {
    let _ = child.stdin.take();
    let _ = child.stdout.take();
    let _ = child.stderr.take();
    let mut peek = items.into_iter().peekable();
    let _ = peek.peek();
    let _ = bytes.get(0);
    let _ = make_cow(ws).as_ref();
    let _ = iter_s.len();
    let _ = iter_v.len();
    let _ = std::process::Command::new("ls").stdin(Stdio::piped());
    const NL: u64 = 0x0a0a_0a0a_0a0a_0a0a;
    let word = u64::from_le_bytes([0; 8]) ^ NL;
    let _ = word.leading_zeros();
}
"#;
        let hir = RustAdapter.extract(source).expect("valid Rust");
        assert!(
            hir.callables
                .iter()
                .any(|callable| callable.name == "describe"
                    && callable.owner_type.as_deref() == Some("a.Config")),
            "crate::a::Config impl owner must normalize to a.Config: {:?}",
            hir.callables
        );

        let disp_idx = hir
            .callables
            .iter()
            .position(|callable| callable.name == "dispatch")
            .expect("dispatch fn");
        let field_call = hir
            .calls
            .iter()
            .find(|call| call.enclosing_callable == Some(disp_idx) && call.callee == "run")
            .expect("(self.run)(x) call");
        assert!(
            field_call.is_field_call,
            "(self.run)(x) must set is_field_call = true"
        );

        let std_idx = hir
            .callables
            .iter()
            .position(|callable| callable.name == "check_std")
            .expect("check_std fn");
        let std_calls: Vec<&super::hir::CallSite> = hir
            .calls
            .iter()
            .filter(|call| call.enclosing_callable == Some(std_idx))
            .collect();
        assert!(
            std_calls
                .iter()
                .any(|call| call.callee == "peek" && call.qualifier.as_deref() == Some("peek"))
                && hir.bindings.iter().any(|binding| {
                    matches!(
                        &binding.source,
                        super::hir::BindingSource::ExplicitType { type_name }
                            if type_name.contains("Peekable")
                    )
                }),
            "peek() must type receiver as Peekable: calls={std_calls:?}, bindings={:?}",
            hir.bindings
        );
        let child_stdin = super::std_sigs::field(&super::std_sigs::RTy::prim("Child"), "stdin");
        assert_eq!(child_stdin.head(), Some("Option"));
        assert_eq!(child_stdin.arg(0).head(), Some("ChildStdin"));
        assert_eq!(
            super::std_returns::external_member_return(true, "Iterator", "peekable", 0),
            Some("Peekable")
        );
        assert!(
            std_calls
                .iter()
                .any(|call| call.callee == "get"
                    && call.qualifier.as_deref() == Some("core.slice")),
            "Box<[u8]>.get() must qualify as core.slice: {std_calls:?}"
        );
        assert!(
            std_calls.iter().any(|call| call.callee == "leading_zeros"
                && call.qualifier.as_deref() == Some("core.u64")),
            "u64::from_le_bytes(..) ^ NL must retain u64: {std_calls:?}"
        );
        assert!(
            !std_calls.iter().any(|call| {
                call.callee == "as_ref"
                    && call.qualifier.as_deref().is_some_and(|qual| qual == "Ws")
            }),
            "Cow<Ws>.as_ref() must not peel Cow to Ws: {std_calls:?}"
        );
    }

    #[test]
    fn t10_c_abi_exports_and_extern_c_link_names() {
        let source = r#"
unsafe extern "C" {
    fn c_add(a: i32, b: i32) -> i32;
    #[link_name = "c_sub"]
    fn sub_alias(a: i32, b: i32) -> i32;
}

mod ffi {
    unsafe extern "C" {
        #[link_name = "c_mul"]
        pub fn mul_alias(a: i32, b: i32) -> i32;
    }
}

#[no_mangle]
pub extern "C" fn rust_entry() -> i32 {
    unsafe { c_add(1, 2) + sub_alias(5, 2) + ffi::mul_alias(2, 3) }
}

#[unsafe(no_mangle)]
pub extern "C" fn rust_2024_entry() -> i32 {
    unsafe extern "C" {
        #[link_name = "c_div"]
        fn div_alias(a: i32, b: i32) -> i32;
    }
    unsafe { div_alias(8, 2) }
}

#[export_name = "c_serve"]
pub extern "C" fn internal_serve() {}

#[unsafe(export_name = "c_unsafe_serve")]
pub extern "C" fn internal_unsafe() {}

pub extern "C" fn plain_abi_only() {}
"#;
        let hir = RustAdapter.extract(source).expect("valid Rust");
        assert!(
            !hir.callables.iter().any(|callable| {
                matches!(
                    callable.name.as_str(),
                    "c_add" | "sub_alias" | "mul_alias" | "div_alias"
                )
            }),
            "extern \"C\" declarations must not create Rust Callables: {:?}",
            hir.callables
        );

        let entry = hir
            .callables
            .iter()
            .find(|callable| callable.name == "rust_entry")
            .expect("rust_entry");
        assert!(entry.is_c_exported && entry.c_abi_export.is_none());

        let entry_2024 = hir
            .callables
            .iter()
            .find(|callable| callable.name == "rust_2024_entry")
            .expect("rust_2024_entry");
        assert!(entry_2024.is_c_exported && entry_2024.c_abi_export.is_none());

        let exported = hir
            .callables
            .iter()
            .find(|callable| callable.name == "internal_serve")
            .expect("internal_serve");
        assert!(exported.is_c_exported);
        assert_eq!(exported.c_abi_export.as_deref(), Some("c_serve"));

        let unsafe_exported = hir
            .callables
            .iter()
            .find(|callable| callable.name == "internal_unsafe")
            .expect("internal_unsafe");
        assert!(unsafe_exported.is_c_exported);
        assert_eq!(
            unsafe_exported.c_abi_export.as_deref(),
            Some("c_unsafe_serve")
        );

        let plain = hir
            .callables
            .iter()
            .find(|callable| callable.name == "plain_abi_only")
            .expect("plain_abi_only");
        assert!(!plain.is_c_exported && plain.c_abi_export.is_none());

        let callees: Vec<&str> = hir.calls.iter().map(|call| call.callee.as_str()).collect();
        for sym in ["c_add", "c_sub", "c_mul", "c_div"] {
            assert!(
                callees.contains(&sym),
                "extern \"C\" call should emit C ABI symbol `{sym}`: {callees:?}"
            );
        }
    }
}
