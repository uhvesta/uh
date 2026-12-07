//! Swift language support for `uhdiff`.

extern crate alloc;

mod ast;
mod body;
pub mod extract;
mod scope;
mod stdlib;
mod types;

use std::path::Path;

use tree_sitter::Language;
use uhdiff_hir::hir;
use uhdiff_hir::language::{
    Adapter, FinishedType, LambdaTarget, LibraryCall, Subtyping, TypeOracle,
};
use uhdiff_hir::parse::treesitter::{ParseError, SourceParser};

/// [`Adapter`] implementation for Swift.
#[derive(Debug, Clone, Copy, Default)]
#[non_exhaustive]
pub struct SwiftAdapter;

impl Adapter for SwiftAdapter {
    fn id(&self) -> &'static str {
        "swift"
    }

    /// Swift module members may be nested types used as namespaces (`Foundation.JSONEncoder`):
    /// the default `true`.
    fn external_module_members_are_namespaces(&self) -> bool {
        true
    }

    /// Swift construction (`Foo()`) is not modelled through external modules: the default
    /// `false`.
    fn capitalized_calls_construct(&self) -> bool {
        false
    }

    /// The method sets of external Swift base classes are not modelled: unknown (`None`).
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
        path.extension().and_then(|ext| ext.to_str()) == Some("swift")
    }

    fn is_test_path(&self, path: &Path) -> bool {
        // Test targets live in `Tests/` or a `<Name>Tests/` (`FooUITests/`) directory.
        let in_test_dir = path
            .parent()
            .into_iter()
            .flat_map(Path::components)
            .any(|dir| {
                dir.as_os_str()
                    .to_str()
                    .is_some_and(|name| name.ends_with("Tests"))
            });
        in_test_dir
            || path
                .file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| name.ends_with("Tests.swift") || name.ends_with("Test.swift"))
    }

    fn extract(&self, source: &str) -> Result<hir::File, ParseError> {
        extract::file(source)
    }

    fn is_stdlib_import(&self, import_path: &str) -> bool {
        let root = import_path.split('.').next().unwrap_or(import_path);
        stdlib::is_module(root)
    }

    fn is_builtin(&self, name: &str) -> bool {
        stdlib::is_builtin_function(name)
    }

    fn library_lambda_param(&self, target: LambdaTarget<'_>, param_index: u32) -> Option<String> {
        match target {
            LambdaTarget::Functional { type_text } => fn_type_param(type_text, param_index),
            LambdaTarget::LibraryCall {
                receiver_type,
                steps,
                method,
                arg_count: _,
                arg_index: _,
            } => {
                if !steps.is_empty() || param_index != 0 {
                    return None;
                }
                library_call_lambda_param(receiver_type, method)
            }
        }
    }

    fn is_builtin_method(&self, _name: &str) -> bool {
        false
    }

    fn is_stdlib_qualifier(&self, qualifier: &str) -> bool {
        let root = qualifier.split('~').next().unwrap_or(qualifier);
        stdlib::is_module(root) || stdlib::is_type(root) || stdlib::is_type(qualifier)
    }

    fn stdlib_supertypes(&self, ty: &str) -> &'static [&'static str] {
        stdlib::supertypes(ty)
    }

    fn file_os_tags(&self, _rel_path: &str, _source: &str) -> Vec<String> {
        // Swift platform conditions (`#if os(Linux)`) guard regions, not whole files.
        Vec::new()
    }

    /// A `SwiftPM` target (`Sources/<Target>`, `Tests/<Target>`) or a flat Bazel target dir
    /// (`pkg/Sources`, `pkg/Tests`); a tree without such dirs is one module.
    fn file_module(&self, rel_path: &str) -> Option<String> {
        Some(module_dir(rel_path))
    }

    /// Swift imports name modules: the core binds the first candidate that is an indexed dir.
    fn resolve_import(&self, importer_rel_path: &str, spec: &str) -> Option<String> {
        module_import_candidates(importer_rel_path, spec)
            .into_iter()
            .next()
    }

    fn resolve_import_candidates(&self, importer_rel_path: &str, spec: &str) -> Vec<String> {
        module_import_candidates(importer_rel_path, spec)
    }

    /// A bare `m()` inside a type body may be an implicit `self.m()`.
    fn implicit_self_bare_calls(&self) -> bool {
        true
    }

    /// Files of one target share a namespace.
    fn package_function_values_reassignable(&self) -> bool {
        false
    }
    fn bare_call_dir_fallback(&self) -> bool {
        true
    }

    /// Free functions of imported modules are visible unqualified.
    fn bare_call_global_fallback(&self) -> bool {
        true
    }

    /// An undeclared name may be a free function of an imported module, which is named.
    fn undeclared_bare_names_are_globals(&self) -> bool {
        false
    }

    fn is_global_object(&self, _name: &str) -> bool {
        false
    }

    /// Class methods are virtual: `self.m()` in a base class reaches subclass overrides.
    fn self_calls_dispatch_to_overrides(&self) -> bool {
        true
    }

    /// A type conforms to the protocols it (or an extension of it) declares.
    fn subtyping(&self) -> Subtyping {
        Subtyping::Nominal
    }

    fn overloading(&self) -> bool {
        true
    }

    fn overloads_accumulate_across_bases(&self) -> bool {
        false
    }

    /// Protocol extensions provide default methods to every conforming type.
    fn types_have_provided_methods(&self) -> bool {
        true
    }

    /// Outside its enclosing type a nested type is spelled `Outer.Inner`; the adapter
    /// qualifies in-scope references itself.
    fn nested_types_match_simple_name(&self) -> bool {
        false
    }

    /// `import SwiftUI` puts every `SwiftUI` name in scope unqualified.
    fn module_imports_scope_unknown_types(&self) -> bool {
        true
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

    /// Swift has no file includes.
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

/// Whether a directory name marks a `SwiftPM` target root (`Sources`, `Tools`, `Examples`,
/// `Plugins`, `Benchmarks`, `Tests`, `SnapshotTests`).
fn is_target_root(name: &str) -> bool {
    matches!(
        name,
        "Sources" | "Tools" | "Examples" | "Plugins" | "Benchmarks"
    ) || name.ends_with("Tests")
}

/// The module dir of `rel_path`: `a/Sources/<Target>` when the file sits below a
/// `SwiftPM` target dir, `a/Sources` for a flat target, else the tree root `""`.
fn module_dir(rel_path: &str) -> String {
    let parts: Vec<&str> = rel_path.split('/').collect();
    let Some((_file, dirs)) = parts.split_last() else {
        return String::new();
    };
    let Some(root) = dirs.iter().position(|dir| is_target_root(dir)) else {
        return String::new();
    };
    let end = if root.saturating_add(1) < dirs.len() {
        root.saturating_add(2)
    } else {
        root.saturating_add(1)
    };
    dirs.get(..end).map_or_default(|prefix| prefix.join("/"))
}

/// Dirs that may hold module `spec`: `<ancestor>/Sources/<spec>` for every ancestor of the
/// importer, nearest first.
fn module_import_candidates(importer_rel_path: &str, spec: &str) -> Vec<String> {
    if spec.is_empty() || spec.contains(['/', '.']) {
        return Vec::new();
    }
    Path::new(importer_rel_path)
        .parent()
        .into_iter()
        .flat_map(Path::ancestors)
        .map(|ancestor| {
            let dir = ancestor.to_string_lossy();
            if dir.is_empty() {
                format!("Sources/{spec}")
            } else {
                format!("{dir}/Sources/{spec}")
            }
        })
        .collect()
}

/// Extracts the closure parameter type for standard Swift library higher-order methods
/// (`Result.map`, `Result.mapError`, `Optional.map`, ...).
pub(crate) fn library_call_lambda_param(receiver_type: &str, method: &str) -> Option<String> {
    let trimmed = receiver_type.trim().trim_start_matches("Swift.");
    if let Some(inner) = trimmed
        .strip_prefix("Result<")
        .and_then(|rest| rest.strip_suffix('>'))
    {
        let (first, second) = split_generic_pair(inner)?;
        return match method {
            "map" | "flatMap" => (!first.is_empty()).then(|| first.to_owned()),
            "mapError" | "flatMapError" => (!second.is_empty()).then(|| second.to_owned()),
            _ => None,
        };
    }
    if trimmed == "Result" && matches!(method, "mapError" | "flatMapError") {
        return Some("Error".to_owned());
    }
    if let Some(inner) = trimmed
        .strip_prefix("Optional<")
        .and_then(|rest| rest.strip_suffix('>'))
    {
        let elem = inner.trim();
        return matches!(method, "map" | "flatMap")
            .then(|| (!elem.is_empty()).then(|| elem.to_owned()))
            .flatten();
    }
    let (base_name, elem_opt) = match trimmed.split_once('<') {
        Some((base, rest)) => (
            base.trim(),
            rest.strip_suffix('>')
                .map(str::trim)
                .filter(|elem| !elem.is_empty()),
        ),
        None => (trimmed, None),
    };
    if matches!(
        base_name,
        "Array"
            | "ContiguousArray"
            | "ArraySlice"
            | "UnsafeBufferPointer"
            | "UnsafeMutableBufferPointer"
            | "OutputSpan"
            | "InputSpan"
            | "MutableSpan"
            | "Span"
    ) {
        return match method {
            "withUnsafeBufferPointer" | "withContiguousStorageIfAvailable" => {
                Some(elem_opt.map_or_else(
                    || "UnsafeBufferPointer".to_owned(),
                    |elem| format!("UnsafeBufferPointer<{elem}>"),
                ))
            }
            "withUnsafeMutableBufferPointer" | "withContiguousMutableStorageIfAvailable" => {
                Some(elem_opt.map_or_else(
                    || "UnsafeMutableBufferPointer".to_owned(),
                    |elem| format!("UnsafeMutableBufferPointer<{elem}>"),
                ))
            }
            "withUnsafeBytes" => Some("UnsafeRawBufferPointer".to_owned()),
            "withUnsafeMutableBytes" => Some("UnsafeMutableRawBufferPointer".to_owned()),
            _ => None,
        };
    }
    None
}

/// Splits a two-argument generic list (`Success, Failure`) at its top-level comma.
fn split_generic_pair(args: &str) -> Option<(&str, &str)> {
    let mut depth: u32 = 0;
    for (byte_idx, ch) in args.char_indices() {
        match ch {
            '<' | '(' | '[' => depth = depth.saturating_add(1),
            '>' | ')' | ']' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                let first = args.get(..byte_idx)?.trim();
                let second = args.get(byte_idx.saturating_add(1)..)?.trim();
                return Some((first, second));
            }
            _ => {}
        }
    }
    None
}

/// Extracts the `param_index`-th parameter type from a lowered Swift function type
/// (`"func(EventMonitor, Int)"` -> `Some("EventMonitor")` for index 0).
pub(crate) fn fn_type_param(type_text: &str, param_index: u32) -> Option<String> {
    let rest = type_text.trim().strip_prefix("func(")?;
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
    let raw_found = parts.get(target_idx).copied()?;
    let cleaned = raw_found
        .strip_prefix("inout ")
        .or_else(|| raw_found.strip_prefix("sending "))
        .or_else(|| raw_found.strip_prefix("borrowing "))
        .or_else(|| raw_found.strip_prefix("consuming "))
        .unwrap_or(raw_found)
        .trim();
    if cleaned.is_empty() || cleaned == "_" || cleaned.starts_with('<') {
        return None;
    }
    Some(cleaned.to_owned())
}

/// Returns the Tree-sitter Swift grammar.
#[must_use]
pub fn language() -> Language {
    tree_sitter_swift::LANGUAGE.into()
}

/// Creates a [`SourceParser`] for Swift.
///
/// # Errors
///
/// Returns [`ParseError::LanguageVersionMismatch`] if the grammar ABI does not match the
/// linked Tree-sitter runtime.
pub fn new_parser() -> Result<SourceParser, ParseError> {
    SourceParser::new(&language())
}

#[cfg(test)]
mod tests;
