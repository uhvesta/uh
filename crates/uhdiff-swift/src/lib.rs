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
use uhdiff_hir::language::{Adapter, LambdaTarget, Subtyping};
use uhdiff_hir::parse::treesitter::{ParseError, SourceParser};

/// [`Adapter`] implementation for Swift.
#[derive(Debug, Clone, Copy, Default)]
#[non_exhaustive]
pub struct SwiftAdapter;

impl Adapter for SwiftAdapter {
    fn id(&self) -> &'static str {
        "swift"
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
    fn later_glob_imports_shadow(&self) -> bool {
        false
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
