//! TypeScript and JavaScript language support for `uhdiff`.

extern crate alloc;

mod ast;
pub mod extract;
mod std_returns;
mod typing;

use std::path::Path;

use tree_sitter::Language;
use uhdiff_hir::hir;
use uhdiff_hir::language::{
    Adapter, FinishedType, LambdaTarget, LibraryCall, Subtyping, TypeOracle,
};
use uhdiff_hir::parse::treesitter::{ParseError, SourceParser};

/// ECMAScript and web-platform (WHATWG / DOM / Node) global functions and constructors.
const JS_BUILTINS: &[&str] = &[
    "AbortController",
    "AbortSignal",
    "AggregateError",
    "Array",
    "ArrayBuffer",
    "Atomics",
    "BigInt",
    "BigInt64Array",
    "BigUint64Array",
    "Blob",
    "Boolean",
    "BroadcastChannel",
    "CustomEvent",
    "DOMException",
    "DOMParser",
    "DataView",
    "Date",
    "Document",
    "Element",
    "Error",
    "EvalError",
    "Event",
    "EventTarget",
    "File",
    "FinalizationRegistry",
    "Float32Array",
    "Float64Array",
    "FormData",
    "Function",
    "HTMLElement",
    "Headers",
    "Int16Array",
    "Int32Array",
    "Int8Array",
    "IntersectionObserver",
    "Intl",
    "JSON",
    "Map",
    "Math",
    "MessageChannel",
    "MutationObserver",
    "NodeList",
    "Number",
    "Object",
    "Promise",
    "Proxy",
    "RangeError",
    "ReadableStream",
    "ReferenceError",
    "Reflect",
    "RegExp",
    "Request",
    "ResizeObserver",
    "Response",
    "Set",
    "SharedArrayBuffer",
    "String",
    "Symbol",
    "SyntaxError",
    "TextDecoder",
    "TextDecoderStream",
    "TextEncoder",
    "TextEncoderStream",
    "TransformStream",
    "TypeError",
    "URIError",
    "URL",
    "URLSearchParams",
    "Uint16Array",
    "Uint32Array",
    "Uint8Array",
    "Uint8ClampedArray",
    "WeakMap",
    "WeakRef",
    "WeakSet",
    "WebSocket",
    "Window",
    "WritableStream",
    "XMLHttpRequest",
    "atob",
    "btoa",
    "cancelAnimationFrame",
    "clearImmediate",
    "clearInterval",
    "clearTimeout",
    "decodeURI",
    "decodeURIComponent",
    "encodeURI",
    "encodeURIComponent",
    "fetch",
    "getComputedStyle",
    "isFinite",
    "isNaN",
    "matchMedia",
    "parseFloat",
    "parseInt",
    "queueMicrotask",
    "requestAnimationFrame",
    "require",
    "setImmediate",
    "setInterval",
    "setTimeout",
    "structuredClone",
    "super",
];

/// [`Adapter`] implementation for `.ts` / `.mts` / `.cts` (the default) or, from
/// [`TsAdapter::javascript`], `.js` / `.mjs` / `.cjs` (id `js`).
#[derive(Debug, Clone, Copy, Default)]
#[non_exhaustive]
pub struct TsAdapter {
    /// Lowers JavaScript: every parameter may be left out of a call.
    javascript: bool,
}

impl TsAdapter {
    /// The adapter for JavaScript files (`.js` / `.mjs` / `.cjs`).
    #[must_use]
    pub const fn javascript() -> Self {
        Self { javascript: true }
    }
}

impl Adapter for TsAdapter {
    fn id(&self) -> &'static str {
        if self.javascript { "js" } else { "ts" }
    }

    /// A member of an imported TS/JS module may itself be a namespace object
    /// (`path.posix.join`): the default `true`.
    fn external_module_members_are_namespaces(&self) -> bool {
        true
    }

    /// TS/JS constructs with `new`, and a capitalized plain call is an ordinary function call:
    /// the default `false`.
    fn capitalized_calls_construct(&self) -> bool {
        false
    }

    /// The method sets of external TS/JS base classes are not modelled: unknown (`None`).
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

    /// Library subtyping is not modelled, beyond a platform type a callback is handed being
    /// itself ([`std_returns::is_callback_type`]): unknown (`None`) otherwise.
    fn library_subtype(&self, sub: &str, base: &str) -> Option<bool> {
        (sub == base && std_returns::is_callback_type(sub)).then_some(true)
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

    /// The function type the platform gives a listener or Node.js callback
    /// ([`ts_library_param_type`]); third-party libraries are not modelled.
    fn library_param_type(&self, call: LibraryCall<'_>, arg_index: usize) -> Option<String> {
        ts_library_param_type(call, arg_index)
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

    /// A declaration file describes the module beside it ([`ts_declaration_stub_for`]).
    fn declaration_stub_for(&self, rel_path: &str) -> Vec<String> {
        ts_declaration_stub_for(rel_path)
    }

    /// Type arguments by unifying each parameter's declared type with its argument's
    /// ([`typing::infer`]): `T[]` with `Pet[]` binds `T` to `Pet`.
    fn infer_type_arguments(
        &self,
        type_params: &[&str],
        pairs: &[(&str, &str)],
    ) -> Vec<Option<String>> {
        typing::infer(type_params, pairs)
    }

    fn matches_path(&self, path: &Path) -> bool {
        let ext = path.extension().and_then(|ext| ext.to_str());
        if self.javascript {
            matches!(ext, Some("js" | "mjs" | "cjs"))
        } else {
            matches!(ext, Some("ts" | "mts" | "cts"))
        }
    }

    fn is_test_path(&self, path: &Path) -> bool {
        is_ts_test_path(path)
    }

    fn extract(&self, source: &str) -> Result<hir::File, ParseError> {
        if self.javascript {
            extract::js_file(source, false)
        } else {
            extract::file(source)
        }
    }

    /// A Node.js builtin module, or a platform type a callback is handed
    /// ([`std_returns::is_callback_type`]), which no file imports.
    fn is_stdlib_import(&self, import_path: &str) -> bool {
        is_node_builtin(import_path) || std_returns::is_callback_type(import_path)
    }

    fn is_builtin(&self, name: &str) -> bool {
        JS_BUILTINS.contains(&name)
    }

    /// A callback's parameter: what a function type written `(x: T) => R` declares
    /// ([`typing::function_type_param`]), or what the platform hands a listener
    /// ([`typing::library_callback_param`]).
    fn library_lambda_param(&self, target: LambdaTarget<'_>, param_index: u32) -> Option<String> {
        ts_lambda_param(target, param_index)
    }

    fn is_builtin_method(&self, name: &str) -> bool {
        is_js_builtin_method(name)
    }

    fn is_stdlib_qualifier(&self, qualifier: &str) -> bool {
        is_js_stdlib_qualifier(qualifier)
    }

    fn stdlib_supertypes(&self, _ty: &str) -> &'static [&'static str] {
        &[]
    }

    fn file_os_tags(&self, _rel_path: &str, _source: &str) -> Vec<String> {
        Vec::new()
    }

    fn file_module(&self, _rel_path: &str) -> Option<String> {
        None
    }

    fn resolve_import(&self, importer_rel_path: &str, spec: &str) -> Option<String> {
        resolve_js_import(importer_rel_path, spec)
            .into_iter()
            .next()
    }

    fn resolve_import_candidates(&self, importer_rel_path: &str, spec: &str) -> Vec<String> {
        resolve_js_import(importer_rel_path, spec)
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
        false
    }

    /// A name nothing declares or imports is a global of the runtime or of a test framework
    /// (`describe`, `it`, `expect`, `$`).
    fn undeclared_bare_names_are_globals(&self) -> bool {
        true
    }

    fn is_global_object(&self, name: &str) -> bool {
        matches!(name, "window" | "globalThis" | "self" | "global")
    }

    fn self_calls_dispatch_to_overrides(&self) -> bool {
        true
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
    /// What an everyday ECMAScript, DOM or Node.js call or property returns
    /// ([`std_returns::std_return`]); third-party libraries are not modelled.
    fn external_member_return(
        &self,
        is_stdlib: bool,
        owner: &str,
        member: &str,
        slot: usize,
    ) -> Option<&'static str> {
        (is_stdlib && slot == 0)
            .then(|| std_returns::std_return(owner, member))
            .flatten()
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
        true
    }
    fn interface_literal_methods(&self, _literal: &str) -> Option<Vec<hir::MethodSig>> {
        None
    }

    fn types_have_provided_methods(&self) -> bool {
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

/// [`Adapter`] implementation for `.tsx` (the default) or, from [`TsxAdapter::javascript`],
/// `.jsx` (id `jsx`).
#[derive(Debug, Clone, Copy, Default)]
#[non_exhaustive]
pub struct TsxAdapter {
    /// Lowers JSX: every parameter may be left out of a call.
    javascript: bool,
}

impl TsxAdapter {
    /// The adapter for JSX files (`.jsx`).
    #[must_use]
    pub const fn javascript() -> Self {
        Self { javascript: true }
    }
}

impl Adapter for TsxAdapter {
    fn id(&self) -> &'static str {
        if self.javascript { "jsx" } else { "tsx" }
    }

    /// A member of an imported TS/JS module may itself be a namespace object
    /// (`path.posix.join`): the default `true`.
    fn external_module_members_are_namespaces(&self) -> bool {
        true
    }

    /// TS/JS constructs with `new`, and a capitalized plain call is an ordinary function call:
    /// the default `false`.
    fn capitalized_calls_construct(&self) -> bool {
        false
    }

    /// The method sets of external TS/JS base classes are not modelled: unknown (`None`).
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

    /// Library subtyping is not modelled, beyond a platform type a callback is handed being
    /// itself ([`std_returns::is_callback_type`]): unknown (`None`) otherwise.
    fn library_subtype(&self, sub: &str, base: &str) -> Option<bool> {
        (sub == base && std_returns::is_callback_type(sub)).then_some(true)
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

    /// The function type the platform gives a listener or Node.js callback
    /// ([`ts_library_param_type`]); third-party libraries are not modelled.
    fn library_param_type(&self, call: LibraryCall<'_>, arg_index: usize) -> Option<String> {
        ts_library_param_type(call, arg_index)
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

    /// A declaration file describes the module beside it ([`ts_declaration_stub_for`]).
    fn declaration_stub_for(&self, rel_path: &str) -> Vec<String> {
        ts_declaration_stub_for(rel_path)
    }

    /// Type arguments by unifying each parameter's declared type with its argument's
    /// ([`typing::infer`]): `T[]` with `Pet[]` binds `T` to `Pet`.
    fn infer_type_arguments(
        &self,
        type_params: &[&str],
        pairs: &[(&str, &str)],
    ) -> Vec<Option<String>> {
        typing::infer(type_params, pairs)
    }

    fn matches_path(&self, path: &Path) -> bool {
        let ext = path.extension().and_then(|ext| ext.to_str());
        if self.javascript {
            ext == Some("jsx")
        } else {
            ext == Some("tsx")
        }
    }

    fn is_test_path(&self, path: &Path) -> bool {
        is_ts_test_path(path)
    }

    fn extract(&self, source: &str) -> Result<hir::File, ParseError> {
        if self.javascript {
            extract::js_file(source, true)
        } else {
            extract::tsx_file(source)
        }
    }

    /// A Node.js builtin module, or a platform type a callback is handed
    /// ([`std_returns::is_callback_type`]), which no file imports.
    fn is_stdlib_import(&self, import_path: &str) -> bool {
        is_node_builtin(import_path) || std_returns::is_callback_type(import_path)
    }

    fn is_builtin(&self, name: &str) -> bool {
        JS_BUILTINS.contains(&name)
    }

    /// A callback's parameter: what a function type written `(x: T) => R` declares
    /// ([`typing::function_type_param`]), or what the platform hands a listener
    /// ([`typing::library_callback_param`]).
    fn library_lambda_param(&self, target: LambdaTarget<'_>, param_index: u32) -> Option<String> {
        ts_lambda_param(target, param_index)
    }

    fn is_builtin_method(&self, name: &str) -> bool {
        is_js_builtin_method(name)
    }

    fn is_stdlib_qualifier(&self, qualifier: &str) -> bool {
        is_js_stdlib_qualifier(qualifier)
    }

    fn stdlib_supertypes(&self, _ty: &str) -> &'static [&'static str] {
        &[]
    }

    fn file_os_tags(&self, _rel_path: &str, _source: &str) -> Vec<String> {
        Vec::new()
    }

    fn file_module(&self, _rel_path: &str) -> Option<String> {
        None
    }

    fn resolve_import(&self, importer_rel_path: &str, spec: &str) -> Option<String> {
        resolve_js_import(importer_rel_path, spec)
            .into_iter()
            .next()
    }

    fn resolve_import_candidates(&self, importer_rel_path: &str, spec: &str) -> Vec<String> {
        resolve_js_import(importer_rel_path, spec)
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
        false
    }

    /// A name nothing declares or imports is a global of the runtime or of a test framework
    /// (`describe`, `it`, `expect`, `$`).
    fn undeclared_bare_names_are_globals(&self) -> bool {
        true
    }

    fn is_global_object(&self, name: &str) -> bool {
        matches!(name, "window" | "globalThis" | "self" | "global")
    }

    fn self_calls_dispatch_to_overrides(&self) -> bool {
        true
    }
    fn subtyping(&self) -> Subtyping {
        Subtyping::Structural
    }

    fn overloading(&self) -> bool {
        true
    }

    fn trait_members_record_implements(&self) -> bool {
        false
    }

    /// Same as `.ts`: an overload set is the most-derived declaring class's.
    fn overloads_accumulate_across_bases(&self) -> bool {
        false
    }

    /// ES modules name files through imports, never `mod` declarations.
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
    /// What an everyday ECMAScript, DOM or Node.js call or property returns
    /// ([`std_returns::std_return`]); third-party libraries are not modelled.
    fn external_member_return(
        &self,
        is_stdlib: bool,
        owner: &str,
        member: &str,
        slot: usize,
    ) -> Option<&'static str> {
        (is_stdlib && slot == 0)
            .then(|| std_returns::std_return(owner, member))
            .flatten()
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
        true
    }
    fn interface_literal_methods(&self, _literal: &str) -> Option<Vec<hir::MethodSig>> {
        None
    }

    fn types_have_provided_methods(&self) -> bool {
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

/// [`Adapter::library_lambda_param`] for TS/JS: the declared parameter of a function type, or
/// what the platform hands a callback of one of its APIs called directly on a typed value.
fn ts_lambda_param(target: LambdaTarget<'_>, param_index: u32) -> Option<String> {
    match target {
        LambdaTarget::Functional { type_text } => {
            typing::function_type_param(type_text, param_index)
        }
        LambdaTarget::LibraryCall {
            receiver_type,
            steps,
            method,
            arg_count,
            arg_index,
        } => steps
            .is_empty()
            .then(|| {
                typing::library_callback_param(
                    receiver_type,
                    method,
                    (arg_index, arg_count),
                    param_index,
                )
            })
            .flatten(),
    }
}

/// [`Adapter::declaration_stub_for`] for TS/JS: a declaration file `x.d.ts` (`.d.mts`,
/// `.d.cts`) describes the module `x.ts` / `x.tsx` / `x.js` (`.mts` / `.mjs`, `.cts` /
/// `.cjs`) beside it.
fn ts_declaration_stub_for(rel_path: &str) -> Vec<String> {
    for (suffix, sources) in [
        (".d.ts", &["ts", "tsx", "js", "jsx"][..]),
        (".d.mts", &["mts", "mjs"][..]),
        (".d.cts", &["cts", "cjs"][..]),
    ] {
        if let Some(stem) = rel_path.strip_suffix(suffix) {
            return sources.iter().map(|ext| format!("{stem}.{ext}")).collect();
        }
    }
    Vec::new()
}

/// [`Adapter::library_param_type`] for TS/JS: the function type the platform gives a callback
/// argument of one of its APIs ([`typing::library_callback_type`]), read off by the core like
/// a written one.
fn ts_library_param_type(call: LibraryCall<'_>, arg_index: usize) -> Option<String> {
    let arg_count = u32::try_from(call.arg_types.len()).ok()?;
    typing::library_callback_type(
        call.owner,
        call.method,
        (u32::try_from(arg_index).ok()?, arg_count),
    )
    .map(str::to_owned)
}

/// Returns the repo-relative files a relative module specifier (`./util`, `../a/b.js`) may bind,
/// most preferred first. Bare package specifiers return nothing (the core treats them as
/// external).
fn resolve_js_import(importer_rel_path: &str, spec: &str) -> Vec<String> {
    let is_relative =
        spec == "." || spec == ".." || spec.starts_with("./") || spec.starts_with("../");
    if !is_relative {
        return Vec::new();
    }
    let mut parts: Vec<&str> = importer_rel_path
        .rsplit_once('/')
        .map_or_else(Vec::new, |(dir, _)| dir.split('/').collect());
    for segment in spec.split('/') {
        match segment {
            "" | "." => {}
            ".." => {
                if parts.pop().is_none() {
                    return Vec::new();
                }
            }
            other => parts.push(other),
        }
    }
    let base = parts.join("/");
    let mut candidates = Vec::new();
    if let Some((stem, ext)) = base.rsplit_once('.')
        && !stem.ends_with('/')
        && let Some(ts_exts) = source_exts_for(ext)
    {
        candidates.extend(ts_exts.iter().map(|ts_ext| format!("{stem}.{ts_ext}")));
        candidates.push(base.clone());
    }
    candidates.extend(MODULE_EXTS.iter().map(|ext| format!("{base}.{ext}")));
    let dir_prefix = if base.is_empty() {
        String::new()
    } else {
        format!("{base}/")
    };
    candidates.extend(
        MODULE_EXTS
            .iter()
            .map(|ext| format!("{dir_prefix}index.{ext}")),
    );
    candidates
}

/// Extensions tried, in order, for an extensionless module specifier.
const MODULE_EXTS: &[&str] = &["ts", "tsx", "mts", "cts", "js", "jsx", "mjs", "cjs"];

/// TypeScript sources an emitted-extension specifier stands for (`./a.js` is `./a.ts`).
fn source_exts_for(ext: &str) -> Option<&'static [&'static str]> {
    match ext {
        "js" => Some(&["ts", "tsx"]),
        "jsx" => Some(&["tsx"]),
        "mjs" => Some(&["mts"]),
        "cjs" => Some(&["cts"]),
        "ts" | "tsx" | "mts" | "cts" => Some(&[]),
        _ => None,
    }
}

/// Node.js built-in modules (`module.builtinModules`), importable with or without the
/// `node:` scheme; a subpath (`fs/promises`, `path/posix`) is its module's.
const NODE_BUILTIN_MODULES: &[&str] = &[
    "assert",
    "async_hooks",
    "buffer",
    "child_process",
    "cluster",
    "console",
    "constants",
    "crypto",
    "dgram",
    "diagnostics_channel",
    "dns",
    "domain",
    "events",
    "fs",
    "http",
    "http2",
    "https",
    "inspector",
    "module",
    "net",
    "os",
    "path",
    "perf_hooks",
    "process",
    "punycode",
    "querystring",
    "readline",
    "repl",
    "stream",
    "string_decoder",
    "sys",
    "timers",
    "tls",
    "trace_events",
    "tty",
    "url",
    "util",
    "v8",
    "vm",
    "wasi",
    "worker_threads",
    "zlib",
];

/// Whether `import_path` names a Node.js built-in module (`fs`, `node:fs`, `fs/promises`,
/// `node:test`): the platform's standard library, not an npm dependency.
fn is_node_builtin(import_path: &str) -> bool {
    if let Some(rest) = import_path.strip_prefix("node:") {
        return !rest.is_empty();
    }
    let head = import_path.split('/').next().unwrap_or(import_path);
    NODE_BUILTIN_MODULES.binary_search(&head).is_ok()
}

/// The specifier of a Node.js built-in module without its optional `node:` scheme
/// (`node:fs/promises` is `fs/promises`), so both spellings name one module and one set of
/// external boundaries; any other specifier unchanged.
pub(crate) fn canonical_module_spec(spec: String) -> String {
    match spec.strip_prefix("node:") {
        Some(rest)
            if NODE_BUILTIN_MODULES
                .binary_search(&rest.split('/').next().unwrap_or(rest))
                .is_ok() =>
        {
            rest.to_owned()
        }
        _ => spec,
    }
}

/// Returns `true` for JS/TS test paths (`*.test.*`, `*.spec.*`, `__tests__/`).
fn is_ts_test_path(path: &Path) -> bool {
    let path_str = path.to_string_lossy();
    let in_test_dir = ["__tests__", "__mocks__", "test", "tests", "test-d"]
        .iter()
        .any(|dir| {
            path_str.starts_with(&format!("{dir}/")) || path_str.contains(&format!("/{dir}/"))
        });
    let has_test_name = path
        .file_name()
        .and_then(|name| name.to_str())
        .is_some_and(|name| name.contains(".test.") || name.contains(".spec."));
    in_test_dir || has_test_name
}

/// Returns `true` for ubiquitous JS/TS built-in container/string/promise methods.
fn is_js_builtin_method(name: &str) -> bool {
    matches!(
        name,
        "add"
            | "addEventListener"
            | "append"
            | "apply"
            | "at"
            | "bind"
            | "call"
            | "catch"
            | "charAt"
            | "charCodeAt"
            | "codePointAt"
            | "concat"
            | "delete"
            | "dispatchEvent"
            | "endsWith"
            | "entries"
            | "every"
            | "exec"
            | "fill"
            | "filter"
            | "finally"
            | "find"
            | "findIndex"
            | "findLast"
            | "findLastIndex"
            | "flat"
            | "flatMap"
            | "forEach"
            | "get"
            | "getReader"
            | "has"
            | "hasOwnProperty"
            | "includes"
            | "indexOf"
            | "join"
            | "keys"
            | "lastIndexOf"
            | "map"
            | "match"
            | "padEnd"
            | "padStart"
            | "pipeThrough"
            | "pipeTo"
            | "pop"
            | "push"
            | "reduce"
            | "releaseLock"
            | "removeEventListener"
            | "replace"
            | "replaceAll"
            | "reverse"
            | "set"
            | "shift"
            | "slice"
            | "some"
            | "sort"
            | "splice"
            | "split"
            | "startsWith"
            | "substring"
            | "test"
            | "then"
            | "throwIfAborted"
            | "toFixed"
            | "toISOString"
            | "toLowerCase"
            | "toString"
            | "toUpperCase"
            | "trim"
            | "trimEnd"
            | "trimStart"
            | "unshift"
            | "valueOf"
            | "values"
    )
}

/// Returns `true` for global JS/TS standard namespace objects and Web/DOM globals.
fn is_js_stdlib_qualifier(qualifier: &str) -> bool {
    matches!(
        qualifier,
        "AbortController"
            | "AbortSignal"
            | "Array"
            | "ArrayBuffer"
            | "Atomics"
            | "BigInt"
            | "Blob"
            | "Boolean"
            | "CustomEvent"
            | "DOMParser"
            | "Date"
            | "Document"
            | "Element"
            | "Error"
            | "FormData"
            | "Function"
            | "HTMLElement"
            | "Headers"
            | "IntersectionObserver"
            | "Intl"
            | "JSON"
            | "Map"
            | "Math"
            | "MutationObserver"
            | "Node"
            | "NodeList"
            | "Number"
            | "Object"
            | "Promise"
            | "Proxy"
            | "RangeError"
            | "ReadableStream"
            | "Reflect"
            | "RegExp"
            | "Request"
            | "ResizeObserver"
            | "Response"
            | "Set"
            | "String"
            | "Symbol"
            | "SyntaxError"
            | "TextDecoder"
            | "TextEncoder"
            | "TransformStream"
            | "TypeError"
            | "URL"
            | "URLSearchParams"
            | "Uint8Array"
            | "WeakMap"
            | "WeakSet"
            | "WebSocket"
            | "Window"
            | "WritableStream"
            | "XMLHttpRequest"
            | "console"
            | "crypto"
            | "document"
            | "fetch"
            | "getComputedStyle"
            | "globalThis"
            | "history"
            | "localStorage"
            | "location"
            | "matchMedia"
            | "navigator"
            | "performance"
            | "process"
            | "screen"
            | "self"
            | "sessionStorage"
            | "window"
    )
}

/// Returns the Tree-sitter [`Language`] grammar for TypeScript (`.ts` / `.js`).
#[must_use]
pub fn language_typescript() -> Language {
    tree_sitter_typescript::LANGUAGE_TYPESCRIPT.into()
}

/// Returns the Tree-sitter [`Language`] grammar for TSX (`.tsx` / `.jsx`).
#[must_use]
pub fn language_tsx() -> Language {
    tree_sitter_typescript::LANGUAGE_TSX.into()
}

/// Creates a reusable [`SourceParser`] configured for TypeScript (`.ts` / `.js`).
///
/// # Errors
///
/// Returns [`ParseError::LanguageVersionMismatch`] if the grammar ABI does not match.
pub fn new_parser() -> Result<SourceParser, ParseError> {
    SourceParser::new(&language_typescript())
}

/// Creates a reusable [`SourceParser`] configured for TSX (`.tsx` / `.jsx`).
///
/// # Errors
///
/// Returns [`ParseError::LanguageVersionMismatch`] if the grammar ABI does not match.
pub fn new_tsx_parser() -> Result<SourceParser, ParseError> {
    SourceParser::new(&language_tsx())
}

#[cfg(test)]
mod tests {
    use super::{new_parser, resolve_js_import};

    #[test]
    fn resolves_relative_specifiers_to_module_files() {
        let got = resolve_js_import("source/core/Client.ts", "../utils/merge.js");
        assert_eq!(
            got.first().map(String::as_str),
            Some("source/utils/merge.ts")
        );
        let sibling = resolve_js_import("src/a.ts", "./util");
        assert_eq!(sibling.first().map(String::as_str), Some("src/util.ts"));
        assert!(sibling.iter().any(|path| path == "src/util/index.ts"));
        assert_eq!(
            resolve_js_import("src/a.ts", "lodash"),
            Vec::<String>::new()
        );
        assert_eq!(resolve_js_import("a.ts", "../x"), Vec::<String>::new());
    }

    #[test]
    fn parses_valid_typescript_source() {
        let source = "export function main(): void { console.log('hi'); }\n";
        let mut parser = new_parser().expect("TS grammar should load");
        let tree = parser.parse(source).expect("valid TS should parse");
        assert_eq!(tree.root_node().kind(), "program");
        assert!(!tree.root_node().has_error());
    }

    #[test]
    fn parses_repeated_ambiguous_error_recovery_without_blowup() {
        // Repeated malformed generic/arrow constructs produce many merged GLR stack links;
        // accepting at EOF must remain bounded rather than enumerating 2^N paths.
        let source = "const v = a<b, c>(d => e<f, g>(h ? i : );\n".repeat(40);
        let mut parser = new_parser().expect("TS grammar should load");
        let tree = parser.parse(&source).expect("malformed TS should recover");
        assert!(matches!(tree.root_node().kind(), "program" | "ERROR"));
        assert!(tree.root_node().has_error());
    }
}
