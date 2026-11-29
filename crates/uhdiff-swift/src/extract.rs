//! Lowers a parsed Swift CST into the language-agnostic [`hir::File`].
//!
//! Declarations are handled here; callable bodies (bindings and call sites) are lowered by
//! [`crate::body`].

#![expect(
    clippy::return_and_then,
    reason = "`and_then` chains in match arms read better than early returns"
)]

use alloc::collections::{BTreeMap, BTreeSet};
use core::mem;

use uhdiff_hir::hir::{
    self, Binding, BindingSource, Callable, CallableKind, Field, Import, Param, TraitImpl,
    TypeDecl, TypeKind, Visibility,
};
use uhdiff_hir::parse::treesitter::{ParseError, Span};

use crate::ast::{
    AstNode, any_fielded_child, any_named_child, fields, find_last_named_child, find_named_child,
    first_named_child, for_each_fielded_child, for_each_named_child, kinds, last_named_child,
    parse_with, two_fields,
};
use crate::body::Body;
use crate::scope::{Resolver, nested_key};
use crate::stdlib;
use crate::types::{
    canonical, function_return_type, is_optional_type, named_tuple_fields, referenced, simple_name,
    starts_uppercase, strip_generics, tuple_element_types, type_path,
};

/// Parses Swift source text and lowers it directly into a [`hir::File`].
///
/// # Errors
///
/// Returns [`ParseError`] if the Swift parser cannot be initialized or fails to return a syntax
/// tree.
pub fn file(original: &str) -> Result<hir::File, ParseError> {
    let needs_blanking_hint =
        original.contains("nonisolated(unsafe)") || original.contains("for try await ");
    let first = parse_with(original, |tree| {
        let root = AstNode::new(tree.root_node());
        if root.has_error() || needs_blanking_hint {
            Err(ErrorMetrics::of(root))
        } else {
            Ok(lower_tree(root, original))
        }
    })?;
    let first_metrics = match first {
        Ok(hir) => return Ok(hir),
        Err(metrics) => metrics,
    };
    // Tree-sitter Swift cannot parse a property wrapper on a local (`@Shared(.k) var x`)
    // and may then lose the whole file; the wrappers carry nothing the HIR needs. It also
    // reads the body brace of `if unsafe cond {` as a trailing closure, and does not yet
    // accept Swift 6 typed throws (`throws(E)`) or `for try await x in try ...`.
    let blanked = blank_typealias_where(&blank_typed_throws(&blank_for_try_await(
        &blank_conformance_attributes(&blank_unsafe_markers(&blank_property_wrappers(original))),
    )));
    let mut best: Option<(ErrorMetrics, String)> = parse_with(&blanked, |retry| {
        let retry_root = AstNode::new(retry.root_node());
        let retry_metrics = ErrorMetrics::of(retry_root);
        let use_retry = retry_metrics.is_better_than(first_metrics)
            || (!first_metrics.has_error && !retry_metrics.has_error);
        use_retry.then_some(retry_metrics)
    })
    .ok()
    .flatten()
    .map(|metrics| (metrics, blanked));
    if best.as_ref().is_none_or(|(metrics, _)| metrics.has_error) {
        let base_src = best.as_ref().map_or(original, |(_, src)| src.as_str());
        let base_metrics = best.as_ref().map_or(first_metrics, |(metrics, _)| *metrics);
        if base_src.contains("#if ") || base_src.contains("#if(") {
            let no_cond = blank_conditional_directives(base_src);
            if let Ok(Some(metrics)) = parse_with(&no_cond, |retry| {
                let retry_root = AstNode::new(retry.root_node());
                let retry_metrics = ErrorMetrics::of(retry_root);
                retry_metrics
                    .is_better_than(base_metrics)
                    .then_some(retry_metrics)
            }) {
                best = Some((metrics, no_cond));
            }
        }
    }
    if let Some((_, best_src)) = best {
        return parse_with(&best_src, |tree| {
            lower_tree(AstNode::new(tree.root_node()), &best_src)
        });
    }
    parse_with(original, |tree| {
        lower_tree(AstNode::new(tree.root_node()), original)
    })
}

/// Lowers a parsed Swift root node into a [`hir::File`].
fn lower_tree(root: AstNode<'_>, source: &str) -> hir::File {
    let (members, resolver) = collect_members(root, source);
    let mut lowerer = Lowerer::new(source, members, resolver);
    for_each_named_child(root, |child| lowerer.decl(child, None));
    lowerer.finish()
}

/// Summary of syntax errors in a parsed tree, used to compare original vs blanked retries
/// without holding two [`seated_tree::SeatedTree`] borrows simultaneously.
#[derive(Clone, Copy)]
struct ErrorMetrics {
    /// Whether the root node reports any descendant error.
    has_error: bool,
    /// Whether the root node itself is an `ERROR` node.
    is_error: bool,
    /// Total count of `ERROR` and `MISSING` nodes in the tree.
    error_count: usize,
}

impl ErrorMetrics {
    /// Computes error metrics for `root`.
    fn of(root: AstNode<'_>) -> Self {
        let has_error = root.has_error();
        Self {
            has_error,
            is_error: root.is_error(),
            error_count: if has_error { error_node_count(root) } else { 0 },
        }
    }

    /// Returns `true` if `self` recovers more of the file than `first`.
    const fn is_better_than(self, first: Self) -> bool {
        !self.has_error
            || (first.is_error && !self.is_error)
            || self.error_count < first.error_count
    }
}

/// Counts `ERROR` and missing nodes in the syntax tree rooted at `root`.
fn error_node_count(root: AstNode<'_>) -> usize {
    let mut stack = vec![root];
    let mut count = 0_usize;
    while let Some(current) = stack.pop() {
        if current.is_error() {
            count = count.saturating_add(1);
            continue;
        }
        if !current.has_error() {
            continue;
        }
        let mut has_child = false;
        for_each_fielded_child(current, |_fid, child| {
            has_child = true;
            stack.push(child);
        });
        if !has_child {
            // Leaf node with `has_error() == true` is a Tree-sitter `MISSING` node.
            count = count.saturating_add(1);
        }
    }
    count
}

/// Blanks property-wrapper attributes (`@Shared(.key) var x`) with spaces, keeping every
/// byte offset and line break.
fn blank_property_wrappers(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = bytes.to_vec();
    let mut idx = 0_usize;
    while let Some(&byte) = bytes.get(idx) {
        match (byte == b'@').then(|| wrapper_end(bytes, idx)).flatten() {
            Some(end) => {
                for slot in out.get_mut(idx..end).into_iter().flatten() {
                    *slot = b' ';
                }
                idx = end;
            }
            None => idx = idx.saturating_add(1),
        }
    }
    String::from_utf8(out).unwrap_or_else(|_err| src.to_owned())
}

/// Blanks `unsafe` expression markers (`unsafe ptr.pointee`) with spaces, keeping every byte
/// offset. A declaration or use of a name `unsafe` (`let unsafe = 1`, `.unsafe`, `@unsafe`,
/// `unsafe(x)`, `unsafe: x`) is kept.
fn blank_unsafe_markers(src: &str) -> String {
    const MARKER: &str = "unsafe";
    const DECLARING: [&str; 13] = [
        "func",
        "var",
        "let",
        "case",
        "enum",
        "struct",
        "class",
        "protocol",
        "typealias",
        "associatedtype",
        "actor",
        "import",
        "operator",
    ];
    let bytes = src.as_bytes();
    let mut out = bytes.to_vec();
    let is_ident = |byte: u8| byte.is_ascii_alphanumeric() || byte == b'_';
    for (at, _) in src.match_indices(MARKER) {
        let end = at.saturating_add(MARKER.len());
        let before = src
            .get(..at)
            .unwrap_or_default()
            .trim_end_matches([' ', '\t']);
        let declared = DECLARING.iter().any(|word| {
            before
                .strip_suffix(word)
                .is_some_and(|head| head.bytes().next_back().is_none_or(|byte| !is_ident(byte)))
        });
        let operand = bytes
            .get(end)
            .is_some_and(|byte| matches!(byte, b' ' | b'\t' | b'\n' | b'\r'))
            && src
                .get(end..)
                .unwrap_or_default()
                .trim_start_matches([' ', '\t', '\n', '\r'])
                .bytes()
                .next()
                .is_some_and(|byte| {
                    is_ident(byte) || matches!(byte, b'$' | b'(' | b'&' | b'[' | b'.' | b'!')
                });
        let attached = src
            .get(..at)
            .unwrap_or_default()
            .bytes()
            .next_back()
            .is_some_and(|byte| is_ident(byte) || matches!(byte, b'.' | b'@' | b'`'));
        let marker = operand && !declared && !attached;
        if marker {
            for slot in out.get_mut(at..end).into_iter().flatten() {
                *slot = b' ';
            }
        }
    }
    String::from_utf8(out).unwrap_or_else(|_err| src.to_owned())
}

/// Blanks `where ...` clauses on `typealias` declarations (e.g.
/// `public typealias Foo<T> = Bar<T> where T: Baz`) which Tree-sitter Swift rejects, preserving
/// all byte offsets and line breaks.
fn blank_typealias_where(src: &str) -> String {
    if !src.contains("typealias ") {
        return src.to_owned();
    }
    let mut out = src.as_bytes().to_vec();
    let mut line_start = 0_usize;
    for raw_line in src.split_inclusive('\n') {
        let trimmed = raw_line.trim_start();
        let has_typealias = trimmed.contains("typealias ")
            && (trimmed.starts_with("typealias ")
                || trimmed.contains(" typealias ")
                || trimmed.contains("\ttypealias "));
        if has_typealias
            && let Some(eq_pos) = raw_line.find('=')
            && let Some(rel_where) = raw_line.get(eq_pos..).and_then(|tail| tail.find(" where "))
        {
            let start = line_start.saturating_add(eq_pos).saturating_add(rel_where);
            let line_end = line_start.saturating_add(raw_line.trim_end_matches(['\r', '\n']).len());
            for slot in out.get_mut(start..line_end).into_iter().flatten() {
                *slot = b' ';
            }
        }
        line_start = line_start.saturating_add(raw_line.len());
    }
    String::from_utf8(out).unwrap_or_else(|_err| src.to_owned())
}

/// Blanks `#if` / `#elseif` / `#else` / `#endif` compiler-control directive lines with spaces
/// when Tree-sitter Swift fails to parse conditional directives inside `switch` cases or
/// expressions, preserving all byte offsets and line numbers.
fn blank_conditional_directives(src: &str) -> String {
    let mut out = src.as_bytes().to_vec();
    let mut line_start = 0_usize;
    for raw_line in src.split_inclusive('\n') {
        let trimmed = raw_line.trim_start();
        let is_directive = trimmed.starts_with("#if ")
            || trimmed.starts_with("#if(")
            || trimmed.starts_with("#elseif ")
            || trimmed.starts_with("#elseif(")
            || trimmed.starts_with("#else")
                && trimmed
                    .as_bytes()
                    .get(5)
                    .is_none_or(|byte| !byte.is_ascii_alphanumeric() && *byte != b'_')
            || trimmed.starts_with("#endif")
                && trimmed
                    .as_bytes()
                    .get(6)
                    .is_none_or(|byte| !byte.is_ascii_alphanumeric() && *byte != b'_');
        if is_directive {
            let line_end = line_start.saturating_add(raw_line.trim_end_matches(['\r', '\n']).len());
            for slot in out.get_mut(line_start..line_end).into_iter().flatten() {
                *slot = b' ';
            }
        }
        line_start = line_start.saturating_add(raw_line.len());
    }
    String::from_utf8(out).unwrap_or_else(|_err| src.to_owned())
}

/// Blanks Swift 6 conformance attributes (`@retroactive`, `@unchecked`), `nonisolated(unsafe)`,
/// and legacy ownership keywords (`__owned`, `__shared`, `__consuming`) with spaces when
/// Tree-sitter Swift fails to parse them, preserving all byte offsets.
fn blank_conformance_attributes(src: &str) -> String {
    const TOKENS: [&str; 7] = [
        "@retroactive",
        "@unchecked",
        "nonisolated(unsafe)",
        "nonisolated(nonsending)",
        "__owned",
        "__shared",
        "__consuming",
    ];
    let bytes = src.as_bytes();
    let mut out = bytes.to_vec();
    let is_ident = |byte: u8| byte.is_ascii_alphanumeric() || byte == b'_';
    for token in TOKENS {
        for (at, _) in src.match_indices(token) {
            let end = at.saturating_add(token.len());
            let before_ok = at == 0
                || bytes
                    .get(at.saturating_sub(1))
                    .is_none_or(|&byte| !is_ident(byte));
            let after_ok = bytes.get(end).is_none_or(|&byte| !is_ident(byte));
            if before_ok && after_ok {
                for slot in out.get_mut(at..end).into_iter().flatten() {
                    *slot = b' ';
                }
            }
        }
    }
    String::from_utf8(out).unwrap_or_else(|_err| src.to_owned())
}

/// Blanks `try await` inside `for try await x in [try] ...` loops with spaces when Tree-sitter
/// Swift fails to parse async-throwing `for` loops, preserving all byte offsets.
fn blank_for_try_await(src: &str) -> String {
    const NEEDLE: &str = "for try await ";
    if !src.contains(NEEDLE) {
        return src.to_owned();
    }
    let bytes = src.as_bytes();
    let mut out = bytes.to_vec();
    let is_ident = |byte: u8| byte.is_ascii_alphanumeric() || byte == b'_';
    for (at, _) in src.match_indices(NEEDLE) {
        let before_ok = at == 0
            || bytes
                .get(at.saturating_sub(1))
                .is_none_or(|&byte| !is_ident(byte));
        if before_ok {
            let start = at.saturating_add(4); // keep `"for "`
            let end = at.saturating_add(NEEDLE.len());
            for slot in out.get_mut(start..end).into_iter().flatten() {
                *slot = b' ';
            }
            // Also blank `try ` in `for try await x in try seq {` on the same line.
            if let Some(rest) = src.get(end..) {
                let line_end = rest.find('\n').unwrap_or(rest.len());
                if let Some(line) = rest.get(..line_end)
                    && let Some(in_try) = line.find(" in try ")
                {
                    let try_start = end.saturating_add(in_try).saturating_add(4);
                    let try_end = try_start.saturating_add(3);
                    for slot in out.get_mut(try_start..try_end).into_iter().flatten() {
                        *slot = b' ';
                    }
                }
            }
        }
    }
    String::from_utf8(out).unwrap_or_else(|_err| src.to_owned())
}

/// Blanks Swift 6 typed-throws error clauses (`throws(E)` -> `throws   `) with spaces when
/// Tree-sitter Swift fails to parse them, preserving all byte offsets.
fn blank_typed_throws(src: &str) -> String {
    const NEEDLE: &str = "throws(";
    if !src.contains(NEEDLE) {
        return src.to_owned();
    }
    let bytes = src.as_bytes();
    let mut out = bytes.to_vec();
    let is_ident = |byte: u8| byte.is_ascii_alphanumeric() || byte == b'_';
    for (at, _) in src.match_indices(NEEDLE) {
        let before_ok = at == 0
            || bytes
                .get(at.saturating_sub(1))
                .is_none_or(|&byte| !is_ident(byte));
        if !before_ok {
            continue;
        }
        let open = at.saturating_add(6); // index of `(`
        let mut depth = 0_usize;
        let mut close = None;
        for (offset, &byte) in bytes.get(open..).into_iter().flatten().enumerate() {
            match byte {
                b'\n' | b'\r' => break,
                b'(' => depth = depth.saturating_add(1),
                b')' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        close = Some(open.saturating_add(offset).saturating_add(1));
                        break;
                    }
                }
                _ => {}
            }
        }
        if let Some(end) = close {
            for slot in out.get_mut(open..end).into_iter().flatten() {
                *slot = b' ';
            }
        }
    }
    String::from_utf8(out).unwrap_or_else(|_err| src.to_owned())
}

/// Returns the end of the one-line property-wrapper attribute at `at`, if it precedes a
/// `var` or `let`.
fn wrapper_end(bytes: &[u8], at: usize) -> Option<usize> {
    let mut idx = at.checked_add(1)?;
    if !bytes.get(idx)?.is_ascii_uppercase() {
        return None;
    }
    while bytes
        .get(idx)
        .is_some_and(|&byte| byte.is_ascii_alphanumeric() || byte == b'_' || byte == b'.')
    {
        idx = idx.saturating_add(1);
    }
    if bytes.get(idx) == Some(&b'(') {
        let mut depth = 0_usize;
        loop {
            match *bytes.get(idx)? {
                b'(' => depth = depth.saturating_add(1),
                b')' => depth = depth.saturating_sub(1),
                b'\n' => return None,
                _ => {}
            }
            idx = idx.saturating_add(1);
            if depth == 0 {
                break;
            }
        }
    }
    let end = idx;
    while matches!(bytes.get(idx), Some(b' ' | b'\t')) {
        idx = idx.saturating_add(1);
    }
    let rest = bytes.get(idx..)?;
    (rest.starts_with(b"var ") || rest.starts_with(b"let ")).then_some(end)
}

/// One parameter's `(external_label, canonical_type, has_default)` tuple for contextual typing.
type ParamSpec = (Option<String>, String, bool);

/// Members of the types declared in one file, collected before lowering so method bodies
/// can tell implicit `self` members from free names.
#[derive(Debug, Default)]
pub(crate) struct Members {
    /// Property name to canonical type (if known), per simple type name.
    pub props: BTreeMap<String, BTreeMap<String, Option<String>>>,
    /// Method names, per simple type name.
    pub methods: BTreeMap<String, BTreeSet<String>>,
    /// Names of the free functions declared in the file.
    pub functions: BTreeSet<String>,
    /// Names of top-level global variables/constants declared in the file.
    pub globals: BTreeSet<String>,
    /// Computed property names, per type key.
    pub computed: BTreeMap<String, BTreeSet<String>>,
    /// Optional-typed property names (`T?` / `Optional<T>`), per type key.
    pub optional_props: BTreeMap<String, BTreeSet<String>>,
    /// Keys of the structs and enums declared without an `init` in their body.
    pub memberwise: BTreeSet<String>,
    /// Keys of the types given an `init` by a declaration or extension in the file.
    pub inits: BTreeSet<String>,
    /// Keys of the types given an explicit 0-parameter `init()` in the file.
    pub zero_arg_inits: BTreeSet<String>,
    /// Element type of `ExpressibleByArrayLiteral` types declaring `init(arrayLiteral:)` in
    /// this file, keyed by owner type key.
    pub array_literal_elem: BTreeMap<String, String>,
    /// Static/class method name to owner type keys declaring it in this file.
    pub static_methods: BTreeMap<String, Vec<String>>,
    /// Parameter `(external_label, canonical_type, has_default)` lists per
    /// `(owner_key, callable_name)` for same-file contextual type propagation into implicit
    /// member call arguments.
    #[expect(
        clippy::type_complexity,
        reason = "per-overload label+type+default table"
    )]
    pub callable_params: BTreeMap<(String, String), Vec<Vec<(Option<String>, String, bool)>>>,
    /// Agreed return type per `(stdlib_protocol_name, method_name)` for same-file stdlib protocol
    /// extensions (e.g. `extension BidirectionalCollection { func ... -> [Item] }`).
    pub stdlib_proto_returns: BTreeMap<(String, String), Option<String>>,
    /// Agreed return type per `(owner_key, method_name)` for same-file methods (`None` when
    /// overloads disagree).
    pub method_returns: BTreeMap<(String, String), Option<String>>,
    /// Generic parameter constraints declared on each type in the file, inherited by same-file
    /// `extension` blocks of that type.
    pub type_generics: BTreeMap<String, BTreeMap<String, String>>,
    /// Return types of function-typed `typealias` declarations, keyed by nested alias key.
    pub fn_alias_returns: BTreeMap<String, String>,
    /// Canonical `"func(...)"` types of function-typed `typealias` declarations, keyed by alias key.
    pub fn_alias_types: BTreeMap<String, String>,
    /// Return types of function-typed properties, keyed by `(owner_key, prop_name)`.
    pub prop_fn_returns: BTreeMap<(String, String), String>,
    /// Ordered stored properties `(name, type_name, has_default)` for structs that get a
    /// compiler-synthesized memberwise initializer (no explicit `init` in their primary body).
    pub stored_props: BTreeMap<String, Vec<(String, String, bool)>>,
    /// Payload types per `(enum_key, case_name)` for enum cases with associated values.
    pub enum_cases: BTreeMap<(String, String), Vec<String>>,
}

impl Members {
    /// Returns `true` if `owner` declares a property called `name` in this file.
    pub(crate) fn has_prop(&self, owner: &str, name: &str) -> bool {
        self.props
            .get(owner)
            .is_some_and(|props| props.contains_key(name))
    }

    /// Returns the declared type of property `name` on `owner`, if known.
    pub(crate) fn prop_type(&self, owner: &str, name: &str) -> Option<&str> {
        self.props
            .get(owner)
            .and_then(|props| props.get(name))
            .and_then(Option::as_deref)
    }

    /// Returns `true` if `key` names a value type of this file whose only initializers are
    /// the compiler-synthesized ones, which have no callable to point an edge at.
    pub(crate) fn only_synthesized_init(&self, key: &str) -> bool {
        self.memberwise.contains(key) && !self.inits.contains(key)
    }

    /// Returns `true` if `owner` has a computed property called `name` in this file.
    pub(crate) fn is_computed(&self, owner: &str, name: &str) -> bool {
        self.computed
            .get(owner)
            .is_some_and(|props| props.contains(name))
    }

    /// Returns `true` if property `name` on `owner` is declared with an optional type.
    pub(crate) fn is_optional_prop(&self, owner: &str, name: &str) -> bool {
        self.optional_props
            .get(owner)
            .is_some_and(|props| props.contains(name))
    }

    /// Returns `true` if `owner` declares a method called `name` in this file.
    pub(crate) fn has_method(&self, owner: &str, name: &str) -> bool {
        self.methods
            .get(owner)
            .is_some_and(|methods| methods.contains(name))
    }

    /// Returns the unambiguous parameter type of `owner.callee` for an argument with external
    /// `label` at 0-based position `pos`, filtering overloads by `call_labels` and `arg_count`
    /// so unrelated overloads do not suppress contextual typing. For `init`, falls back to a
    /// stored property of `owner` matching `label` (memberwise init).
    pub(crate) fn param_type(
        &self,
        owner: &str,
        callee: &str,
        label: Option<&str>,
        pos: usize,
        (call_labels, arg_count): (&[Option<String>], usize),
    ) -> Option<&str> {
        if let Some(overloads) = self
            .callable_params
            .get(&(owner.to_owned(), callee.to_owned()))
        {
            let filtered: Vec<&[ParamSpec]> = overloads
                .iter()
                .filter(|params| overload_accepts(params, call_labels, arg_count))
                .map(Vec::as_slice)
                .collect();
            let candidates: Vec<&[ParamSpec]> = if filtered.is_empty() {
                overloads.iter().map(Vec::as_slice).collect()
            } else {
                filtered
            };
            if let Some(agreed) = agreed_param_type(&candidates, label, pos) {
                return Some(agreed);
            }
        }
        if callee == "init"
            && let Some(lbl) = label
        {
            return self.prop_type(owner, lbl);
        }
        None
    }

    /// Returns the agreed parameter type at `pos` for a trailing closure argument (where Swift
    /// omits the parameter's external label) on same-file overloads of `owner.callee`.
    pub(crate) fn trailing_closure_param_type(
        &self,
        owner: &str,
        callee: &str,
        pos: usize,
        (call_labels, arg_count): (&[Option<String>], usize),
    ) -> Option<&str> {
        let overloads = self
            .callable_params
            .get(&(owner.to_owned(), callee.to_owned()))?;
        let filtered: Vec<&[ParamSpec]> = overloads
            .iter()
            .filter(|params| overload_accepts(params, call_labels, arg_count))
            .map(Vec::as_slice)
            .collect();
        let candidates: Vec<&[ParamSpec]> = if filtered.is_empty() {
            overloads.iter().map(Vec::as_slice).collect()
        } else {
            filtered
        };
        let mut agreed: Option<&str> = None;
        for params in candidates {
            let Some((_, ty, _)) = params.get(pos) else {
                continue;
            };
            if ty.is_empty() || ty.starts_with('<') {
                return None;
            }
            match agreed {
                Some(prev) if prev != ty.as_str() => return None,
                Some(_) => {}
                None => agreed = Some(ty.as_str()),
            }
        }
        agreed
    }

    /// Returns the agreed same-file return type of `proto.method` on a stdlib protocol extension.
    pub(crate) fn stdlib_proto_return(&self, proto: &str, method: &str) -> Option<&str> {
        self.stdlib_proto_returns
            .get(&(proto.to_owned(), method.to_owned()))
            .and_then(Option::as_deref)
    }

    /// Returns the agreed same-file return type of `owner.method`, if unique.
    pub(crate) fn method_return(&self, owner: &str, method: &str) -> Option<&str> {
        self.method_returns
            .get(&(owner.to_owned(), method.to_owned()))
            .and_then(Option::as_deref)
    }

    /// Returns the return type of a function-typed property `owner.name`, resolving through
    /// same-file function `typealias` declarations if needed.
    pub(crate) fn prop_fn_return(&self, owner: &str, name: &str) -> Option<&str> {
        if let Some(ret) = self
            .prop_fn_returns
            .get(&(owner.to_owned(), name.to_owned()))
        {
            return Some(ret.as_str());
        }
        let prop_ty = self.prop_type(owner, name)?;
        self.fn_alias_return(prop_ty, Some(owner))
    }

    /// Returns the return type of a function `typealias` named `raw`, searching from `scope`
    /// outwards.
    pub(crate) fn fn_alias_return(&self, raw: &str, scope: Option<&str>) -> Option<&str> {
        let base = type_path(raw);
        let mut current = scope;
        while let Some(key) = current {
            let candidate = nested_key(Some(key), base);
            if let Some(ret) = self.fn_alias_returns.get(&candidate) {
                return Some(ret.as_str());
            }
            current = key.rsplit_once('~').map(|(outer, _)| outer);
        }
        self.fn_alias_returns.get(base).map(String::as_str)
    }

    /// Returns the canonical `"func(...)"` type of a function `typealias` named `raw`, searching
    /// from `scope` outwards.
    pub(crate) fn fn_alias_type(&self, raw: &str, scope: Option<&str>) -> Option<&str> {
        let base = type_path(raw);
        let mut current = scope;
        while let Some(key) = current {
            let candidate = nested_key(Some(key), base);
            if let Some(fn_ty) = self.fn_alias_types.get(&candidate) {
                return Some(fn_ty.as_str());
            }
            current = key.rsplit_once('~').map(|(outer, _)| outer);
        }
        self.fn_alias_types.get(base).map(String::as_str)
    }

    /// Returns the unique same-file owner key declaring a `static`/`class` method named `method`
    /// that accepts `(call_labels, arg_count)`, when the call has at least one explicit label.
    pub(crate) fn unique_static_owner(
        &self,
        method: &str,
        call_labels: &[Option<String>],
        arg_count: usize,
    ) -> Option<&str> {
        if !call_labels.iter().any(Option::is_some) {
            return None;
        }
        let owners = self.static_methods.get(method)?;
        let mut matched: Option<&str> = None;
        for owner in owners {
            let accepts = self
                .callable_params
                .get(&(owner.clone(), method.to_owned()))
                .is_some_and(|overloads| {
                    overloads
                        .iter()
                        .any(|params| overload_accepts(params, call_labels, arg_count))
                });
            if !accepts {
                continue;
            }
            match matched {
                Some(prev) if prev != owner.as_str() => return None,
                Some(_) => {}
                None => matched = Some(owner.as_str()),
            }
        }
        matched
    }
}

/// Returns the single parameter type agreed on by `overloads` for `label` / `pos`, if any.
fn agreed_param_type<'params>(
    overloads: &[&'params [ParamSpec]],
    label: Option<&str>,
    pos: usize,
) -> Option<&'params str> {
    let mut agreed: Option<&str> = None;
    for params in overloads {
        let found = label.map_or_else(
            || {
                params
                    .get(pos)
                    .filter(|(ext_label, _, _)| ext_label.is_none())
                    .map(|(_, ty, _)| ty.as_str())
            },
            |lbl| {
                params
                    .iter()
                    .find(|(ext_label, _, _)| ext_label.as_deref() == Some(lbl))
                    .map(|(_, ty, _)| ty.as_str())
            },
        );
        let Some(ty) = found else {
            continue;
        };
        if ty.is_empty() || ty.starts_with('<') {
            return None;
        }
        match agreed {
            Some(prev) if prev != ty => return None,
            Some(_) => {}
            None => agreed = Some(ty),
        }
    }
    agreed
}

/// Returns `true` if `params` can accept a call with `call_labels` (in declaration order) and
/// `arg_count` arguments, rejecting overloads that would have to skip a non-defaulted parameter.
fn overload_accepts(
    params: &[(Option<String>, String, bool)],
    call_labels: &[Option<String>],
    arg_count: usize,
) -> bool {
    if arg_count > params.len() {
        return false;
    }
    let mut param_iter = params.iter();
    for want in call_labels {
        let mut matched = false;
        for (have, _, has_default) in param_iter.by_ref() {
            if have == want {
                matched = true;
                break;
            }
            if !*has_default {
                return false;
            }
        }
        if !matched {
            return false;
        }
    }
    let trailing_closures = arg_count.saturating_sub(call_labels.len());
    let mut non_default_remaining = 0_usize;
    for (_, _, has_default) in param_iter {
        if !*has_default {
            non_default_remaining = non_default_remaining.saturating_add(1);
        }
    }
    non_default_remaining <= trailing_closures
}

/// Collects the imported modules, the keys of the declared and extended types, and every
/// property and method name of each of those types.
fn collect_members(root: AstNode<'_>, src: &str) -> (Members, Resolver) {
    let ks = kinds();
    let mut resolver = Resolver::default();
    let mut members = Members::default();
    for_each_named_child(root, |child| {
        let ck = child.kind_id();
        if ck == ks.import_declaration {
            if let Some(module) = find_named_child(child, |part| part.kind_id() == ks.identifier)
                .and_then(first_named_child)
            {
                let _: bool = resolver.modules.insert(module.text(src).to_owned());
            }
        } else if ck == ks.function_declaration {
            if let Some(name) = function_name(child, src) {
                record_callable_params(child, src, "", &name, None, &mut members);
                let _: bool = members.functions.insert(name);
            }
        } else if ck == ks.property_declaration {
            for entry in property_entries(child, src, None) {
                if let Some(name) = entry.name {
                    let _: bool = members.globals.insert(name);
                }
            }
        } else {
            // Other top-level declaration.
        }
    });
    collect_members_in(root, src, None, &mut members, &mut resolver);
    (members, resolver)
}

/// Recursive worker for [`collect_members`]; `outer` is the key of the enclosing type.
#[expect(
    clippy::too_many_lines,
    reason = "collects types, aliases, generic constraints, and members recursively in one pass"
)]
fn collect_members_in(
    node: AstNode<'_>,
    src: &str,
    outer: Option<&str>,
    out: &mut Members,
    resolver: &mut Resolver,
) {
    let ks = kinds();
    let fs = fields();
    for_each_named_child(node, |child| {
        let ck = child.kind_id();
        if ck == ks.typealias_declaration {
            let mut alias_node = None;
            let mut target_node = None;
            for_each_fielded_child(child, |fid, part| {
                if fid == fs.name {
                    if alias_node.is_none() {
                        alias_node = Some(part);
                    } else if target_node.is_none() {
                        target_node = Some(part);
                    } else {
                        // Additional name field.
                    }
                }
            });
            if let Some(alias) = alias_node {
                let alias_key = nested_key(outer, alias.text(src));
                let _: bool = resolver.declared.insert(alias_key.clone());
                if let Some(target) = target_node {
                    if let Some(ret_ty) = function_return_type(target, src, outer) {
                        drop(out.fn_alias_returns.insert(alias_key.clone(), ret_ty));
                    }
                    if let Some(canon) = canonical(target, src, outer) {
                        if canon.starts_with("func(") {
                            drop(out.fn_alias_types.insert(alias_key, canon));
                        } else {
                            if canon.contains('<') {
                                drop(
                                    resolver
                                        .generic_aliases
                                        .insert(alias_key.clone(), canon.clone()),
                                );
                            }
                            let target_path = strip_generics(&canon);
                            if !target_path.is_empty() {
                                drop(resolver.aliases.insert(alias_key, target_path));
                            }
                        }
                    }
                }
            }
            return;
        }
        if ck != ks.class_declaration && ck != ks.protocol_declaration {
            return;
        }
        let Some(name) = decl_key(child, src, outer, resolver) else {
            return;
        };
        let _: bool = resolver.declared.insert(name.clone());
        let (decl_kind_opt, body_opt) = two_fields(child, fs.declaration_kind, fs.body);
        let decl_kw = decl_kind_opt.map_or("", |kw| kw.text(src));
        let extension = decl_kw == "extension";
        let spread = if extension {
            &mut resolver.extended
        } else {
            &mut resolver.defined
        };
        let _: bool = spread.insert(name.clone());
        for_each_named_child(child, |spec| {
            if spec.kind_id() == ks.inheritance_specifier
                && let Some(base) = spec
                    .child_by_field_id(fs.inherits_from)
                    .and_then(|base| canonical(base, src, None))
            {
                let base_path = type_path(&base).to_owned();
                let bases = resolver.inherits.entry(name.clone()).or_default();
                bases.push(base_path.clone());
                if !extension {
                    resolver
                        .primary_inherits
                        .entry(name.clone())
                        .or_default()
                        .push(base_path);
                }
            }
        });
        let Some(body) = body_opt else {
            return;
        };
        let is_struct = decl_kw == "struct";
        let value_type = matches!(decl_kw, "struct" | "enum");
        let has_init = any_named_child(body, |member| member.kind_id() == ks.init_declaration);
        let set = if has_init {
            Some(&mut out.inits)
        } else {
            value_type.then_some(&mut out.memberwise)
        };
        if let Some(keys) = set {
            let _: bool = keys.insert(name.clone());
        }
        if !extension {
            let own_generics = generic_constraints(child, src);
            if !own_generics.is_empty() {
                drop(out.type_generics.insert(name.clone(), own_generics));
            }
        }
        collect_type_members(body, src, &name, is_struct && !has_init, out);
        collect_members_in(body, src, Some(&name), out, resolver);
    });
}

/// Collects properties, methods, enum cases and initializers directly declared in a type `body`.
#[expect(
    clippy::too_many_lines,
    reason = "collects properties, methods, return types, inits, and enum payloads in one pass"
)]
fn collect_type_members(
    body: AstNode<'_>,
    src: &str,
    owner: &str,
    record_stored: bool,
    out: &mut Members,
) {
    let ks = kinds();
    let fs = fields();
    for_each_named_child(body, |member| {
        let mk = member.kind_id();
        if mk == ks.property_declaration || mk == ks.protocol_property_declaration {
            let member_is_static = is_static(member, src);
            for entry in property_entries(member, src, Some(owner)) {
                let Some(prop_name) = entry.name else {
                    continue;
                };
                if entry.computed.is_some() || mk == ks.protocol_property_declaration {
                    let _: bool = out
                        .computed
                        .entry(owner.to_owned())
                        .or_default()
                        .insert(prop_name.clone());
                } else if record_stored && !member_is_static {
                    let stored_ty = entry.type_name.clone().unwrap_or_default();
                    out.stored_props.entry(owner.to_owned()).or_default().push((
                        prop_name.clone(),
                        stored_ty,
                        entry.value.is_some(),
                    ));
                } else {
                    // Static or non-memberwise stored property.
                }
                if let Some(ty_node) = entry.type_node
                    && let Some(ret_ty) = function_return_type(ty_node, src, Some(owner))
                {
                    drop(
                        out.prop_fn_returns
                            .insert((owner.to_owned(), prop_name.clone()), ret_ty),
                    );
                }
                if entry.is_optional {
                    let _: bool = out
                        .optional_props
                        .entry(owner.to_owned())
                        .or_default()
                        .insert(prop_name.clone());
                }
                drop(
                    out.props
                        .entry(owner.to_owned())
                        .or_default()
                        .insert(prop_name, entry.type_name),
                );
            }
        } else if mk == ks.function_declaration || mk == ks.protocol_function_declaration {
            if let Some(method) = function_name(member, src) {
                record_callable_params(member, src, owner, &method, Some(owner), out);
                let mut last_ret = None;
                for_each_fielded_child(member, |fid, child| {
                    if fid == fs.name && ks.is_type_kind(child.kind_id()) {
                        last_ret = Some(child);
                    }
                });
                let own_tparams = declared_type_params(member, src);
                let ret_ty = (!is_async(member))
                    .then(|| {
                        last_ret
                            .and_then(|ty| canonical(ty, src, Some(owner)))
                            .filter(|ty| {
                                !ty.is_empty()
                                    && ty != "Void"
                                    && !own_tparams.iter().any(|tp| tp == type_path(ty))
                            })
                    })
                    .flatten();
                if ret_ty.is_some() {
                    let ret_entry = out
                        .method_returns
                        .entry((owner.to_owned(), method.clone()))
                        .or_insert_with(|| ret_ty.clone());
                    if *ret_entry != ret_ty {
                        *ret_entry = None;
                    }
                }
                if stdlib::is_stdlib_protocol(owner) {
                    let entry = out
                        .stdlib_proto_returns
                        .entry((owner.to_owned(), method.clone()))
                        .or_insert_with(|| ret_ty.clone());
                    if *entry != ret_ty {
                        *entry = None;
                    }
                }
                if mk == ks.function_declaration && is_static(member, src) {
                    let owners = out.static_methods.entry(method.clone()).or_default();
                    if !owners.iter().any(|existing| existing == owner) {
                        owners.push(owner.to_owned());
                    }
                }
                let _: bool = out
                    .methods
                    .entry(owner.to_owned())
                    .or_default()
                    .insert(method);
            }
        } else if mk == ks.init_declaration {
            let has_params = any_named_child(member, |child| child.kind_id() == ks.parameter);
            if !has_params {
                let _: bool = out.zero_arg_inits.insert(owner.to_owned());
            }
            record_callable_params(member, src, owner, "init", Some(owner), out);
            if let Some(elem_ty) = array_literal_init_elem(member, src, owner) {
                drop(out.array_literal_elem.insert(owner.to_owned(), elem_ty));
            }
        } else if mk == ks.subscript_declaration {
            let mut ret_node = None;
            for_each_fielded_child(member, |fid, child| {
                if (fid == fs.return_type || fid == fs.name) && ks.is_type_kind(child.kind_id()) {
                    ret_node = Some(child);
                }
            });
            if let Some(ret_ty) = ret_node
                .and_then(|ty| canonical(ty, src, Some(owner)))
                .filter(|ty| !ty.is_empty() && ty != "Void")
            {
                let ret_entry = out
                    .method_returns
                    .entry((owner.to_owned(), "subscript".to_owned()))
                    .or_insert_with(|| Some(ret_ty.clone()));
                if ret_entry.as_deref() != Some(ret_ty.as_str()) {
                    *ret_entry = None;
                }
            }
        } else if mk == ks.enum_entry {
            record_enum_case_payloads(member, src, owner, out);
        } else {
            // Other type body member.
        }
    });
}

/// Records associated-value payload types of an `enum_entry` into `out.enum_cases`.
fn record_enum_case_payloads(node: AstNode<'_>, src: &str, owner: &str, out: &mut Members) {
    let ks = kinds();
    let fs = fields();
    let mut current: Option<String> = None;
    for_each_fielded_child(node, |fid, child| {
        if fid == fs.name && child.kind_id() == ks.simple_identifier {
            current = Some(child.text(src).trim_matches('`').to_owned());
        } else if fid == fs.data_contents {
            let Some(case_name) = current.clone() else {
                return;
            };
            let mut payloads = Vec::new();
            for_each_named_child(child, |part| {
                if ks.is_type_kind(part.kind_id()) {
                    let idx = payloads.len();
                    if let Some(ret_ty) = function_return_type(part, src, Some(owner)) {
                        drop(out.prop_fn_returns.insert(
                            (owner.to_owned(), format!("{case_name}~payload{idx}")),
                            ret_ty,
                        ));
                    }
                    if let Some(ty) = canonical(part, src, Some(owner)) {
                        payloads.push(ty);
                    }
                }
            });
            if !payloads.is_empty() {
                drop(
                    out.enum_cases
                        .insert((owner.to_owned(), case_name), payloads),
                );
            }
        } else {
            // Other child.
        }
    });
}

/// Records `(external_label, canonical_type, has_default)` parameters of a callable into `out`.
fn record_callable_params(
    node: AstNode<'_>,
    src: &str,
    owner: &str,
    callee: &str,
    self_type: Option<&str>,
    out: &mut Members,
) {
    let ks = kinds();
    let fs = fields();
    let generics = generic_constraints(node, src);
    let mut entries: Vec<(Option<String>, String, bool)> = Vec::new();
    for_each_fielded_child(node, |fid, child| {
        if fid == fs.default_value {
            if let Some(last) = entries.last_mut() {
                last.2 = true;
            }
            return;
        }
        if child.kind_id() != ks.parameter {
            return;
        }
        let (external, name_opt) = two_fields(child, fs.external_name, fs.name);
        let label = match external.map(|lbl| lbl.text(src)) {
            Some("_") => None,
            Some(lbl) => Some(lbl.trim_matches('`').to_owned()),
            None => name_opt
                .filter(|ident| ident.kind_id() == ks.simple_identifier)
                .map(|ident| ident.text(src).trim_matches('`'))
                .filter(|&lbl| lbl != "_")
                .map(str::to_owned),
        };
        let ty = parameter(child, src, self_type, &generics)
            .map_or_else(String::new, |(_, _, param_ty)| param_ty);
        entries.push((label, ty, false));
    });
    if !entries.is_empty() {
        out.callable_params
            .entry((owner.to_owned(), callee.to_owned()))
            .or_default()
            .push(entries);
    }
}

/// Returns the key of the type a `class_declaration` / `protocol_declaration` declares
/// (nested in `outer`) or extends (`extension Outer.Inner` extends `Outer~Inner`).
fn decl_key(
    node: AstNode<'_>,
    src: &str,
    outer: Option<&str>,
    resolver: &Resolver,
) -> Option<String> {
    let name_node = node.child_by_field_id(fields().name)?;
    if name_node.kind_id() == kinds().type_identifier {
        return Some(nested_key(outer, name_node.text(src)));
    }
    let full = canonical(name_node, src, None)?;
    let path = strip_generics(&full);
    Some(resolver.resolve(&path, outer))
}

/// Returns the declared name of a function declaration (identifier or operator).
fn function_name(node: AstNode<'_>, src: &str) -> Option<String> {
    node.child_by_field_id(fields().name)
        .map(|child| child.text(src).trim_matches('`').to_owned())
}

/// The enclosing type of a declaration.
#[derive(Debug, Clone)]
pub(crate) struct Owner {
    /// Simple name of the type (the extended type for extensions).
    pub name: String,
    /// Full canonical type of `self` when parameterized (e.g. `Array<Elem>` for `extension [Elem]`).
    pub self_type: Option<String>,
    /// Simple name of the first inherited type (the superclass of a class), if any.
    pub superclass: Option<String>,
    /// Whether the type is a test case (`XCTestCase` subclass).
    pub is_test: bool,
    /// Index of the type in [`hir::File::types`] (`None` for extensions).
    pub type_idx: Option<usize>,
    /// Generic parameter name to constraint type.
    pub generics: BTreeMap<String, String>,
    /// Access level of members declared without a modifier (capped for private types).
    pub member_visibility: Visibility,
    /// Whether the members cannot be overridden: those of a `final` class, a value type, or
    /// an extension (extension members are statically dispatched unless `@objc`, and a
    /// protocol extension method that is a requirement dispatches through the requirement).
    pub members_final: bool,
    /// Protocol implemented by a stdlib/SDK extension (`extension String: URLConvertible`), so
    /// its methods register as foreign protocol implementations even without a synthesized `TypeDecl`.
    pub implements: Option<String>,
}

impl Owner {
    /// Effective type substituted for `Self` in member signatures and bodies:
    /// `self_type` when constrained (`where Self == Concrete`) or parameterized, else `name`.
    pub(crate) fn effective_self_type(&self) -> &str {
        self.self_type.as_deref().unwrap_or(&self.name)
    }
}

/// One `name: Type = value` entry of a property declaration.
#[derive(Debug)]
pub(crate) struct PropertyEntry<'tree> {
    /// The bound name (`None` for destructuring patterns like `let (a, b) = ...`).
    pub name: Option<String>,
    /// The node holding the bound name or pattern.
    pub name_node: AstNode<'tree>,
    /// The canonical declared (or constructor-inferred) type.
    pub type_name: Option<String>,
    /// The type annotation node, if any.
    pub type_node: Option<AstNode<'tree>>,
    /// Whether the declared type annotation is optional (`T?`, `T!`, `Optional<T>`).
    pub is_optional: bool,
    /// The initializer expression, if any.
    pub value: Option<AstNode<'tree>>,
    /// The computed body (`computed_property`), if any.
    pub computed: Option<AstNode<'tree>>,
}

/// Splits a `property_declaration` into its `name: Type = value` entries.
pub(crate) fn property_entries<'tree>(
    node: AstNode<'tree>,
    src: &str,
    self_type: Option<&str>,
) -> Vec<PropertyEntry<'tree>> {
    let ks = kinds();
    let fs = fields();
    let mut out: Vec<PropertyEntry<'tree>> = Vec::new();
    for_each_fielded_child(node, |fid, child| {
        let ck = child.kind_id();
        if fid == fs.name {
            out.push(PropertyEntry {
                name: bound_name(child, src),
                name_node: child,
                type_name: None,
                type_node: None,
                is_optional: false,
                value: None,
                computed: None,
            });
        } else if ck == ks.type_annotation {
            if let Some(entry) = out.last_mut() {
                entry.type_name = canonical(child, src, self_type);
                entry.type_node = Some(child);
                entry.is_optional = is_optional_type(child, src);
            }
        } else if fid == fs.value {
            if let Some(entry) = out.last_mut() {
                entry.value = Some(child);
                if entry.type_name.is_none() {
                    entry.type_name = constructed_type(child, src, self_type);
                }
            }
        } else if fid == fs.computed_value || ck == ks.computed_property {
            if let Some(entry) = out.last_mut() {
                entry.computed = Some(child);
            }
        } else {
            // Other child.
        }
    });
    out
}

/// Returns the single name bound by a `pattern` (or `bound_identifier`) node.
fn bound_name(node: AstNode<'_>, src: &str) -> Option<String> {
    let ident = if node.kind_id() == kinds().simple_identifier {
        node
    } else {
        node.child_by_field_id(fields().bound_identifier)?
    };
    Some(ident.text(src).trim_matches('`').to_owned())
}

/// Returns the type constructed by an initializer expression like `Foo(...)` or
/// `Foo<Int>(...)`, if it is one.
pub(crate) fn constructed_type(
    node: AstNode<'_>,
    src: &str,
    self_type: Option<&str>,
) -> Option<String> {
    let ks = kinds();
    let fs = fields();
    let nk = node.kind_id();
    if nk == ks.constructor_expression {
        node.child_by_field_id(fs.constructed_type)
            .and_then(|ty| canonical(ty, src, self_type))
    } else if nk == ks.call_expression {
        let callee = first_named_child(node)?;
        if is_subscript(node) {
            return None;
        }
        let ck = callee.kind_id();
        let base = if ck == ks.simple_identifier {
            let name = callee.text(src);
            match (name, self_type) {
                ("Self", Some(owner)) => Some(owner.to_owned()),
                _ => starts_uppercase(name).then(|| name.to_owned()),
            }
        } else if ck == ks.navigation_expression {
            constructed_member_type(callee, src)
        } else if ks.is_type_kind(ck) {
            canonical(callee, src, self_type)
        } else {
            None
        }?;
        if !base.contains('<')
            && let Some(arg_ty) = single_unlabelled_constructed_arg(node, src, self_type)
        {
            return Some(format!("{base}<{arg_ty}>"));
        }
        Some(base)
    } else if nk == ks.comparison_expression {
        generic_constructor_comparison(node, src).map(|(_, full_ty, _)| full_ty)
    } else if nk == ks.try_expression || nk == ks.await_expression || nk == ks.unsafe_expression {
        node.child_by_field_id(fs.expr)
            .or_else(|| last_named_child(node))
            .and_then(|inner| constructed_type(inner, src, self_type))
    } else {
        None
    }
}

/// Recognizes a generic nested type constructor misparsed by Tree-sitter Swift as a chained
/// comparison (either `(Outer.Inner < Arg) > (args)` or `Outer.Inner < (Arg > (args))`),
/// returning `(type_path, canonical_type, args_node)`.
pub(crate) fn generic_constructor_comparison<'tree>(
    node: AstNode<'tree>,
    src: &str,
) -> Option<(String, String, AstNode<'tree>)> {
    let ks = kinds();
    let fs = fields();
    if node.kind_id() != ks.comparison_expression {
        return None;
    }
    let (Some(outer_lhs), Some(outer_rhs)) = two_fields(node, fs.lhs, fs.rhs) else {
        return None;
    };
    let outer_op = src
        .get(outer_lhs.end_byte()..outer_rhs.start_byte())?
        .trim();
    let (raw_base, type_arg_node, args_node) =
        if outer_op == ">" && outer_lhs.kind_id() == ks.comparison_expression {
            let (Some(inner_lhs), Some(inner_rhs)) = two_fields(outer_lhs, fs.lhs, fs.rhs) else {
                return None;
            };
            let inner_op = src
                .get(inner_lhs.end_byte()..inner_rhs.start_byte())?
                .trim();
            if inner_op != "<" {
                return None;
            }
            (inner_lhs, inner_rhs, outer_rhs)
        } else if outer_op == "<" && outer_rhs.kind_id() == ks.comparison_expression {
            let (Some(inner_lhs), Some(inner_rhs)) = two_fields(outer_rhs, fs.lhs, fs.rhs) else {
                return None;
            };
            let inner_op = src
                .get(inner_lhs.end_byte()..inner_rhs.start_byte())?
                .trim();
            if inner_op != ">" {
                return None;
            }
            (outer_lhs, inner_lhs, inner_rhs)
        } else {
            return None;
        };
    let ak = args_node.kind_id();
    if ak != ks.tuple_expression && ak != ks.parenthesized_expression {
        return None;
    }
    let mut base_node = raw_base;
    while {
        let bk = base_node.kind_id();
        bk == ks.try_expression || bk == ks.await_expression || bk == ks.unsafe_expression
    } {
        let Some(inner) = base_node
            .child_by_field_id(fs.expr)
            .or_else(|| last_named_child(base_node))
        else {
            break;
        };
        base_node = inner;
    }
    let base_path = base_node.text(src).trim();
    if !is_type_path(base_path) {
        return None;
    }
    let arg_text = type_arg_node.text(src).trim();
    if arg_text.is_empty() || !starts_uppercase(arg_text) {
        return None;
    }
    Some((
        base_path.to_owned(),
        format!("{base_path}<{arg_text}>"),
        args_node,
    ))
}

/// Recognizes a generic static member or nested constructor call misparsed by Tree-sitter
/// Swift as a chained comparison (`(Base < Arg) > (.member(args))` or
/// `Base < (Arg > (.member(args)))`), returning `(base_path, member_name, call_node)`.
pub(crate) fn generic_member_comparison<'tree>(
    node: AstNode<'tree>,
    src: &str,
) -> Option<(String, String, AstNode<'tree>)> {
    let ks = kinds();
    let fs = fields();
    if node.kind_id() != ks.comparison_expression {
        return None;
    }
    let (Some(outer_lhs), Some(outer_rhs)) = two_fields(node, fs.lhs, fs.rhs) else {
        return None;
    };
    let outer_op = src
        .get(outer_lhs.end_byte()..outer_rhs.start_byte())?
        .trim();
    let (raw_base, type_arg_node, call_node) =
        if outer_op == ">" && outer_lhs.kind_id() == ks.comparison_expression {
            let (Some(inner_lhs), Some(inner_rhs)) = two_fields(outer_lhs, fs.lhs, fs.rhs) else {
                return None;
            };
            let inner_op = src
                .get(inner_lhs.end_byte()..inner_rhs.start_byte())?
                .trim();
            if inner_op != "<" {
                return None;
            }
            (inner_lhs, inner_rhs, outer_rhs)
        } else if outer_op == "<" && outer_rhs.kind_id() == ks.comparison_expression {
            let (Some(inner_lhs), Some(inner_rhs)) = two_fields(outer_rhs, fs.lhs, fs.rhs) else {
                return None;
            };
            let inner_op = src
                .get(inner_lhs.end_byte()..inner_rhs.start_byte())?
                .trim();
            if inner_op != ">" {
                return None;
            }
            (outer_lhs, inner_lhs, inner_rhs)
        } else {
            return None;
        };
    if call_node.kind_id() != ks.call_expression {
        return None;
    }
    let callee = first_named_child(call_node)?;
    if callee.kind_id() != ks.prefix_expression || !callee.text(src).starts_with('.') {
        return None;
    }
    let member_node = callee.child_by_field_id(fs.target)?;
    let member_name = member_node.text(src).trim_matches('`');
    if member_name.is_empty() {
        return None;
    }
    let mut base_node = raw_base;
    while {
        let bk = base_node.kind_id();
        bk == ks.try_expression || bk == ks.await_expression || bk == ks.unsafe_expression
    } {
        let Some(inner) = base_node
            .child_by_field_id(fs.expr)
            .or_else(|| last_named_child(base_node))
        else {
            break;
        };
        base_node = inner;
    }
    let base_path = base_node.text(src).trim();
    if !is_type_path(base_path) {
        return None;
    }
    let arg_text = type_arg_node.text(src).trim();
    if arg_text.is_empty() || !starts_uppercase(arg_text) {
        return None;
    }
    Some((base_path.to_owned(), member_name.to_owned(), call_node))
}

/// For a single-unlabelled-argument constructor call like `Protected(MutableState())`, returns
/// the constructed type of its sole argument (`"MutableState"`) so generic wrapper fields
/// carry their inferred type argument (`"Protected<MutableState>"`).
fn single_unlabelled_constructed_arg(
    call: AstNode<'_>,
    src: &str,
    self_type: Option<&str>,
) -> Option<String> {
    let ks = kinds();
    let fs = fields();
    let suffix = find_named_child(call, |child| child.kind_id() == ks.call_suffix)?;
    let val_args = find_named_child(suffix, |child| child.kind_id() == ks.value_arguments)?;
    let mut only = None;
    let mut multiple = false;
    for_each_named_child(val_args, |child| {
        if child.kind_id() == ks.value_argument {
            if only.is_none() {
                only = Some(child);
            } else {
                multiple = true;
            }
        }
    });
    if multiple {
        return None;
    }
    let arg = only?;
    let (name_opt, val_opt) = two_fields(arg, fs.name, fs.value);
    if name_opt.is_some() {
        return None;
    }
    constructed_type(val_opt?, src, self_type)
}

/// Returns `Type` for `Module.Type(...)`-style or `Type.init(...)` callees.
fn constructed_member_type(callee: AstNode<'_>, src: &str) -> Option<String> {
    let target = callee.child_by_field_id(fields().target)?;
    let suffix = navigation_suffix_name(callee, src)?;
    let target_text = target.text(src);
    let cleaned = strip_generics(target_text);
    if !is_type_path(&cleaned) {
        return None;
    }
    if suffix == "init" {
        return Some(cleaned);
    }
    starts_uppercase(suffix).then(|| format!("{cleaned}.{suffix}"))
}

/// Returns the member name of a `navigation_expression` (`a.b` returns `b`).
pub(crate) fn navigation_suffix_name<'src>(node: AstNode<'_>, src: &'src str) -> Option<&'src str> {
    let fs = fields();
    let suffix = node.child_by_field_id(fs.suffix)?;
    let ident = suffix.child_by_field_id(fs.suffix)?;
    (ident.kind_id() == kinds().simple_identifier).then(|| ident.text(src))
}

/// Returns the numeric tuple-element index of a `navigation_expression` (`pair.0` -> `Some("0")`).
pub(crate) fn navigation_suffix_tuple_index<'src>(
    node: AstNode<'_>,
    src: &'src str,
) -> Option<&'src str> {
    let fs = fields();
    let suffix = node.child_by_field_id(fs.suffix)?;
    let ident = suffix.child_by_field_id(fs.suffix)?;
    (ident.kind_id() == kinds().integer_literal).then(|| ident.text(src))
}

/// Returns `true` if a `call_expression` is really a subscript (`a[0]`).
pub(crate) fn is_subscript(call: AstNode<'_>) -> bool {
    let ks = kinds();
    find_named_child(call, |child| child.kind_id() == ks.call_suffix)
        .and_then(first_named_child)
        .filter(|args| args.kind_id() == ks.value_arguments)
        .and_then(|args| args.child(0))
        .is_some_and(|open| open.kind_id() == ks.tok_lbracket)
}

/// Returns `true` if `raw` is a dotted path of type names (`Foo`, `Module.Foo.Bar`).
pub(crate) fn is_type_path(raw: &str) -> bool {
    !raw.is_empty()
        && raw.split('.').all(|seg| {
            starts_uppercase(seg)
                && seg
                    .chars()
                    .all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
        })
}

/// Stateful lowering of one Swift file.
#[derive(Debug)]
pub(crate) struct Lowerer<'src> {
    /// The source text.
    pub src: &'src str,
    /// The HIR being built.
    pub hir: hir::File,
    /// Members of the types declared in the file.
    pub members: Members,
    /// Resolves type references to nested type keys.
    pub resolver: Resolver,
    /// Conformances and fields declared in extensions, merged into same-file types at the end.
    pub ext_fields: Vec<(String, Field)>,
    /// Extended type keys and their declaration spans (for synthesizing stdlib/SDK extension decls).
    pub extended_types: BTreeMap<String, Span>,
}

impl<'src> Lowerer<'src> {
    /// Creates a lowerer for `src`.
    fn new(src: &'src str, members: Members, resolver: Resolver) -> Self {
        Self {
            src,
            hir: hir::File::default(),
            members,
            resolver,
            ext_fields: Vec::new(),
            extended_types: BTreeMap::new(),
        }
    }

    /// Merges extension conformances into same-file types, synthesizes extension types for
    /// extended non-collection stdlib/SDK types, records cross-file protocol conformances as
    /// [`TraitImpl`]s, and returns the HIR.
    fn finish(mut self) -> hir::File {
        let alias_targets: BTreeMap<String, Vec<String>> = {
            let mut map: BTreeMap<String, Vec<String>> = BTreeMap::new();
            for decl in &self.hir.types {
                if decl.kind == TypeKind::Alias
                    && let Some(target) = decl.alias_target.as_deref()
                {
                    let target_name = type_path(target).to_owned();
                    let list = map.entry(decl.name.clone()).or_default();
                    if !list.contains(&target_name) {
                        list.push(target_name);
                    }
                }
            }
            map
        };
        let mut expanded_fields: Vec<(String, Field)> = Vec::new();
        for (name, field) in mem::take(&mut self.ext_fields) {
            if let Some(targets) = alias_targets.get(&name)
                && !self
                    .hir
                    .types
                    .iter()
                    .any(|decl| decl.name == name && decl.kind != TypeKind::Alias)
            {
                for target in targets {
                    let _: &mut Span = self
                        .extended_types
                        .entry(target.clone())
                        .or_insert(field.span);
                    expanded_fields.push((target.clone(), field.clone()));
                }
            } else {
                expanded_fields.push((name, field));
            }
        }
        self.synthesize_extended_stdlib_types(&expanded_fields);
        for (name, field) in expanded_fields {
            if let Some(decl) = self
                .hir
                .types
                .iter_mut()
                .find(|decl| decl.name == name && decl.kind != TypeKind::Alias)
            {
                if !decl
                    .fields
                    .iter()
                    .any(|have| have.name == field.name && have.type_name == field.type_name)
                {
                    decl.fields.push(field);
                }
            } else if field.name.is_none() {
                self.hir
                    .trait_impls
                    .push(TraitImpl::new(name, field.type_name, field.span));
            } else {
                // Cross-file extension field on a workspace type (resolved via owner_type).
            }
        }
        self.propagate_protocol_extension_defaults();
        self.resolver.apply(&mut self.hir);
        self.hir
    }

    /// Propagates default-parameter counts and variadicity from same-file protocol extension
    /// methods onto matching protocol requirements (`Swift` forbids default values on protocol
    /// requirements, so authors place them in `extension Protocol` default implementations).
    fn propagate_protocol_extension_defaults(&mut self) {
        type ExtArityKey = (String, String, Vec<String>, Option<Vec<Option<String>>>);
        let mut ext_arities: BTreeMap<ExtArityKey, (bool, u32)> = BTreeMap::new();
        for callable in &self.hir.callables {
            if !callable.has_body || (callable.optional_params == 0 && !callable.is_variadic) {
                continue;
            }
            let Some(owner) = callable.owner_type.as_ref() else {
                continue;
            };
            let param_types: Vec<String> = callable
                .params
                .iter()
                .map(|param| param.type_name.clone())
                .collect();
            let key = (
                owner.clone(),
                callable.name.clone(),
                param_types,
                callable.param_labels.clone(),
            );
            let entry = ext_arities.entry(key).or_insert((false, 0));
            entry.0 |= callable.is_variadic;
            entry.1 = entry.1.max(callable.optional_params);
        }
        if ext_arities.is_empty() {
            return;
        }
        for callable in &mut self.hir.callables {
            if callable.has_body {
                continue;
            }
            let Some(owner) = callable.owner_type.as_ref() else {
                continue;
            };
            let param_types: Vec<String> = callable
                .params
                .iter()
                .map(|param| param.type_name.clone())
                .collect();
            let key = (
                owner.clone(),
                callable.name.clone(),
                param_types,
                callable.param_labels.clone(),
            );
            if let Some(&(is_var, opt)) = ext_arities.get(&key) {
                callable.is_variadic |= is_var;
                callable.optional_params = callable.optional_params.max(opt);
            }
        }
    }

    /// Synthesizes [`TypeDecl`]s for extended stdlib/SDK types that add named properties,
    /// adopt a mixin protocol, conform to a same-file protocol with methods, extend
    /// `StringProtocol`, or extend a nested stdlib type.
    fn synthesize_extended_stdlib_types(&mut self, expanded_fields: &[(String, Field)]) {
        let types_with_named_ext_fields: BTreeSet<&str> = expanded_fields
            .iter()
            .filter(|(_, field)| field.name.is_some())
            .map(|(name, _)| name.as_str())
            .collect();
        let types_with_ext_conformances: BTreeSet<&str> = expanded_fields
            .iter()
            .filter(|(_, field)| field.name.is_none())
            .map(|(name, _)| name.as_str())
            .collect();
        let types_with_callables: BTreeSet<String> = self
            .hir
            .callables
            .iter()
            .filter_map(|callable| callable.owner_type.clone())
            .collect();
        for (ext_name, ext_span) in mem::take(&mut self.extended_types) {
            let nested_stdlib = ext_name
                .split_once('~')
                .is_some_and(|(root, _)| stdlib::is_type(root));
            let mixin_conformance = types_with_ext_conformances.contains(ext_name.as_str())
                && !types_with_callables.contains(ext_name.as_str());
            if matches!(ext_name.as_str(), "StringProtocol" | "Error")
                || nested_stdlib
                || types_with_named_ext_fields.contains(ext_name.as_str())
                || mixin_conformance
            {
                self.synthesize_stdlib_type(ext_name, ext_span);
            }
        }
    }

    /// Synthesizes a [`TypeDecl`] for an extended stdlib or platform SDK type (including nested
    /// stdlib types such as `String~Encoding`), wiring `String` and `Substring` to
    /// `StringProtocol` when any of the three is extended.
    fn synthesize_stdlib_type(&mut self, ext_name: String, ext_span: Span) {
        let is_nested_stdlib = ext_name
            .split_once('~')
            .is_some_and(|(root, _)| stdlib::is_type(root));
        if (!is_nested_stdlib && !stdlib::is_type(&ext_name))
            || (stdlib::is_collection_type(&ext_name) && ext_name != "Optional")
            || (stdlib::is_stdlib_protocol(&ext_name)
                && !matches!(ext_name.as_str(), "StringProtocol" | "Error"))
        {
            return;
        }
        let kind = if matches!(ext_name.as_str(), "StringProtocol" | "Error") {
            TypeKind::Interface
        } else {
            TypeKind::Struct
        };
        let is_string_type = matches!(ext_name.as_str(), "String" | "Substring");
        let is_string_proto = ext_name == "StringProtocol";
        let exists = self
            .hir
            .types
            .iter()
            .any(|decl| decl.name == ext_name && decl.kind != TypeKind::Alias);
        if !exists {
            let is_pointer = matches!(ext_name.as_str(), "UnsafeMutablePointer" | "UnsafePointer");
            let type_params = if is_pointer {
                vec!["Pointee".to_owned()]
            } else {
                Vec::new()
            };
            let mut fields = vec![Field::new(None, format!("Swift~{ext_name}"), ext_span)];
            if is_pointer {
                fields.push(Field::new(
                    Some("pointee".to_owned()),
                    "Pointee".to_owned(),
                    ext_span,
                ));
            }
            if is_string_type {
                fields.push(Field::new(None, "StringProtocol".to_owned(), ext_span));
            }
            self.hir.types.push(TypeDecl::new(
                ext_name,
                kind,
                type_params,
                fields,
                Vec::new(),
                None,
                ext_span,
            ));
        }
        if is_string_proto {
            for concrete in ["String", "Substring"] {
                self.ensure_string_protocol_base(concrete, ext_span);
            }
        }
    }

    /// Ensures `concrete` (`"String"` or `"Substring"`) has a synthesized [`TypeDecl`] that
    /// embeds `StringProtocol` so `extension StringProtocol` methods resolve on it.
    fn ensure_string_protocol_base(&mut self, concrete: &str, ext_span: Span) {
        if let Some(decl) = self
            .hir
            .types
            .iter_mut()
            .find(|decl| decl.name == concrete && decl.kind != TypeKind::Alias)
        {
            let has_proto = decl
                .fields
                .iter()
                .any(|field| field.name.is_none() && field.type_name == "StringProtocol");
            if !has_proto {
                decl.fields
                    .push(Field::new(None, "StringProtocol".to_owned(), ext_span));
            }
            return;
        }
        self.hir.types.push(TypeDecl::new(
            concrete.to_owned(),
            TypeKind::Struct,
            Vec::new(),
            vec![
                Field::new(None, format!("Swift~{concrete}"), ext_span),
                Field::new(None, "StringProtocol".to_owned(), ext_span),
            ],
            Vec::new(),
            None,
            ext_span,
        ));
    }

    /// Lowers one declaration (top-level or a type member).
    fn decl(&mut self, node: AstNode<'_>, owner: Option<&Owner>) {
        let ks = kinds();
        let nk = node.kind_id();
        if nk == ks.import_declaration {
            self.import(node);
        } else if nk == ks.class_declaration {
            self.class_decl(node, owner);
        } else if nk == ks.protocol_declaration {
            self.protocol_decl(node, owner);
        } else if nk == ks.function_declaration {
            self.function(node, owner);
        } else if nk == ks.init_declaration {
            self.special_callable(node, owner, "init", CallableKind::Constructor);
        } else if nk == ks.deinit_declaration {
            self.special_callable(node, owner, "deinit", CallableKind::Method);
        } else if nk == ks.subscript_declaration {
            self.special_callable(node, owner, "subscript", CallableKind::Method);
        } else if nk == ks.property_declaration {
            self.property(node, owner);
        } else if nk == ks.typealias_declaration {
            self.typealias(node, owner);
        } else if nk == ks.enum_entry {
            self.enum_entry(node, owner);
        } else {
            // Other declaration.
        }
    }

    /// Lowers `import Foo`, `import Foo.Bar` and `import struct Foo.Bar`.
    fn import(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let Some(ident) = find_named_child(node, |child| child.kind_id() == ks.identifier) else {
            return;
        };
        let mut parts = Vec::new();
        for_each_named_child(ident, |part| parts.push(part.text(self.src)));
        let has_kind = any_fielded_child(node, |_fid, child| {
            ks.is_import_kind_keyword(child.kind_id())
        });
        let import = match (has_kind, parts.split_last()) {
            (true, Some((symbol, module))) if !module.is_empty() => Import::new(
                module.join("."),
                Some((*symbol).to_owned()),
                None,
                false,
                node.span(),
            ),
            // A Swift module import brings every public symbol of the module into scope.
            _ => Import::new(parts.join("."), None, None, true, node.span()),
        };
        self.hir.imports.push(import);
    }

    /// Lowers a struct, class, enum, actor or extension declaration.
    #[expect(
        clippy::too_many_lines,
        reason = "handles struct, class, enum, actor, and constrained extension declarations"
    )]
    fn class_decl(&mut self, node: AstNode<'_>, outer: Option<&Owner>) {
        let ks = kinds();
        let fs = fields();
        let outer_key = outer.map(|own| own.name.as_str());
        let Some(name) = decl_key(node, self.src, outer_key, &self.resolver) else {
            return;
        };
        let (decl_kind_opt, name_node_opt) = two_fields(node, fs.declaration_kind, fs.name);
        let keyword = decl_kind_opt.map_or("", |kw| kw.text(self.src));
        let mut generics = merged_generics(node, self.src, outer);
        if keyword == "extension"
            && let Some(base_generics) = self.members.type_generics.get(&name)
        {
            for (param, bound) in base_generics {
                let entry = generics.entry(param.clone()).or_default();
                if entry.is_empty() && !bound.is_empty() {
                    entry.clone_from(bound);
                }
            }
        }
        let supers = self.inheritance(node, &name);
        let superclass = supers
            .first()
            .map(|field| simple_name(&field.type_name).to_owned());
        let is_test = outer.is_some_and(|parent| parent.is_test)
            || supers
                .iter()
                .any(|field| simple_name(&field.type_name) == "XCTestCase");
        let kind = match keyword {
            "struct" => Some(TypeKind::Struct),
            "class" | "actor" => Some(TypeKind::Class),
            "enum" => Some(TypeKind::Enum),
            _ => None,
        };
        let node_span = node.span();
        let type_idx = kind.map(|type_kind| {
            let mut type_params = declared_type_params(node, self.src);
            for (param, bound) in &generics {
                if param.as_str() != "Self" && !param.contains('.') && !bound.is_empty() {
                    type_params.push(format!("{param}: {bound}"));
                }
            }
            self.hir.types.push(with_display(TypeDecl::new(
                name.clone(),
                type_kind,
                type_params,
                Vec::new(),
                Vec::new(),
                None,
                node_span,
            )));
            self.hir.types.len().saturating_sub(1)
        });
        if kind.is_none() {
            let _: &mut Span = self.extended_types.entry(name.clone()).or_insert(node_span);
        } else if let Some(parent) = outer
            && let Some(simple) = name.rsplit('~').next()
            && !simple.is_empty()
        {
            self.add_field(
                parent,
                Field::new(Some(simple.to_owned()), name.clone(), node_span),
            );
        } else {
            // Top-level type declaration.
        }
        let own_visibility = effective_visibility(
            declared_visibility(node, self.src),
            outer.map_or(Visibility::Module, |parent| parent.member_visibility),
        );
        // An extension's modifier is the default of its members; a type's members default to
        // `internal`, or to file scope when the type itself is file-private.
        let member_visibility = if kind.is_none() || own_visibility == Visibility::File {
            own_visibility
        } else {
            Visibility::Module
        };
        let members_final = !matches!(kind, Some(TypeKind::Class)) || is_final(node, self.src);
        let self_type = kind
            .is_none()
            .then(|| self_equality_constraint(node, self.src))
            .flatten()
            .map(|concrete| self.resolver.resolve(&concrete, outer_key))
            .or_else(|| {
                name_node_opt
                    .and_then(|name_node| canonical(name_node, self.src, None))
                    .filter(|full| full.contains('<'))
                    .map(|full| self.resolver.resolve(&full, outer_key))
            })
            .or_else(|| {
                if kind.is_some() {
                    return None;
                }
                let mut constrained = generics
                    .iter()
                    .filter(|(param, bound)| {
                        param.as_str() != "Self" && !param.contains('.') && !bound.is_empty()
                    })
                    .map(|(_, bound)| bound.as_str());
                match (constrained.next(), constrained.next()) {
                    (Some(bound), None)
                        if matches!(name.as_str(), "Optional" | "Swift.Optional") =>
                    {
                        Some(self.resolver.resolve(bound, outer_key))
                    }
                    (Some(bound), None) => Some(format!("{name}<{bound}>")),
                    _ => None,
                }
            });
        let implements = stdlib_extension_protocol(kind, &name, &supers);
        let owner = Owner {
            name,
            self_type,
            superclass,
            is_test,
            type_idx,
            generics,
            member_visibility,
            members_final,
            implements,
        };
        for field in supers {
            self.add_field(&owner, field);
        }
        let mut refs = Vec::new();
        if kind.is_some() {
            self.generic_refs(node, (&owner.name, &owner.generics), &mut refs);
        }
        for field in refs {
            self.add_field(&owner, field);
        }
        let Some(body) = node.child_by_field_id(fs.body) else {
            return;
        };
        let mut has_init = false;
        for_each_named_child(body, |member| {
            has_init |= member.kind_id() == ks.init_declaration;
            self.decl(member, Some(&owner));
        });
        if kind.is_some() && !has_init {
            // Structs get a memberwise initializer and classes a default one: `Foo(...)` is
            // valid even without an `init` declaration.
            self.add_field(
                &owner,
                Field::new(Some("init".to_owned()), "func()".to_owned(), node_span),
            );
        }
    }

    /// Lowers a protocol declaration as an interface whose inherited protocols are embedded.
    fn protocol_decl(&mut self, node: AstNode<'_>, outer: Option<&Owner>) {
        let ks = kinds();
        let fs = fields();
        let outer_key = outer.map(|own| own.name.as_str());
        let Some(name) = decl_key(node, self.src, outer_key, &self.resolver) else {
            return;
        };
        let mut fields = self.inheritance(node, &name);
        let body = node.child_by_field_id(fs.body);
        // Associated types act as the protocol's generic parameters.
        let mut generics = BTreeMap::new();
        let mut assoc_aliases: Vec<(String, String, Span)> = Vec::new();
        if let Some(body_node) = body {
            for_each_named_child(body_node, |member| {
                if member.kind_id() == ks.associatedtype_declaration
                    && let Some(assoc) = member.child_by_field_id(fs.name)
                {
                    let assoc_name = assoc.text(self.src);
                    let mut bound_opt = None;
                    for_each_fielded_child(member, |fid, child| {
                        if bound_opt.is_none()
                            && fid == fs.name
                            && child.id() != assoc.id()
                            && ks.is_type_kind(child.kind_id())
                        {
                            bound_opt = canonical(child, self.src, Some(&name));
                        }
                    });
                    let bound = bound_opt.unwrap_or_default();
                    if !bound.is_empty() {
                        assoc_aliases.push((
                            nested_key(Some(&name), assoc_name),
                            bound.clone(),
                            member.span(),
                        ));
                    }
                    drop(generics.insert(assoc_name.to_owned(), bound));
                }
            });
        }
        let scope = (name.as_str(), &generics);
        self.generic_refs(node, scope, &mut fields);
        if let Some(body_node) = body {
            for_each_named_child(body_node, |member| {
                let mk = member.kind_id();
                if mk == ks.protocol_property_declaration {
                    self.property_fields(member, scope, &mut fields);
                } else if mk == ks.associatedtype_declaration {
                    // Bounds and default (`associatedtype S: P = D`) follow the name.
                    let mut types = Vec::new();
                    for_each_fielded_child(member, |fid, child| {
                        if fid == fs.name && child.kind_id() != ks.type_identifier {
                            types.push(child);
                        }
                    });
                    self.ref_fields(
                        "<associatedtype>",
                        types.into_iter(),
                        scope,
                        member,
                        &mut fields,
                    );
                } else {
                    // Other member.
                }
            });
        }
        self.hir.types.push(with_display(TypeDecl::new(
            name.clone(),
            TypeKind::Interface,
            Vec::new(),
            fields,
            Vec::new(),
            None,
            node.span(),
        )));
        for (alias_key, alias_target, alias_span) in assoc_aliases {
            self.hir.types.push(with_display(TypeDecl::new(
                alias_key,
                TypeKind::Alias,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Some(alias_target),
                alias_span,
            )));
        }
        let owner = Owner {
            name,
            self_type: None,
            superclass: None,
            is_test: false,
            type_idx: Some(self.hir.types.len().saturating_sub(1)),
            generics,
            member_visibility: effective_visibility(
                declared_visibility(node, self.src),
                outer.map_or(Visibility::Module, |parent| parent.member_visibility),
            ),
            members_final: false,
            implements: None,
        };
        if let Some(body_node) = body {
            for_each_named_child(body_node, |member| self.requirement(member, &owner));
        }
    }

    /// Lowers a protocol method or property requirement as a bodyless callable: calls bound
    /// to it dispatch to the conforming types' implementations.
    fn requirement(&mut self, node: AstNode<'_>, owner: &Owner) {
        let ks = kinds();
        let nk = node.kind_id();
        let pushed = if nk == ks.protocol_function_declaration {
            let Some(name) = function_name(node, self.src) else {
                return;
            };
            let generics = merged_generics(node, self.src, Some(owner));
            let is_init = name == "init";
            let kind = if is_init {
                CallableKind::Constructor
            } else {
                CallableKind::Method
            };
            let returns = if is_init {
                vec![owner.name.clone()]
            } else {
                node.child_by_field_id(fields().return_type)
                    .and_then(|ty| canonical(ty, self.src, Some(&owner.name)))
                    .map(|ty| substitute_in(&ty, &generics))
                    .into_iter()
                    .collect()
            };
            let idx = self.callable_with_params(node, name, kind, Some(owner), &generics, returns);
            vec![idx]
        } else if nk == ks.init_declaration {
            let generics = merged_generics(node, self.src, Some(owner));
            let returns = vec![owner.name.clone()];
            let idx = self.callable_with_params(
                node,
                "init".to_owned(),
                CallableKind::Constructor,
                Some(owner),
                &generics,
                returns,
            );
            vec![idx]
        } else if nk == ks.protocol_property_declaration {
            property_entries(node, self.src, Some(&owner.name))
                .into_iter()
                .filter_map(|entry| {
                    let prop_name = entry.name?;
                    let returns = entry
                        .type_name
                        .map(|ty| substitute_in(&ty, &owner.generics))
                        .into_iter()
                        .collect();
                    let idx = self.push_callable(
                        node,
                        prop_name,
                        CallableKind::Method,
                        Some(owner),
                        (Vec::new(), returns),
                        None,
                    );
                    self.update_callable(idx, |callable| {
                        callable
                            .with_property(true)
                            .with_param_labels(vec![Some("<property>".to_owned())])
                    });
                    Some(idx)
                })
                .collect()
        } else {
            Vec::new()
        };
        for idx in pushed {
            self.update_callable(idx, |callable| callable.with_body(false));
        }
    }

    /// Replaces the callable at `idx` with `update(callable)`.
    fn update_callable(&mut self, idx: usize, update: impl FnOnce(Callable) -> Callable) {
        if let Some(slot) = self.hir.callables.get_mut(idx) {
            let callable = mem::replace(
                slot,
                Callable::new(
                    String::new(),
                    CallableKind::Function,
                    None,
                    Vec::new(),
                    Vec::new(),
                    Vec::new(),
                    Span::new(0, 0, 0, 0),
                ),
            );
            *slot = update(callable);
        }
    }

    /// Returns the inherited types / conformances of a type declaration as embedded fields.
    fn inheritance(&self, node: AstNode<'_>, self_name: &str) -> Vec<Field> {
        let ks = kinds();
        let fs = fields();
        let mut out = Vec::new();
        for_each_named_child(node, |spec| {
            if spec.kind_id() == ks.inheritance_specifier
                && let Some(target) = spec.child_by_field_id(fs.inherits_from)
                && let Some(ty) = canonical(target, self.src, Some(self_name))
            {
                out.push(Field::new(None, ty, spec.span()));
            }
        });
        out
    }

    /// Appends fields for the types named by generic bounds and `where` clauses
    /// (`<E: RopeElement>`, `where Self: P`) and by the generic arguments of inherited
    /// types (`: Base<Item>`).
    fn generic_refs(
        &self,
        node: AstNode<'_>,
        scope: (&str, &BTreeMap<String, String>),
        out: &mut Vec<Field>,
    ) {
        let ks = kinds();
        let fs = fields();
        for_each_named_child(node, |child| {
            let ck = child.kind_id();
            if ck == ks.type_parameters {
                let mut bounds = Vec::new();
                for_each_named_child(child, |param| {
                    if param.kind_id() == ks.type_parameter
                        && let Some(bound) = param.child_by_field_id(fs.name)
                    {
                        bounds.push(bound);
                    }
                });
                self.ref_fields("<bound>", bounds.into_iter(), scope, child, out);
            } else if ck == ks.type_constraints {
                let mut bounds = Vec::new();
                for_each_named_child(child, |group| {
                    for_each_named_child(group, |constraint| {
                        if constraint.kind_id() == ks.inheritance_constraint
                            && let Some(bound) = constraint.child_by_field_id(fs.name)
                        {
                            bounds.push(bound);
                        }
                    });
                });
                self.ref_fields("<bound>", bounds.into_iter(), scope, child, out);
            } else if ck == ks.inheritance_specifier {
                let mut args = Vec::new();
                if let Some(inherits) = child.child_by_field_id(fs.inherits_from) {
                    for_each_named_child(inherits, |part| {
                        if part.kind_id() == ks.type_arguments {
                            for_each_named_child(part, |arg| args.push(arg));
                        }
                    });
                }
                self.ref_fields("<inherits>", args.into_iter(), scope, child, out);
            } else {
                // Other child.
            }
        });
    }

    /// Appends one field labelled `label` per type path referenced by `nodes`, skipping
    /// generic parameters. The label is not an identifier, so member lookups never see it.
    fn ref_fields<'tree>(
        &self,
        label: &str,
        nodes: impl Iterator<Item = AstNode<'tree>>,
        (self_type, generics): (&str, &BTreeMap<String, String>),
        at: AstNode<'_>,
        out: &mut Vec<Field>,
    ) {
        let mut paths = Vec::new();
        for ty in nodes {
            referenced(ty, self.src, Some(self_type), &mut paths);
        }
        if paths.is_empty() {
            return;
        }
        let at_span = at.span();
        for path in paths {
            if path != self_type && !names_generic(&path, generics) {
                out.push(Field::new(Some(label.to_owned()), path, at_span));
            }
        }
    }

    /// Adds `field` to the owner's type (or records it for extension merging).
    fn add_field(&mut self, owner: &Owner, field: Field) {
        match owner.type_idx.and_then(|idx| self.hir.types.get_mut(idx)) {
            Some(decl) => decl.fields.push(field),
            None => self.ext_fields.push((owner.name.clone(), field)),
        }
    }

    /// Appends the fields of a (protocol) property declaration to `out`.
    fn property_fields(
        &self,
        node: AstNode<'_>,
        (owner, generics): (&str, &BTreeMap<String, String>),
        out: &mut Vec<Field>,
    ) {
        for entry in property_entries(node, self.src, Some(owner)) {
            let Some(prop_name) = entry.name else {
                continue;
            };
            self.typed_fields(
                (&prop_name, Some(owner), generics),
                entry.type_name.map(|ty| substitute_in(&ty, generics)),
                entry.type_node,
                node,
                out,
            );
        }
    }

    /// Pushes a named field for `type_name` plus one per extra type referenced by `type_node`.
    fn typed_fields(
        &self,
        (name, self_type, generics): (&str, Option<&str>, &BTreeMap<String, String>),
        type_name: Option<String>,
        type_node: Option<AstNode<'_>>,
        at: AstNode<'_>,
        out: &mut Vec<Field>,
    ) {
        let primary = type_name.as_deref().map(type_path).map(str::to_owned);
        let at_span = at.span();
        if let Some(ty) = type_name {
            out.push(Field::new(Some(name.to_owned()), ty, at_span));
        }
        let mut extra = Vec::new();
        if let Some(ty_node) = type_node {
            referenced(ty_node, self.src, self_type, &mut extra);
        }
        for ty in extra {
            if primary.as_deref() != Some(ty.as_str()) && !names_generic(&ty, generics) {
                out.push(Field::new(Some(name.to_owned()), ty, at_span));
            }
        }
    }

    /// Lowers a stored or computed property (a field of the owner, or a global).
    fn property(&mut self, node: AstNode<'_>, owner: Option<&Owner>) {
        let self_type = owner.map(Owner::effective_self_type);
        for entry in property_entries(node, self.src, self_type) {
            let Some(prop_name) = entry.name.as_deref() else {
                continue;
            };
            let type_name = entry.type_name.as_ref().map(|ty| {
                // Preserve unconstrained owner type parameters (`Value` on `struct Box<Value>`)
                // on fields so the resolver can instantiate `Box<Concrete>.value -> Concrete`.
                if let Some(own) = owner
                    && own.generics.get(ty.as_str()).is_some_and(String::is_empty)
                    && own
                        .type_idx
                        .and_then(|idx| self.hir.types.get(idx))
                        .is_some_and(|decl| decl.type_params.iter().any(|tp| tp == ty))
                {
                    ty.clone()
                } else {
                    substitute_generic(ty, owner)
                }
            });
            if let Some(own) = owner {
                let mut fields = Vec::new();
                self.typed_fields(
                    (prop_name, self_type, &own.generics),
                    type_name.clone(),
                    entry.type_node,
                    node,
                    &mut fields,
                );
                for field in fields {
                    self.add_field(own, field);
                }
            } else if entry.computed.is_none() {
                self.global_binding(prop_name, &entry, type_name.clone());
            } else {
                // A computed global behaves like a function.
            }
            if let Some(computed) = entry.computed {
                let returns = type_name.into_iter().collect();
                let callable = self.push_callable(
                    node,
                    prop_name.to_owned(),
                    CallableKind::Method,
                    owner,
                    (Vec::new(), returns),
                    None,
                );
                if let Some(pushed) = self.hir.callables.pop() {
                    self.hir.callables.push(
                        pushed
                            .with_property(true)
                            .with_param_labels(vec![Some("<property>".to_owned())]),
                    );
                }
                let setter_ty = self
                    .hir
                    .callables
                    .get(callable)
                    .and_then(|decl| decl.return_types.first())
                    .cloned();
                let mut body = Body::new(self, callable, owner);
                if let Some(ty) = setter_ty {
                    body.bind_param("newValue", &ty, entry.is_optional, computed, computed);
                    body.bind_param("oldValue", &ty, entry.is_optional, computed, computed);
                }
                body.walk(computed);
            }
        }
    }

    /// Records a global `let` / `var` as a file-level binding.
    fn global_binding(&mut self, name: &str, entry: &PropertyEntry<'_>, type_name: Option<String>) {
        let source = match type_name {
            Some(ty) => BindingSource::ExplicitType { type_name: ty },
            None => match entry
                .value
                .and_then(|value| self.global_value_source(value))
            {
                Some(source) => source,
                None => return,
            },
        };
        let name_span = entry.name_node.span();
        self.hir.bindings.push(Binding::new(
            name.to_owned(),
            source,
            None,
            name_span,
            name_span,
        ));
    }

    /// Types a global initializer that is not a constructor call.
    fn global_value_source(&self, value: AstNode<'_>) -> Option<BindingSource> {
        let ks = kinds();
        let vk = value.kind_id();
        if vk == ks.lambda_literal {
            Some(BindingSource::FunctionValue {
                target: "<closure>".to_owned(),
            })
        } else if vk == ks.call_expression && !is_subscript(value) {
            let callee = first_named_child(value)?;
            let rendered = callee.text(self.src);
            is_plain_path(rendered).then(|| BindingSource::CallReturn {
                expr: format!("{rendered}()"),
                return_index: 0,
            })
        } else if vk == ks.try_expression || vk == ks.await_expression || vk == ks.unsafe_expression
        {
            value
                .child_by_field_id(fields().expr)
                .or_else(|| last_named_child(value))
                .and_then(|inner| self.global_value_source(inner))
        } else {
            None
        }
    }

    /// Pushes a callable with its `(params, returns)` signature and, when every parameter
    /// was lowered, its call [`Shape`]; returns its index.
    fn push_callable(
        &mut self,
        node: AstNode<'_>,
        name: String,
        kind: CallableKind,
        owner: Option<&Owner>,
        (params, returns): (Vec<Param>, Vec<String>),
        shape: Option<Shape>,
    ) -> usize {
        let visibility = effective_visibility(
            declared_visibility(node, self.src),
            owner.map_or(Visibility::Module, |own| own.member_visibility),
        );
        let is_static = owner.is_some() && is_static(node, self.src);
        let is_test = owner.is_some_and(|own| own.is_test) || has_test_attribute(node, self.src);
        let callable_kind = match (kind, owner) {
            (CallableKind::Method, None) => CallableKind::Function,
            (other, _) => other,
        };
        let type_params = generic_constraints(node, self.src)
            .into_keys()
            .filter(|param| param != "Self" && !param.contains('.'))
            .collect();
        let implements = (callable_kind == CallableKind::Method)
            .then(|| owner.and_then(|own| own.implements.clone()))
            .flatten();
        self.hir.callables.push(
            Callable::new(
                name,
                callable_kind,
                owner.map(|own| own.name.clone()),
                type_params,
                params,
                returns,
                node.span(),
            )
            .with_test(is_test)
            .with_visibility(visibility)
            .with_static(is_static)
            .with_implements(implements)
            .with_final(
                is_final(node, self.src)
                    || owner.is_some_and(|own| own.members_final) && !is_objc(node, self.src),
            ),
        );
        if let Some(Shape {
            labels,
            is_variadic,
            optional,
        }) = shape
            && let Some(pushed) = self.hir.callables.pop()
        {
            let mut updated = pushed.with_arity(is_variadic, optional);
            if let Some(param_labels) = labels {
                updated = updated.with_param_labels(param_labels);
            }
            self.hir.callables.push(updated);
        }
        self.hir.callables.len().saturating_sub(1)
    }

    /// Lowers a `func` declaration.
    fn function(&mut self, node: AstNode<'_>, owner: Option<&Owner>) {
        if let Some(name) = function_name(node, self.src) {
            self.named_function(node, owner, name);
        }
    }

    /// Lowers a `func` declaration as a callable called `name` (nested functions are named
    /// after their enclosing callable: `outer.inner`).
    pub(crate) fn named_function(
        &mut self,
        node: AstNode<'_>,
        owner: Option<&Owner>,
        name: String,
    ) {
        let ks = kinds();
        let fs = fields();
        let generics = merged_generics(node, self.src, owner);
        let self_type = owner.map(Owner::effective_self_type);
        let mut last_ret = None;
        for_each_fielded_child(node, |fid, child| {
            if fid == fs.name && ks.is_type_kind(child.kind_id()) {
                last_ret = Some(child);
            }
        });
        // Keep owner type parameters intact on type declarations (`Element` on `Heap<Element>`)
        // so the core can instantiate them from generic receiver arguments (`Heap<Task>.pop()`).
        let return_generics = if owner.is_some_and(|own| own.type_idx.is_some()) {
            generic_constraints(node, self.src)
        } else {
            generics.clone()
        };
        let returns = last_ret
            .and_then(|ty| canonical(ty, self.src, self_type))
            .map(|ty| substitute_in(&ty, &return_generics))
            .into_iter()
            .collect();
        let _: usize =
            self.callable_with_params(node, name, CallableKind::Method, owner, &generics, returns);
    }

    /// Lowers `init`, `deinit` and `subscript` declarations.
    fn special_callable(
        &mut self,
        node: AstNode<'_>,
        owner: Option<&Owner>,
        name: &str,
        kind: CallableKind,
    ) {
        let ks = kinds();
        let fs = fields();
        let generics = merged_generics(node, self.src, owner);
        let returns = match kind {
            CallableKind::Constructor => owner.map(|own| own.name.clone()).into_iter().collect(),
            CallableKind::Method if name == "subscript" => {
                // Keep owner type parameters intact (`Element` on `SafeArray<Element>`) so the
                // core's `subscript_return_type` can instantiate them from the receiver's args.
                let own_generics = generic_constraints(node, self.src);
                let self_type = owner.map(|own| own.name.as_str());
                let mut last_ret = None;
                for_each_fielded_child(node, |fid, child| {
                    if (fid == fs.return_type || fid == fs.name) && ks.is_type_kind(child.kind_id())
                    {
                        last_ret = Some(child);
                    }
                });
                last_ret
                    .and_then(|ty| canonical(ty, self.src, self_type))
                    .map(|ty| substitute_in(&ty, &own_generics))
                    .into_iter()
                    .collect()
            }
            CallableKind::Function | CallableKind::Method | CallableKind::Macro => Vec::new(),
        };
        let _: usize =
            self.callable_with_params(node, name.to_owned(), kind, owner, &generics, returns);
    }

    /// Pushes a callable with its parameters, binds the parameters and lowers the body.
    #[expect(
        clippy::too_many_lines,
        reason = "lowers parameters, named tuple return types, default values, and body in one pass"
    )]
    fn callable_with_params(
        &mut self,
        node: AstNode<'_>,
        name: String,
        kind: CallableKind,
        owner: Option<&Owner>,
        generics: &BTreeMap<String, String>,
        mut returns: Vec<String>,
    ) -> usize {
        let ks = kinds();
        let fs = fields();
        let self_type = owner.map(Owner::effective_self_type);
        let mut param_nodes = Vec::new();
        let mut return_ty_node = None;
        let mut block = None;
        let mut computed_block = None;
        for_each_fielded_child(node, |fid, child| {
            let ck = child.kind_id();
            if child.is_named() && ck == ks.parameter {
                param_nodes.push(child);
            }
            if (fid == fs.return_type || fid == fs.name) && ks.is_type_kind(ck) {
                return_ty_node = Some(child);
            }
            if fid == fs.body && block.is_none() {
                block = Some(child);
            }
            if child.is_named() && ck == ks.computed_property && computed_block.is_none() {
                computed_block = Some(child);
            }
        });
        let params: Vec<(AstNode<'_>, String, String)> = param_nodes
            .iter()
            .filter_map(|&param| parameter(param, self.src, self_type, generics))
            .collect();
        let non_overridable = kind == CallableKind::Constructor
            || owner.is_none()
            || owner.is_some_and(|own| own.members_final);
        let hir_params = params
            .iter()
            .map(|(_, param_name, ty)| {
                let param_ty = if non_overridable {
                    self.members
                        .fn_alias_type(ty, self_type)
                        .map_or_else(|| ty.clone(), str::to_owned)
                } else {
                    ty.clone()
                };
                Param::new(Some(param_name.clone()), param_ty)
            })
            .collect();
        let unlabelled_default = name == "subscript" || is_operator_name(&name);
        let shape = (params.len() == param_nodes.len())
            .then(|| call_shape(node, &param_nodes, unlabelled_default, self.src));
        let return_tuple = return_ty_node
            .and_then(|ty| tuple_element_types(ty, self.src, self_type))
            .map(|elems| {
                elems
                    .into_iter()
                    .map(|elem| elem.map(|ty| substitute_in(&ty, generics)))
                    .collect()
            });
        if returns.is_empty()
            && let Some(fields) =
                return_ty_node.and_then(|ty| named_tuple_fields(ty, self.src, self_type))
        {
            let tuple_span = node.span();
            let tuple_name = format!(
                "{}~{name}#{}~Tuple",
                self_type.unwrap_or("Global"),
                tuple_span.start_line
            );
            let hir_fields = fields
                .into_iter()
                .map(|(label, field_ty)| {
                    Field::new(Some(label), substitute_in(&field_ty, generics), tuple_span)
                })
                .collect();
            self.hir.types.push(TypeDecl::new(
                tuple_name.clone(),
                TypeKind::Struct,
                Vec::new(),
                hir_fields,
                Vec::new(),
                None,
                tuple_span,
            ));
            returns.push(tuple_name);
        }
        let callable = self.push_callable(node, name, kind, owner, (hir_params, returns), shape);
        let src = self.src;
        let mut body = Body::new(self, callable, owner);
        body.set_generics(generics);
        if let Some(tuple_tys) = return_tuple {
            body.set_return_tuple(tuple_tys);
        }
        for (param_node, param_name, ty) in params {
            let param_ty_node =
                find_last_named_child(param_node, |child| ks.is_type_kind(child.kind_id()));
            let is_opt = param_ty_node.is_some_and(|ty_node| is_optional_type(ty_node, src));
            body.bind_param(&param_name, &ty, is_opt, param_node, node);
            if let Some(ret_ty) = param_ty_node
                .and_then(|ty_node| function_return_type(ty_node, src, self_type))
                .map(|ret| substitute_in(&ret, generics))
            {
                body.bind_fn_return(&param_name, ret_ty);
            }
        }
        let mut last_param_ty: Option<String> = None;
        for_each_fielded_child(node, |fid, child| {
            if child.kind_id() == ks.parameter {
                last_param_ty =
                    parameter(child, src, self_type, generics).map(|(_, _, param_ty)| param_ty);
            } else if fid == fs.default_value {
                if let Some(ty) = last_param_ty
                    .as_deref()
                    .filter(|ty| !ty.is_empty() && !ty.starts_with('<'))
                {
                    body.expect(child, ty);
                }
                body.walk(child);
            } else {
                // Other children are handled above or as the body below.
            }
        });
        if let Some(stmts) = block.or(computed_block) {
            body.walk(stmts);
        }
        callable
    }

    /// Lowers a `typealias` as an alias type.
    fn typealias(&mut self, node: AstNode<'_>, owner: Option<&Owner>) {
        let fs = fields();
        let mut name_node_opt = None;
        let mut target_node = None;
        for_each_fielded_child(node, |fid, child| {
            if fid == fs.name {
                if name_node_opt.is_none() {
                    name_node_opt = Some(child);
                } else if target_node.is_none() {
                    target_node = Some(child);
                } else {
                    // Additional name child.
                }
            }
        });
        let Some(name_node) = name_node_opt else {
            return;
        };
        let self_type = owner.map(|own| own.name.as_str());
        let generics = merged_generics(node, self.src, owner);
        let target = target_node
            .and_then(|target| canonical(target, self.src, self_type))
            .map(|raw| substitute_path_head(&raw, &generics));
        let key = nested_key(self_type, name_node.text(self.src));
        // Types the target mentions besides its head (`Box<Item>`, `(Event) -> Void`).
        let mut fields = Vec::new();
        let scope = (self_type.unwrap_or(key.as_str()), &generics);
        self.generic_refs(node, scope, &mut fields);
        let head = target.as_deref().map(type_path);
        let mut parts = Vec::new();
        self.ref_fields("<alias>", target_node.into_iter(), scope, node, &mut parts);
        fields.extend(
            parts
                .into_iter()
                .filter(|field| Some(field.type_name.as_str()) != head),
        );
        let mut kind = TypeKind::Alias;
        if target.is_none()
            && let Some(elems) =
                target_node.and_then(|tn| tuple_element_types(tn, self.src, self_type))
        {
            let alias_span = node.span();
            let mut added_any = false;
            for (idx, elem_opt) in elems.into_iter().enumerate() {
                if let Some(elem_ty) = elem_opt {
                    let sub = substitute_in(&elem_ty, &generics);
                    if !sub.is_empty() && !sub.starts_with('<') {
                        fields.push(Field::new(Some(idx.to_string()), sub, alias_span));
                        added_any = true;
                    }
                }
            }
            if let Some(named) =
                target_node.and_then(|tn| named_tuple_fields(tn, self.src, self_type))
            {
                for (label, elem_ty) in named {
                    let sub = substitute_in(&elem_ty, &generics);
                    if !sub.is_empty() && !sub.starts_with('<') {
                        fields.push(Field::new(Some(label), sub, alias_span));
                        added_any = true;
                    }
                }
            }
            if added_any {
                kind = TypeKind::Struct;
            }
        }
        self.hir.types.push(with_display(TypeDecl::new(
            key,
            kind,
            Vec::new(),
            fields,
            Vec::new(),
            target,
            node.span(),
        )));
    }

    /// Lowers an enum `case` as fields of the enum: payload cases record `"func()"` plus their
    /// payload types so `Kind.case(...)` is not treated as a callable, while payload-less cases
    /// have the enum's own type so chained calls (`CallbackQueue.mainAsync.execute { ... }`) type
    /// the receiver.
    fn enum_entry(&mut self, node: AstNode<'_>, owner: Option<&Owner>) {
        let ks = kinds();
        let fs = fields();
        let Some(own) = owner else {
            return;
        };
        let mut children = Vec::new();
        for_each_fielded_child(node, |fid, child| children.push((fid, child)));
        let mut current: Option<String> = None;
        for (idx, &(fid, child)) in children.iter().enumerate() {
            if fid == fs.name && child.kind_id() == ks.simple_identifier {
                let case_name = child.text(self.src).to_owned();
                let has_payload = children
                    .get(idx.saturating_add(1)..)
                    .into_iter()
                    .flatten()
                    .take_while(|&&(next_fid, next_child)| {
                        !(next_fid == fs.name && next_child.kind_id() == ks.simple_identifier)
                    })
                    .any(|&(next_fid, _)| next_fid == fs.data_contents);
                let case_ty = if has_payload {
                    "func()".to_owned()
                } else {
                    own.name.clone()
                };
                self.add_field(
                    own,
                    Field::new(Some(case_name.clone()), case_ty, child.span()),
                );
                current = Some(case_name);
            } else if fid == fs.data_contents {
                let Some(case_name) = current.clone() else {
                    continue;
                };
                let mut fields = Vec::new();
                let mut payload_idx = 0_usize;
                for_each_named_child(child, |ty| {
                    if !ks.is_type_kind(ty.kind_id()) {
                        return;
                    }
                    let canon = canonical(ty, self.src, Some(&own.name));
                    if let Some(payload_ty) = canon.as_deref() {
                        let substituted = substitute_in(payload_ty, &own.generics);
                        if !substituted.starts_with('<') {
                            fields.push(Field::new(
                                Some(format!("{case_name}~payload{payload_idx}")),
                                substituted,
                                ty.span(),
                            ));
                        }
                    }
                    self.typed_fields(
                        (&case_name, Some(&own.name), &own.generics),
                        canon,
                        Some(ty),
                        child,
                        &mut fields,
                    );
                    payload_idx = payload_idx.saturating_add(1);
                });
                for field_decl in fields {
                    self.add_field(own, field_decl);
                }
            } else {
                // Other child.
            }
        }
    }
}

/// Returns the single non-stdlib protocol adopted by an extension of a stdlib/SDK type.
fn stdlib_extension_protocol(
    kind: Option<TypeKind>,
    name: &str,
    supers: &[Field],
) -> Option<String> {
    if kind.is_some() || !stdlib::is_type(name) {
        return None;
    }
    let mut non_stdlib = supers
        .iter()
        .filter(|field| field.name.is_none() && !stdlib::is_type(type_path(&field.type_name)));
    match (non_stdlib.next(), non_stdlib.next()) {
        (Some(only), None) => Some(type_path(&only.type_name).to_owned()),
        _ => None,
    }
}

/// Returns `true` if `raw` is a plain dotted identifier path (`a.b.c`).
fn is_plain_path(raw: &str) -> bool {
    !raw.is_empty()
        && raw
            .split('.')
            .all(|seg| !seg.is_empty() && seg.chars().all(|ch| ch.is_alphanumeric() || ch == '_'))
}

/// How call sites bind to a callable's parameters.
#[derive(Debug)]
struct Shape {
    /// External label of each parameter (`None` for `_`), or `None` for an `async` protocol
    /// requirement (which both sync and async implementations may satisfy in Swift).
    labels: Option<Vec<Option<String>>>,
    /// Whether a parameter is variadic (`T...`).
    is_variadic: bool,
    /// Number of parameters with a default value.
    optional: u32,
}

/// Returns the element type if `init_decl` is an `ExpressibleByArrayLiteral` initializer
/// (`init(arrayLiteral elements: Elem...)`).
fn array_literal_init_elem(init_decl: AstNode<'_>, src: &str, owner: &str) -> Option<String> {
    let ks = kinds();
    let fs = fields();
    let mut only = None;
    let mut multiple = false;
    for_each_named_child(init_decl, |child| {
        if child.kind_id() == ks.parameter {
            if only.is_none() {
                only = Some(child);
            } else {
                multiple = true;
            }
        }
    });
    if multiple {
        return None;
    }
    let param = only?;
    let (ext_opt, name_opt) = two_fields(param, fs.external_name, fs.name);
    let external = ext_opt
        .or(name_opt)
        .map(|ident| ident.text(src).trim_matches('`'));
    if external != Some("arrayLiteral") {
        return None;
    }
    let generics = generic_constraints(init_decl, src);
    let (_, _, elem_ty) = parameter(param, src, Some(owner), &generics)?;
    (!elem_ty.is_empty() && !elem_ty.starts_with('<')).then_some(elem_ty)
}

/// Returns the call shape of a callable declaration whose parameters are `params`.
fn call_shape(node: AstNode<'_>, params: &[AstNode<'_>], is_subscript: bool, src: &str) -> Shape {
    let ks = kinds();
    let fs = fields();
    let mut labels: Vec<Option<String>> = params
        .iter()
        .map(|&param| {
            let (external, name_opt) = two_fields(param, fs.external_name, fs.name);
            match external.map(|label| label.text(src)) {
                Some("_") => None,
                Some(label) => Some(label.trim_matches('`').to_owned()),
                // Subscript parameters are unlabelled unless given an explicit label.
                None if is_subscript => None,
                None => name_opt
                    .filter(|ident| ident.kind_id() == ks.simple_identifier)
                    .map(|ident| ident.text(src).trim_matches('`'))
                    .filter(|&label| label != "_")
                    .map(str::to_owned),
            }
        })
        .collect();
    let is_operator = node.kind_id() != ks.init_declaration
        && !is_subscript
        && function_name(node, src).is_some_and(|name| {
            name.bytes()
                .next()
                .is_some_and(|byte| !byte.is_ascii_alphabetic() && byte != b'_')
        });
    let param_labels = if is_async(node) {
        if node.kind_id() == ks.protocol_function_declaration {
            // In Swift (SE-0296), a synchronous method can satisfy an `async` protocol
            // requirement, whereas an `async` method cannot satisfy a sync requirement.
            // Leaving `async` protocol requirements wildcarded while tagging concrete `async`
            // implementations with `<async>` models this asymmetric rule.
            None
        } else {
            labels.push(Some("<async>".to_owned()));
            Some(labels)
        }
    } else {
        if !is_subscript && !is_operator {
            labels.push(Some("<sync>".to_owned()));
        }
        Some(labels)
    };
    let is_variadic = params.iter().any(|&param| {
        any_fielded_child(param, |_fid, child| {
            !child.is_named() && child.kind_id() == ks.tok_ellipsis
        })
    });
    let mut defaults = 0_usize;
    for_each_fielded_child(node, |fid, _child| {
        if fid == fs.default_value {
            defaults = defaults.saturating_add(1);
        }
    });
    Shape {
        labels: param_labels,
        is_variadic,
        optional: u32::try_from(defaults).unwrap_or(u32::MAX),
    }
}

/// Returns `true` if a callable declaration carries the `async` effect keyword.
fn is_async(node: AstNode<'_>) -> bool {
    let async_tok = kinds().tok_async;
    any_fielded_child(node, |_fid, child| {
        !child.is_named() && child.kind_id() == async_tok
    })
}

/// Returns the access level a declaration's modifier states, if any (`private(set)` only
/// restricts the setter and states none).
fn declared_visibility(node: AstNode<'_>, src: &str) -> Option<Visibility> {
    let ks = kinds();
    let mut found = None;
    for_each_named_child(node, |child| {
        if found.is_some() || child.kind_id() != ks.modifiers {
            return;
        }
        for_each_named_child(child, |modifier| {
            if found.is_some() || modifier.kind_id() != ks.visibility_modifier {
                return;
            }
            found = match modifier.text(src) {
                "private" | "fileprivate" => Some(Visibility::File),
                "internal" => Some(Visibility::Module),
                "package" | "public" | "open" => Some(Visibility::Public),
                _ => None,
            };
        });
    });
    found
}

/// Combines a declared access level with the default of the enclosing scope: nothing in a
/// file-private scope is visible outside the file.
fn effective_visibility(declared: Option<Visibility>, scope_default: Visibility) -> Visibility {
    if scope_default == Visibility::File {
        Visibility::File
    } else {
        declared.unwrap_or(scope_default)
    }
}

/// Returns `true` if a member declaration is `static` or `class`.
fn is_static(node: AstNode<'_>, src: &str) -> bool {
    let ks = kinds();
    let modifier = any_named_child(node, |child| {
        child.kind_id() == ks.modifiers
            && any_named_child(child, |mod_node| {
                mod_node.kind_id() == ks.property_modifier
                    && matches!(mod_node.text(src), "static" | "class")
            })
    });
    modifier
        || any_fielded_child(node, |_fid, child| {
            !child.is_named() && child.kind_id() == ks.tok_class
        })
}

/// Whether a declaration is marked `final` (it cannot be overridden).
fn is_final(node: AstNode<'_>, src: &str) -> bool {
    let ks = kinds();
    any_named_child(node, |child| {
        child.kind_id() == ks.modifiers
            && any_named_child(child, |modifier| {
                modifier.kind_id() == ks.inheritance_modifier && modifier.text(src) == "final"
            })
    })
}

/// Whether a declaration is `@objc` or `dynamic` (dispatched through the runtime, so it may
/// be overridden even from an extension).
fn is_objc(node: AstNode<'_>, src: &str) -> bool {
    let ks = kinds();
    any_named_child(node, |child| {
        child.kind_id() == ks.modifiers
            && any_named_child(child, |modifier| {
                let raw = modifier.text(src);
                matches!(raw, "@objc" | "dynamic") || raw.starts_with("@objc(")
            })
    })
}

/// Gives a nested type key (`Outer~Inner`) its Swift spelling for output.
fn with_display(decl: TypeDecl) -> TypeDecl {
    if decl.name.contains('~') {
        let display = decl.name.replace('~', ".");
        decl.with_display_name(display)
    } else {
        decl
    }
}

/// Returns `true` if a declaration carries a swift-testing `@Test` attribute.
fn has_test_attribute(node: AstNode<'_>, src: &str) -> bool {
    let ks = kinds();
    any_named_child(node, |child| {
        child.kind_id() == ks.modifiers
            && any_named_child(child, |modifier| {
                modifier.kind_id() == ks.attribute && modifier.text(src).starts_with("@Test")
            })
    })
}

/// Lowers one `parameter` into `(node, internal name, canonical type)`.
pub(crate) fn parameter<'tree>(
    node: AstNode<'tree>,
    src: &str,
    self_type: Option<&str>,
    generics: &BTreeMap<String, String>,
) -> Option<(AstNode<'tree>, String, String)> {
    let ks = kinds();
    let fs = fields();
    let mut name = None;
    let mut ty = None;
    for_each_fielded_child(node, |fid, child| {
        if fid != fs.name && fid != fs.type_ {
            return;
        }
        let ck = child.kind_id();
        if ck == ks.simple_identifier {
            name = Some(child.text(src).to_owned());
        } else if ks.is_type_kind(ck) {
            // A type with no canonical form (a tuple) keeps its source text: it types nothing,
            // but the parameter still counts towards the call shape.
            ty = canonical(child, src, self_type).or_else(|| Some(child.text(src).to_owned()));
        } else {
            // Attributes and modifiers carry no type information.
        }
    });
    if matches!(ty.as_deref(), Some("__owned" | "__shared"))
        && let Some(recovered) = recover_ownership_param_type(node, src, self_type)
    {
        ty = Some(recovered);
    }
    let substituted = substitute_in(&ty?, generics);
    Some((node, name?, substituted))
}

/// Recovers the real parameter type when `tree-sitter-swift` parses legacy Swift ownership
/// modifiers (`__owned T`, `__shared T`) as the parameter's `type` and puts `T` in a trailing
/// child or adjacent `ERROR` sibling.
fn recover_ownership_param_type(
    param: AstNode<'_>,
    src: &str,
    self_type: Option<&str>,
) -> Option<String> {
    let ks = kinds();
    let fs = fields();
    let mut after_modifier = false;
    let mut recovered = None;
    for_each_fielded_child(param, |fid, child| {
        if recovered.is_some() {
            return;
        }
        if fid == fs.type_ && matches!(child.text(src).trim(), "__owned" | "__shared") {
            after_modifier = true;
            return;
        }
        if after_modifier {
            recovered = extract_error_type(child, src, self_type);
        }
    });
    if recovered.is_some() {
        return recovered;
    }
    if let Some(sib) = param.next_named_sibling()
        && (sib.is_error() || ks.is_type_kind(sib.kind_id()))
        && let Some(found) = extract_error_type(sib, src, self_type)
    {
        return Some(found);
    }
    None
}

/// Extracts a canonical type from a type node or `ERROR` node following `__owned` / `__shared`.
fn extract_error_type(node: AstNode<'_>, src: &str, self_type: Option<&str>) -> Option<String> {
    let ks = kinds();
    let nk = node.kind_id();
    if ks.is_type_kind(nk) {
        return canonical(node, src, self_type);
    }
    if nk == ks.simple_identifier || nk == ks.type_identifier {
        let raw = node.text(src).trim();
        if !raw.is_empty() && !matches!(raw, "some" | "any" | "__owned" | "__shared") {
            return Some(raw.to_owned());
        }
        return None;
    }
    if node.is_error() {
        let mut found = None;
        for_each_named_child(node, |child| {
            if found.is_none() {
                found = extract_error_type(child, src, self_type);
            }
        });
        if found.is_some() {
            return found;
        }
        let raw = node.text(src).trim();
        let stripped = raw
            .strip_prefix("some ")
            .or_else(|| raw.strip_prefix("any "))
            .unwrap_or(raw)
            .trim()
            .trim_end_matches([',', ')', '?', '!']);
        if !stripped.is_empty() && starts_uppercase(stripped) {
            return Some(stripped.to_owned());
        }
    }
    None
}

/// Returns `true` if `name` is a Swift operator (`-`, `==`, `<`, `|>`, ...) rather than an
/// identifier. Operator parameters in Swift never carry external argument labels.
fn is_operator_name(name: &str) -> bool {
    !name.is_empty()
        && !name
            .chars()
            .next()
            .is_some_and(|ch| ch.is_ascii_alphabetic() || ch == '_')
}

/// Extracts the bare generic type parameter names declared directly on `node` in source order
/// (`struct Pair<First: Hashable, Second>` -> `["First", "Second"]`).
fn declared_type_params(node: AstNode<'_>, src: &str) -> Vec<String> {
    let ks = kinds();
    let mut out = Vec::new();
    for_each_named_child(node, |child| {
        if child.kind_id() != ks.type_parameters {
            return;
        }
        for_each_named_child(child, |param| {
            if param.kind_id() == ks.type_parameter
                && let Some(ident) =
                    find_named_child(param, |part| part.kind_id() == ks.type_identifier)
            {
                out.push(ident.text(src).to_owned());
            }
        });
    });
    out
}

/// Returns the concrete type `T` from a `where Self == T` same-type constraint on an extension.
fn self_equality_constraint(node: AstNode<'_>, src: &str) -> Option<String> {
    let ks = kinds();
    let mut found = None;
    for_each_named_child(node, |child| {
        if found.is_some() || child.kind_id() != ks.type_constraints {
            return;
        }
        for_each_named_child(child, |group| {
            if found.is_some() {
                return;
            }
            for_each_named_child(group, |constraint| {
                if found.is_some() || constraint.kind_id() != ks.equality_constraint {
                    return;
                }
                let mut lhs = None;
                let mut rhs = None;
                for_each_named_child(constraint, |part| {
                    let pk = part.kind_id();
                    if ks.is_type_kind(pk)
                        || pk == ks.identifier
                        || pk == ks.type_identifier
                        || pk == ks.simple_identifier
                    {
                        if lhs.is_none() {
                            lhs = Some(part);
                        } else if rhs.is_none() {
                            rhs = Some(part);
                        } else {
                            // Extra part.
                        }
                    }
                });
                if let (Some(lhs_node), Some(rhs_node)) = (lhs, rhs)
                    && lhs_node.text(src).trim() == "Self"
                {
                    found = canonical(rhs_node, src, None);
                }
            });
        });
    });
    found
}

/// Extracts generic parameter bounds declared directly on `node` (`<T: Foo>`, `where T: Foo`).
pub(crate) fn generic_constraints(node: AstNode<'_>, src: &str) -> BTreeMap<String, String> {
    let ks = kinds();
    let fs = fields();
    let mut out = BTreeMap::new();
    for_each_named_child(node, |child| {
        let ck = child.kind_id();
        if ck == ks.type_parameters {
            for_each_named_child(child, |param| {
                if param.kind_id() != ks.type_parameter {
                    return;
                }
                let Some(ident) =
                    find_named_child(param, |part| part.kind_id() == ks.type_identifier)
                else {
                    return;
                };
                let constraint = param
                    .child_by_field_id(fs.name)
                    .and_then(|ty| canonical(ty, src, None))
                    .unwrap_or_default();
                drop(out.insert(ident.text(src).to_owned(), constraint));
            });
        } else if ck == ks.type_constraints {
            for_each_named_child(child, |group| {
                for_each_named_child(group, |constraint| {
                    let csk = constraint.kind_id();
                    let (constrained_key, bound) = if csk == ks.inheritance_constraint {
                        let (Some(constrained), Some(bound_node)) =
                            two_fields(constraint, fs.constrained_type, fs.name)
                        else {
                            return;
                        };
                        let Some(bound) = canonical(bound_node, src, None) else {
                            return;
                        };
                        (constrained.text(src).trim().to_owned(), bound)
                    } else if csk == ks.equality_constraint {
                        let mut lhs = None;
                        let mut rhs = None;
                        for_each_named_child(constraint, |part| {
                            let pk = part.kind_id();
                            if ks.is_type_kind(pk)
                                || pk == ks.identifier
                                || pk == ks.type_identifier
                                || pk == ks.simple_identifier
                            {
                                if lhs.is_none() {
                                    lhs = Some(part);
                                } else if rhs.is_none() {
                                    rhs = Some(part);
                                } else {
                                    // Extra part.
                                }
                            }
                        });
                        let (Some(lhs_node), Some(rhs_node)) = (lhs, rhs) else {
                            return;
                        };
                        let Some(bound) = canonical(rhs_node, src, None) else {
                            return;
                        };
                        (lhs_node.text(src).trim().to_owned(), bound)
                    } else {
                        return;
                    };
                    if !constrained_key.is_empty() {
                        let slot = out.entry(constrained_key).or_default();
                        if slot.is_empty() {
                            *slot = bound;
                        }
                    }
                });
            });
        } else {
            // Other child.
        }
    });
    out
}

/// Returns the generic constraints visible inside `node` (its own plus the owner's).
fn merged_generics(
    node: AstNode<'_>,
    src: &str,
    owner: Option<&Owner>,
) -> BTreeMap<String, String> {
    let mut generics = owner.map_or_else(BTreeMap::new, |own| own.generics.clone());
    generics.extend(generic_constraints(node, src));
    generics
}

/// Returns `true` if the type path `path` starts with a generic parameter of `generics`.
fn names_generic(path: &str, generics: &BTreeMap<String, String>) -> bool {
    generics.contains_key(path.split('.').next().unwrap_or(path))
}

/// Replaces a bare generic parameter type with its constraint.
pub(crate) fn substitute_in(ty: &str, generics: &BTreeMap<String, String>) -> String {
    if let Some(bound) = generics.get(ty) {
        return if bound.is_empty() {
            "<generic>".to_owned()
        } else {
            bound.clone()
        };
    }
    if generics.is_empty() || !ty.contains('<') {
        return ty.to_owned();
    }
    let Some((head, rest)) = ty.split_once('<') else {
        return ty.to_owned();
    };
    let Some(inner) = rest.strip_suffix('>') else {
        return ty.to_owned();
    };
    let mut parts = Vec::new();
    let mut start = 0_usize;
    let mut depth = 0_u32;
    let mut changed = false;
    for (idx, ch) in inner.char_indices() {
        match ch {
            '<' | '(' | '[' => depth = depth.saturating_add(1),
            '>' | ')' | ']' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                let seg = inner.get(start..idx).unwrap_or_default().trim();
                let sub = substitute_in_constrained(seg, generics);
                if sub != seg {
                    changed = true;
                }
                parts.push(sub);
                start = idx.saturating_add(1);
            }
            _ => {}
        }
    }
    let tail = inner.get(start..).unwrap_or_default().trim();
    if !tail.is_empty() {
        let sub = substitute_in_constrained(tail, generics);
        if sub != tail {
            changed = true;
        }
        parts.push(sub);
    }
    if changed {
        format!("{head}<{}>", parts.join(", "))
    } else {
        ty.to_owned()
    }
}

/// Replaces constrained generic parameters (`bound != ""`) inside a generic type argument,
/// leaving unconstrained type parameters intact so generic instantiation still sees them.
fn substitute_in_constrained(ty: &str, generics: &BTreeMap<String, String>) -> String {
    if let Some(bound) = generics.get(ty) {
        if !bound.is_empty() {
            return bound.clone();
        }
        return ty.to_owned();
    }
    if ty.contains('<') {
        substitute_in(ty, generics)
    } else {
        ty.to_owned()
    }
}

/// Replaces the leading generic parameter segment of a dotted associated-type path
/// (`Element.Summary` -> `RopeElement.Summary`) with its constraint when known.
fn substitute_path_head(ty: &str, generics: &BTreeMap<String, String>) -> String {
    if let Some((head, tail)) = ty.split_once('.')
        && let Some(bound) = generics.get(head)
        && !bound.is_empty()
    {
        return format!("{bound}.{tail}");
    }
    ty.to_owned()
}

/// [`substitute_in`] with the owner's generics.
fn substitute_generic(ty: &str, owner: Option<&Owner>) -> String {
    owner.map_or_else(|| ty.to_owned(), |own| substitute_in(ty, &own.generics))
}
