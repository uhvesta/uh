//! Lowers Rust function bodies: call sites, macro invocations and local bindings.
//!
//! Receiver expressions are normalized into the dotted chains the core resolver walks
//! (`self.attrs.display`, `Attrs.new()`, `items#elem`). Methods that do not change the
//! receiver type (`clone`, `iter`, `as_ref`) are dropped from chains, `?`/`unwrap` peel
//! `Option`/`Result`, and element access (`for`, `first()`, iterator closures) goes
//! through the synthetic `#elem` fields and bindings emitted by the item lowering.

use alloc::collections::{BTreeMap, BTreeSet};
use core::mem;
use core::num::NonZeroU16;

use uhdiff_hir::hir::{self, Binding, BindingSource, CallSite, TypeKind, lambda_result_binding};
use uhdiff_hir::parse::treesitter::Span;

use crate::ast::{
    AstNode, TreeCursor, field_ids, for_each_named_child, for_each_named_child_cursor, kinds,
    parse_with, three_fields, two_fields,
};
use crate::context::{
    FileCtx, PathRoot, collect_use_tree_entries, extract_attr_string_value, is_c_abi_foreign_mod,
    is_constant_name, is_primitive, is_type_like, path_segments,
};
use crate::extract::{
    ELEM, ERR, KEY, Lowerer, MAX_TUPLE_ELEMS, Scope, TUPLE_WRAPPER_SLOT, Ty, is_map_type,
    is_std_root, local_binding_name, pattern_ident, prelude_module,
};
use crate::fn_type_return;
use crate::std_returns;
use crate::std_sigs;

#[path = "infer.rs"]
pub(crate) mod infer;

/// A normalized receiver chain.
#[derive(Debug, Clone)]
struct Chain {
    /// Dotted chain text for the core resolver.
    text: String,
    /// `true` if the value is an `Option`/`Result` of `text` (e.g. `v.first()`).
    optional: bool,
    /// Qualifier type name when `optional` is `true` and the wrapper is not `Option`
    /// (e.g. `"LockResult"` for `Mutex::lock()`).
    opt_type: Option<&'static str>,
    /// The call whose peeled return value `text` names (`foo()?` -> `foo()`).
    call_base: Option<String>,
    /// For an iterator, slice or `Option` adapter call (`v.iter()`, `o.take()`), the chain
    /// whose elements it yields: the call itself is typed by the core, its elements here.
    elem_of: Option<Box<Self>>,
    /// `true` for `.enumerate()`, whose elements are `(usize, elem)`.
    enumerated: bool,
    /// `true` for slice-yielding adapters (`.windows()`, `.chunks()`, etc.) whose elements
    /// are slices over `elem_of`'s elements rather than individual elements.
    slice_adapter: bool,
}

impl Chain {
    /// A chain for a plain (non-optional) value.
    const fn value(text: String) -> Self {
        Self {
            text,
            optional: false,
            opt_type: None,
            call_base: None,
            elem_of: None,
            enumerated: false,
            slice_adapter: false,
        }
    }

    /// A chain for an `Option`/`Result` wrapping `text`.
    const fn optional(text: String) -> Self {
        Self {
            text,
            optional: true,
            opt_type: None,
            call_base: None,
            elem_of: None,
            enumerated: false,
            slice_adapter: false,
        }
    }

    /// A chain for a specific fallible wrapper type (e.g. `"LockResult"`) wrapping `text`.
    const fn optional_typed(text: String, opt_type: &'static str) -> Self {
        Self {
            text,
            optional: true,
            opt_type: Some(opt_type),
            call_base: None,
            elem_of: None,
            enumerated: false,
            slice_adapter: false,
        }
    }
}

/// Predicate methods that always return `bool` even when the receiver expression is opaque.
fn is_fallible_bool_predicate(method: &str) -> bool {
    matches!(
        method,
        "is_ok" | "is_err" | "is_some" | "is_none" | "is_file" | "is_dir" | "is_symlink"
    )
}

/// Methods that return the receiver type (or a reference to it).
fn is_identity_method(name: &str) -> bool {
    matches!(
        name,
        "clone"
            | "as_ref"
            | "as_mut"
            | "as_deref"
            | "as_deref_mut"
            | "borrow"
            | "borrow_mut"
            | "to_owned"
    )
}

/// Methods returning another value (an iterator, slice, `Vec` or `Option`) over the same
/// elements as the receiver.
fn is_elem_adapter_method(name: &str) -> bool {
    matches!(
        name,
        "iter"
            | "iter_mut"
            | "into_iter"
            | "iter_elements"
            | "cloned"
            | "copied"
            | "filter"
            | "flatten"
            | "chain"
            | "cycle"
            | "fuse"
            | "step_by"
            | "rev"
            | "skip"
            | "take"
            | "peekable"
            | "collect"
            | "values"
            | "values_mut"
            | "into_values"
            | "to_vec"
            | "as_slice"
            | "drain"
    )
}

/// Methods that unwrap an `Option`/`Result`.
fn is_unwrap_method(name: &str) -> bool {
    matches!(
        name,
        "unwrap" | "expect" | "unwrap_or" | "unwrap_or_else" | "unwrap_or_default"
    )
}

/// Methods returning an `Option` of one element of the receiver.
fn is_elem_method(name: &str) -> bool {
    matches!(
        name,
        "first"
            | "last"
            | "front"
            | "back"
            | "front_mut"
            | "back_mut"
            | "get"
            | "get_mut"
            | "first_mut"
            | "last_mut"
            | "next"
            | "next_back"
            | "pop"
            | "pop_front"
            | "pop_back"
            | "pop_first"
            | "pop_last"
            | "remove"
            | "swap_remove"
            | "shift_remove"
            | "find"
            | "peek"
            | "nth"
            | "max"
            | "min"
            | "max_by_key"
            | "min_by_key"
            | "max_by"
            | "min_by"
    )
}

/// Free functions of the std prelude (all from `core::mem`).
fn is_prelude_fn(name: &str) -> bool {
    matches!(
        name,
        "drop" | "size_of" | "size_of_val" | "align_of" | "align_of_val"
    )
}

/// Slice and iterator methods whose closure compares two elements of the receiver.
fn is_comparator_method(name: &str) -> bool {
    matches!(
        name,
        "sort_by" | "sort_unstable_by" | "max_by" | "min_by" | "dedup_by" | "is_sorted_by"
    )
}

/// Collects the names a pattern binds (`mut string`, `(a, Some(b))`), skipping the paths
/// of tuple-struct and struct patterns and `_`.
fn pattern_binders(pat: AstNode<'_>, src: &str, out: &mut Vec<String>) {
    let ks = kinds();
    if pat.kind_id() == ks.identifier {
        let text = pat.text(src);
        if text != "_" && !is_type_like(text) {
            out.push(text.to_owned());
        }
        return;
    }
    let path_start = pat
        .child_by_field_id(field_ids().type_kw)
        .map(AstNode::start_byte);
    for_each_named_child(pat, |child| {
        let kind = child.kind_id();
        if path_start != Some(child.start_byte())
            && kind != ks.field_identifier
            && kind != ks.scoped_identifier
        {
            pattern_binders(child, src, out);
        }
    });
}

/// Iterator/`Option`/`Result` combinators whose closure receives one element of the receiver.
fn closure_param_index(name: &str) -> Option<usize> {
    match name {
        "map"
        | "try_map"
        | "into_map"
        | "into_try_map"
        | "filter"
        | "try_filter"
        | "any"
        | "all"
        | "for_each"
        | "filter_map"
        | "try_filter_map"
        | "flat_map"
        | "try_flat_map"
        | "find"
        | "position"
        | "and_then"
        | "map_or"
        | "map_or_else"
        | "is_some_and"
        | "is_none_or"
        | "is_ok_and"
        | "take_while"
        | "skip_while"
        | "inspect"
        | "max_by_key"
        | "min_by_key"
        | "sort_by_key"
        | "sort_unstable_by_key"
        | "retain"
        | "retain_mut"
        | "find_map"
        | "partition"
        | "partition_point"
        | "binary_search_by"
        | "binary_search_by_key"
        | "rfind"
        | "rposition"
        | "try_find"
        | "map_while"
        | "then_some"
        | "try_for_each"
        | "dedup_by_key"
        | "reduce" => Some(0),
        _ if is_comparator_method(name) => Some(0),
        "fold" | "try_fold" | "rfold" | "try_rfold" | "scan" => Some(1),
        _ => None,
    }
}

/// `Result` combinators whose closure receives the error (`E`) payload.
fn is_err_combinator(name: &str) -> bool {
    matches!(
        name,
        "map_err" | "or_else" | "inspect_err" | "is_err_and" | "unwrap_or_else"
    )
}

/// Lowers the calls a `macro_rules!` transcriber (`=> { .. }`) spells as calls of the
/// macro's callable `callable_idx`. The transcriber is re-parsed as a function body of the
/// same layout: `$crate` reads as `crate`, `$x` as the identifier `_x`. Calls built from a
/// metavariable (`$this.f()`, `$ty::new()`) depend on the invocation and are dropped, and
/// transcribers with repetitions (`$( .. )*`) or that do not parse are skipped.
pub(crate) fn lower_transcriber(
    low: &mut Lowerer<'_>,
    callable_idx: usize,
    body: AstNode<'_>,
    def_span: Span,
) {
    let text = body.text(low.src).replace("$crate", "crate ");
    if text.contains("$(") || text.len() < 2 {
        return;
    }
    let metavars = metavariables(&text);
    let mut mangled = text.replace('$', "_");
    mangled.replace_range(..1, "{");
    let last = mangled.len().saturating_sub(1);
    mangled.replace_range(last.., "}");
    let prefix = "fn __m() ";
    let synthetic = format!("{prefix}{mangled}");
    let Ok(synth_start) = u32::try_from(prefix.len()) else {
        return;
    };
    let span = body.span();
    let remap = Remap {
        synth_start,
        synth_len: 0,
        file_start: span.start_byte,
        file_end: span.end_byte,
        line: span.start_line,
        multiline: true,
    };
    let first_call = low.hir.calls.len();
    let Ok(walked) = parse_with(&synthetic, |parsed| {
        let root = AstNode::new(parsed.root_node());
        if root.has_error() {
            return false;
        }
        let Some(block) = root
            .named_child(0)
            .and_then(|item| item.child_by_field_id(field_ids().body))
        else {
            return false;
        };
        let empty_scope = Scope::default();
        let mut walker = BodyWalker {
            low: &mut *low,
            src: &synthetic,
            remap: Some(remap),
            macro_depth: 2,
            callable_idx,
            scope: &empty_scope,
            body_span: def_span,
            temp_count: 0,
            shared_locals: BTreeMap::new(),
            ref_locals: BTreeSet::new(),
            val_locals: BTreeSet::new(),
            pattern_names: BTreeSet::new(),
            shadows: Vec::new(),
            local_uses: Vec::new(),
            local_keys: BTreeSet::new(),
            local_extern_c: Vec::new(),
            default_field_targets: BTreeMap::new(),
            conversion_targets: BTreeMap::new(),
            return_err_types: Vec::new(),
            closure_returns: BTreeMap::new(),
            pattern_undo: Vec::new(),
            ref_undo: Vec::new(),
            shared_undo: Vec::new(),
            infer: infer::State::new(),
        };
        walker.walk(block, def_span);
        true
    }) else {
        return;
    };
    if !walked {
        return;
    }
    let mut idx = first_call;
    while idx < low.hir.calls.len() {
        if low.hir.calls.get(idx).is_some_and(|call| {
            mentions_metavar(&call.callee, &metavars)
                || call
                    .qualifier
                    .as_deref()
                    .is_some_and(|qual| mentions_metavar(qual, &metavars))
        }) {
            drop(low.hir.calls.remove(idx));
        } else {
            idx = idx.saturating_add(1);
        }
    }
}

/// Returns the metavariable names (`$this` -> `this`) a transcriber uses.
fn metavariables(text: &str) -> BTreeSet<String> {
    text.split('$')
        .skip(1)
        .map(|rest| {
            rest.chars()
                .take_while(|ch| ch.is_alphanumeric() || *ch == '_')
                .collect::<String>()
        })
        .filter(|name| !name.is_empty())
        .collect()
}

/// Returns `true` if `text` contains a mangled metavariable (`_this`) as an identifier.
fn mentions_metavar(text: &str, metavars: &BTreeSet<String>) -> bool {
    text.split(|ch: char| !(ch.is_alphanumeric() || ch == '_'))
        .any(|word| {
            word.strip_prefix('_')
                .is_some_and(|name| metavars.contains(name))
        })
}

/// Walks one function body.
#[derive(Debug)]
pub(crate) struct BodyWalker<'low, 'src, 'text, 'scope> {
    /// Shared lowering state.
    low: &'low mut Lowerer<'src>,
    /// Text the walked nodes come from (the file, or a re-parsed macro body).
    src: &'text str,
    /// For a re-parsed macro body, how its byte offsets map back into the file.
    remap: Option<Remap>,
    /// Nesting depth of macro-argument reparsing (capped at 2 to prevent infinite recursion).
    macro_depth: u8,
    /// Index of the enclosing callable.
    callable_idx: usize,
    /// Type context of the enclosing item (immutable throughout a body walk).
    scope: &'scope Scope,
    /// Span of the whole function body (scope of synthetic temporaries).
    body_span: Span,
    /// Counter for synthetic temporary binding names.
    temp_count: u32,
    /// Locals holding an `Rc`/`Arc` (whose `.clone()` clones the pointer, not the
    /// pointee), mapped to the qualifier of the pointer type.
    shared_locals: BTreeMap<String, &'static str>,
    /// Parameters and locals whose declared or bound value is a reference (`&T`/`&mut T`),
    /// so `*x` peels the reference rather than an underlying `Deref` wrapper.
    ref_locals: BTreeSet<String>,
    /// Locals known to hold an owned value (`let a: V = ...`, `let a = V { ... }`, `let a = V(...)`)
    /// rather than a reference, used to set `receiver_is_ref = Some(false)` on operators.
    val_locals: BTreeSet<String>,
    /// Every name a pattern walked so far binds (`let m = ..`, `|m|`, `Some(m) =>`),
    /// untyped ones included: a name that may be a local value, whatever its scope.
    pattern_names: BTreeSet<String>,
    /// Untyped closure parameters (`|mut string, c|`) with the closure bodies they shadow
    /// same-named items in.
    shadows: Vec<(String, Span)>,
    /// Block-scoped `use` aliases (`use crate::foo::Bar as Baz;`) active within a span,
    /// overriding file-level collisions when multiple methods bind the same alias name.
    local_uses: Vec<(String, Vec<String>, Span)>,
    /// Function-local `thread_local!` static names (`LOCAL_KEY.with(|v| ...)`).
    local_keys: BTreeSet<String>,
    /// Body-local `extern "C"` declarations `(rust_name, c_symbol, scope_span)`.
    local_extern_c: Vec<(String, String, Span)>,
    /// Start byte of a `Default::default()` call inside a struct literal field initializer,
    /// mapped to a synthetic temporary typed as that field (`Foo.bar`).
    default_field_targets: BTreeMap<u32, String>,
    /// Start byte of a conversion call (`.into()`, `.try_into()`, `.parse()`) mapped to its
    /// contextual destination type name.
    conversion_targets: BTreeMap<u32, String>,
    /// Stack of enclosing function/closure error types (`Result<_, E>` -> `Some(E)`).
    return_err_types: Vec<Option<String>>,
    /// Local closure variables with explicit return types (`let f = || -> Result<T> { .. }`),
    /// mapped to `(return_type, is_fallible)` so `f()` / `f()?` resolves to `T`.
    closure_returns: BTreeMap<String, (String, bool)>,
    /// Undo log of keys inserted into [`Self::pattern_names`] while `macro_depth > 0`.
    pattern_undo: Vec<String>,
    /// Undo log of `(key, was_present)` changes to [`Self::ref_locals`] while `macro_depth > 0`.
    ref_undo: Vec<(String, bool)>,
    /// Undo log of `(key, prev_value)` changes to [`Self::shared_locals`] while `macro_depth > 0`.
    shared_undo: Vec<(String, Option<&'static str>)>,
    /// Types inferred for the expressions of this body (see [`infer`]).
    infer: infer::State,
}

/// Maps spans of a re-parsed macro body back into the file.
#[derive(Debug, Clone, Copy)]
struct Remap {
    /// Byte offset of the macro arguments in the synthetic source.
    synth_start: u32,
    /// When non-zero, scales synthetic offsets proportionally into `[file_start, file_end]`.
    synth_len: u32,
    /// Byte offset of the macro arguments in the file.
    file_start: u32,
    /// Last byte of the macro invocation in the file.
    file_end: u32,
    /// Line of the macro invocation (or transcriber start) in the file.
    line: u32,
    /// Whether lines are kept (a same-layout transcriber) rather than all mapped to `line`.
    multiline: bool,
}

impl<'low, 'src, 'scope> BodyWalker<'low, 'src, 'src, 'scope> {
    /// Creates a walker for the body of callable `callable_idx`.
    pub(crate) const fn new(
        low: &'low mut Lowerer<'src>,
        callable_idx: usize,
        scope: &'scope Scope,
        body_span: Span,
        ref_locals: BTreeSet<String>,
    ) -> Self {
        let src = low.src;
        Self {
            low,
            src,
            remap: None,
            macro_depth: 0,
            callable_idx,
            scope,
            body_span,
            temp_count: 0,
            shared_locals: BTreeMap::new(),
            ref_locals,
            val_locals: BTreeSet::new(),
            pattern_names: BTreeSet::new(),
            shadows: Vec::new(),
            local_uses: Vec::new(),
            local_keys: BTreeSet::new(),
            local_extern_c: Vec::new(),
            default_field_targets: BTreeMap::new(),
            conversion_targets: BTreeMap::new(),
            return_err_types: Vec::new(),
            closure_returns: BTreeMap::new(),
            pattern_undo: Vec::new(),
            ref_undo: Vec::new(),
            shared_undo: Vec::new(),
            infer: infer::State::new(),
        }
    }
}

impl<'src, 'scope> BodyWalker<'_, 'src, '_, 'scope> {
    /// Runs `visit` on a nested [`BodyWalker`] over a re-parsed macro slice without cloning
    /// `scope` or any of the local tracking maps/vectors. Mutations made inside the nested walk
    /// are undone before returning, preserving exact isolation semantics.
    fn with_nested_walker<R>(
        &mut self,
        src: &str,
        remap: Remap,
        visit: impl FnOnce(&mut BodyWalker<'_, 'src, '_, 'scope>) -> R,
    ) -> R {
        let shadows_len = self.shadows.len();
        let local_uses_len = self.local_uses.len();
        let mut nested = BodyWalker {
            low: &mut *self.low,
            src,
            remap: Some(remap),
            macro_depth: self.macro_depth.saturating_add(1),
            callable_idx: self.callable_idx,
            scope: self.scope,
            body_span: self.body_span,
            temp_count: self.temp_count,
            shared_locals: mem::take(&mut self.shared_locals),
            ref_locals: mem::take(&mut self.ref_locals),
            val_locals: mem::take(&mut self.val_locals),
            pattern_names: mem::take(&mut self.pattern_names),
            shadows: mem::take(&mut self.shadows),
            local_uses: mem::take(&mut self.local_uses),
            local_keys: mem::take(&mut self.local_keys),
            local_extern_c: mem::take(&mut self.local_extern_c),
            default_field_targets: BTreeMap::new(),
            conversion_targets: BTreeMap::new(),
            return_err_types: mem::take(&mut self.return_err_types),
            closure_returns: BTreeMap::new(),
            pattern_undo: Vec::new(),
            ref_undo: Vec::new(),
            shared_undo: Vec::new(),
            infer: self.infer.for_macro_body(),
        };
        let result = visit(&mut nested);
        self.temp_count = nested.temp_count;
        for key in nested.pattern_undo.into_iter().rev() {
            let _: bool = nested.pattern_names.remove(&key);
        }
        for (key, was_present) in nested.ref_undo.into_iter().rev() {
            if was_present {
                let _: bool = nested.ref_locals.insert(key);
            } else {
                let _: bool = nested.ref_locals.remove(&key);
            }
        }
        for (key, prev) in nested.shared_undo.into_iter().rev() {
            match prev {
                Some(val) => drop(nested.shared_locals.insert(key, val)),
                None => drop(nested.shared_locals.remove(&key)),
            }
        }
        nested.shadows.truncate(shadows_len);
        nested.local_uses.truncate(local_uses_len);
        self.shared_locals = nested.shared_locals;
        self.ref_locals = nested.ref_locals;
        self.val_locals = nested.val_locals;
        self.pattern_names = nested.pattern_names;
        self.shadows = nested.shadows;
        self.local_uses = nested.local_uses;
        self.local_keys = nested.local_keys;
        self.local_extern_c = nested.local_extern_c;
        self.return_err_types = nested.return_err_types;
        result
    }

    /// Lowers a type node using [`Self::src`]: when walking a synthetic macro buffer
    /// (`self.remap.is_some()`), avoids reading `self.low.src` at synthetic offsets and avoids
    /// emitting synthetic imports.
    fn lower_body_type(&mut self, node: AstNode<'_>) -> Ty {
        if self.remap.is_some() {
            let text = node.text(self.src);
            if text.trim() == "Self"
                && let Some(self_text) = self.scope.self_text.as_deref()
            {
                return Ty {
                    text: self_text.to_owned(),
                    elem: None,
                    map_key: None,
                    tuple_elems: Vec::new(),
                    err: None,
                    refs: Vec::new(),
                    bounds: Vec::new(),
                };
            }
            lower_synthetic_type_text(&self.low.ctx, &self.low.block_scopes, text)
        } else {
            self.low.lower_type(node, self.scope)
        }
    }

    /// Inserts `text` into [`Self::pattern_names`], recording an undo entry when inside a macro.
    fn insert_pattern_name(&mut self, text: &str) {
        if !self.pattern_names.contains(text) {
            let owned = text.to_owned();
            if self.macro_depth > 0 {
                self.pattern_undo.push(owned.clone());
            }
            let _new = self.pattern_names.insert(owned);
        }
    }

    /// Updates [`Self::ref_locals`] for `name`, recording an undo entry when inside a macro.
    fn set_ref_local(&mut self, name: String, is_ref: bool) {
        if self.macro_depth > 0 {
            let was_present = self.ref_locals.contains(&name);
            if was_present != is_ref {
                self.ref_undo.push((name.clone(), was_present));
                if is_ref {
                    let _: bool = self.ref_locals.insert(name);
                } else {
                    let _: bool = self.ref_locals.remove(&name);
                }
            }
            return;
        }
        if is_ref {
            let _: bool = self.ref_locals.insert(name);
        } else {
            let _: bool = self.ref_locals.remove(&name);
        }
    }

    /// Updates [`Self::shared_locals`] for `name`, recording an undo entry when inside a macro.
    fn set_shared_local(&mut self, name: String, pointer: Option<&'static str>) {
        let prev = match pointer {
            Some(qualifier) => self.shared_locals.insert(name.clone(), qualifier),
            None => self.shared_locals.remove(&name),
        };
        if self.macro_depth > 0 && prev != pointer {
            self.shared_undo.push((name, prev));
        }
    }
    /// Returns the file span of `node`.
    fn span_of(&self, node: AstNode<'_>) -> Span {
        let span = node.span();
        let Some(remap) = self.remap else {
            return span;
        };
        let map = |byte: u32| {
            let rel = byte.saturating_sub(remap.synth_start);
            if remap.synth_len > 0 {
                let target_len = u64::from(remap.file_end.saturating_sub(remap.file_start));
                let scaled = u64::from(rel)
                    .saturating_mul(target_len)
                    .checked_div(u64::from(remap.synth_len))
                    .unwrap_or(0);
                let scaled_u32 = u32::try_from(scaled).unwrap_or(u32::MAX);
                remap
                    .file_start
                    .saturating_add(scaled_u32)
                    .min(remap.file_end)
            } else {
                rel.saturating_add(remap.file_start).min(remap.file_end)
            }
        };
        let (start, end) = (map(span.start_byte), map(span.end_byte));
        if !remap.multiline {
            return Span::new(remap.line, remap.line, start, end);
        }
        let line_at = |byte: u32| {
            let from = usize::try_from(remap.file_start).unwrap_or(usize::MAX);
            let to = usize::try_from(byte).unwrap_or(usize::MAX);
            let newlines = self
                .low
                .src
                .get(from..to)
                .map_or(0, |text| text.matches('\n').count());
            remap
                .line
                .saturating_add(u32::try_from(newlines).unwrap_or(u32::MAX))
        };
        Span::new(line_at(start), line_at(end), start, end)
    }

    /// Re-parses the arguments of an expression-like macro (`format!("{}", x.f())`,
    /// `quote_spanned!(expr=> ..)`, `matches!(x.f(), Pat)`) or the statements of a block-like
    /// one (`check_recursion! { self.f(); }`, `stop!(Kind => msg; self.span())`) and lowers
    /// the calls inside them.
    fn macro_args(&mut self, tokens: AstNode<'_>, name: &str) {
        if self.macro_depth >= 2 || name == "cfg" {
            return;
        }
        let text = tokens.text(self.src);
        let Some(inner) = text.get(1..text.len().saturating_sub(1)) else {
            return;
        };
        if !scan_macro_slice(inner).has_trigger {
            return;
        }
        let tokens_span = self.span_of(tokens);
        let base_offset = tokens_span.start_byte.saturating_add(1);
        let end_byte = tokens_span.end_byte;
        let start_line = tokens_span.start_line;
        if self.try_expand_closure_macro(name, inner, base_offset, end_byte, start_line) {
            return;
        }
        if matches!(name, "matches" | "assert_matches" | "debug_assert_matches") {
            let parts = split_top_level(inner, ',');
            if parts.len() >= 2
                && let Some(&(pat_rel, pat_part)) = parts.get(1)
                && let Some(comma_pos) = pat_rel.checked_sub(1)
                && let Some(scrutinee_raw) = inner.get(..comma_pos)
            {
                // Replace the single top-level comma with `{` (1 byte -> 1 byte) so every
                // byte offset in both scrutinee and `pat if guard` maps identically.
                let pat_end = parts
                    .get(2)
                    .map_or(inner.len(), |&(rel, _)| rel.saturating_sub(1));
                let pat_slice = inner.get(pat_rel..pat_end).unwrap_or(pat_part);
                let match_src = format!("match {scrutinee_raw}{{{pat_slice} => {{}}}}");
                if !self.walk_macro_match(&match_src, base_offset, end_byte, start_line) {
                    let scrutinee = parts.first().map_or("", |&(_, part)| part);
                    let _: bool =
                        self.walk_macro_slice(scrutinee, base_offset, end_byte, start_line, false);
                }
                for &(extra_rel, extra_part) in parts.iter().skip(2) {
                    if let Ok(rel_u32) = u32::try_from(extra_rel) {
                        let extra_start = base_offset.saturating_add(rel_u32);
                        let _: bool = self.walk_macro_slice(
                            extra_part,
                            extra_start,
                            end_byte,
                            start_line,
                            false,
                        );
                    }
                }
            } else {
                let scrutinee = parts.first().map_or("", |&(_, part)| part);
                let _: bool =
                    self.walk_macro_slice(scrutinee, base_offset, end_byte, start_line, false);
            }
            return;
        }
        if name == "quote_spanned" {
            if let Some((span_expr, _)) = inner.split_once("=>") {
                let _: bool =
                    self.walk_macro_slice(span_expr, base_offset, end_byte, start_line, false);
            }
            return;
        }
        if self.walk_macro_slice(inner, base_offset, end_byte, start_line, true) {
            return;
        }
        // `stop!(Kind => "msg {}", a; self.span())` / `throw!(Kind => msg)`: walk the RHS of `=>`.
        if let Some(arrow_pos) = find_top_level_arrow(inner) {
            let rhs_rel = arrow_pos.saturating_add(2);
            if let Some(rhs) = inner.get(rhs_rel..)
                && let Ok(rhs_u32) = u32::try_from(rhs_rel)
            {
                let rhs_start = base_offset.saturating_add(rhs_u32);
                if self.walk_macro_slice(rhs, rhs_start, end_byte, start_line, true) {
                    return;
                }
                for (seg_rel, segment) in split_top_level(rhs, ';') {
                    if let Ok(seg_u32) = u32::try_from(seg_rel) {
                        let seg_start = rhs_start.saturating_add(seg_u32);
                        let _: bool =
                            self.walk_macro_slice(segment, seg_start, end_byte, start_line, false);
                    }
                }
            }
            return;
        }
        // Key-value / JSON-style macro literals (`json!({ "k": expr.call(), ... })`):
        // walk each entry's value expression when the whole token tree is not valid Rust.
        self.walk_macro_kv_literal(inner, base_offset, end_byte, start_line, 0);
    }

    /// Walks value expressions inside a key-value or array macro literal (`{ "k": expr, ... }`,
    /// `[expr, ...]`), recursing up to depth 3 for nested literals.
    fn walk_macro_kv_literal(
        &mut self,
        raw: &str,
        file_start: u32,
        file_end: u32,
        start_line: u32,
        depth: u8,
    ) {
        if depth > 3 {
            return;
        }
        let trimmed_start = raw.len().saturating_sub(raw.trim_start().len());
        let trimmed = raw.trim();
        let is_braced = trimmed.starts_with('{') && trimmed.ends_with('}');
        let is_bracketed = trimmed.starts_with('[') && trimmed.ends_with(']');
        if !is_braced && !is_bracketed {
            return;
        }
        let Some(body) = trimmed.get(1..trimmed.len().saturating_sub(1)) else {
            return;
        };
        let Ok(body_rel) = u32::try_from(trimmed_start.saturating_add(1)) else {
            return;
        };
        let body_start = file_start.saturating_add(body_rel);
        for (entry_rel, entry) in split_top_level(body, ',') {
            let trimmed_entry = entry.trim();
            if trimmed_entry.is_empty() {
                continue;
            }
            let (val_rel, val_slice) = if is_braced
                && let Some(colon) = find_top_level_colon(entry)
                && let Some(after_colon) = entry.get(colon.saturating_add(1)..)
            {
                (
                    entry_rel.saturating_add(colon.saturating_add(1)),
                    after_colon,
                )
            } else {
                (entry_rel, entry)
            };
            let Ok(val_u32) = u32::try_from(val_rel) else {
                continue;
            };
            let val_start = body_start.saturating_add(val_u32);
            if !self.walk_macro_slice(val_slice, val_start, file_end, start_line, false) {
                self.walk_macro_kv_literal(
                    val_slice,
                    val_start,
                    file_end,
                    start_line,
                    depth.saturating_add(1),
                );
            }
        }
    }

    /// Expands a same-file `macro_rules!` closure-dispatch invocation
    /// (`m!(expr, |x| body)`) using the rule recorded in `FileCtx::closure_macros` and walks
    /// the expanded syntax with spans mapped onto `[file_start, file_end]`.
    fn try_expand_closure_macro(
        &mut self,
        name: &str,
        inner: &str,
        file_start: u32,
        file_end: u32,
        start_line: u32,
    ) -> bool {
        let Some(rule) = self.low.ctx.closure_macros.get(name).cloned() else {
            return false;
        };
        let parts = split_top_level(inner, ',');
        let non_empty: Vec<&str> = parts
            .iter()
            .map(|&(_, part)| part.trim())
            .filter(|part| !part.is_empty())
            .collect();
        let [arg_expr, closure_expr] = non_empty.as_slice() else {
            return false;
        };
        let closure_body = closure_expr
            .strip_prefix("move")
            .map_or(*closure_expr, str::trim_start);
        let Some(after_open) = closure_body.strip_prefix('|') else {
            return false;
        };
        let Some((raw_param, raw_body)) = after_open.split_once('|') else {
            return false;
        };
        let param_ident = raw_param
            .trim()
            .strip_prefix("mut ")
            .unwrap_or(raw_param)
            .trim();
        if param_ident.is_empty()
            || !param_ident
                .chars()
                .all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
        {
            return false;
        }
        let body_expr = raw_body.trim();
        if body_expr.is_empty() {
            return false;
        }
        let with_arg = replace_metavar(&rule.template, &rule.arg_var, arg_expr);
        let with_param = replace_metavar(&with_arg, &rule.param_var, param_ident);
        let expanded = replace_metavar(&with_param, &rule.body_var, body_expr);
        let prefix = "fn __m() { ";
        let synthetic = format!("{prefix}{expanded} }}");
        let Ok(synth_start) = u32::try_from(prefix.len()) else {
            return false;
        };
        let Ok(synth_len) = u32::try_from(expanded.len()) else {
            return false;
        };
        let remap = Remap {
            synth_start,
            synth_len,
            file_start,
            file_end,
            line: start_line,
            multiline: false,
        };
        let ks = kinds();
        let body_span = self.body_span;
        parse_with(&synthetic, |parsed| {
            let root = AstNode::new(parsed.root_node());
            if root.has_error() {
                return false;
            }
            let Some(block) = find_kind(root, ks.block) else {
                return false;
            };
            self.with_nested_walker(&synthetic, remap, |nested| {
                nested.walk(block, body_span);
            });
            true
        })
        .unwrap_or(false)
    }

    /// Parses one macro argument slice as an expression list (and optionally as a block) and
    /// walks any calls inside it. Returns `true` when the slice parsed without errors.
    fn walk_macro_slice(
        &mut self,
        args: &str,
        file_start: u32,
        file_end: u32,
        start_line: u32,
        allow_block: bool,
    ) -> bool {
        let scan = scan_macro_slice(args);
        if !scan.has_trigger {
            return true;
        }
        if scan.has_sigil || args.trim().is_empty() {
            return false;
        }
        let ks = kinds();
        let mut synthetic = String::with_capacity(args.len().saturating_add(24));
        if !scan.has_top_level_semi {
            let expr_prefix = "fn __m() { __m(";
            synthetic.push_str(expr_prefix);
            synthetic.push_str(args);
            synthetic.push_str("); }");
            if self.try_walk_macro_synthetic(
                &synthetic,
                expr_prefix.len(),
                ks.arguments,
                file_start,
                file_end,
                start_line,
            ) {
                return true;
            }
        }
        if !allow_block {
            return false;
        }
        let block_prefix = "fn __m() {";
        synthetic.clear();
        synthetic.push_str(block_prefix);
        synthetic.push_str(args);
        synthetic.push('}');
        if self.try_walk_macro_synthetic(
            &synthetic,
            block_prefix.len(),
            ks.block,
            file_start,
            file_end,
            start_line,
        ) {
            return true;
        }
        let _: Option<char> = synthetic.pop();
        synthetic.push_str(";}");
        self.try_walk_macro_synthetic(
            &synthetic,
            block_prefix.len(),
            ks.block,
            file_start,
            file_end,
            start_line,
        )
    }

    /// Attempts to parse `synthetic` without syntax errors, locate `root_kind`, and walk it
    /// with spans remapped to `[file_start, file_end)`.
    fn try_walk_macro_synthetic(
        &mut self,
        synthetic: &str,
        prefix_len: usize,
        root_kind: u16,
        file_start: u32,
        file_end: u32,
        start_line: u32,
    ) -> bool {
        let Ok(synth_start) = u32::try_from(prefix_len) else {
            return false;
        };
        let remap = Remap {
            synth_start,
            synth_len: 0,
            file_start,
            file_end,
            line: start_line,
            multiline: true,
        };
        let body_span = self.body_span;
        parse_with(synthetic, |parsed| {
            let root = AstNode::new(parsed.root_node());
            if root.has_error() {
                return false;
            }
            let Some(call_args) = find_kind(root, root_kind) else {
                return false;
            };
            self.with_nested_walker(synthetic, remap, |nested| {
                nested.walk(call_args, body_span);
            });
            true
        })
        .unwrap_or(false)
    }

    /// Parses a synthetic `match scrutinee { pat if guard => {} }` synthesized from `matches!`,
    /// preserving exact byte offsets across scrutinee, pattern, and guard, and walks it so
    /// pattern bindings flow into guard calls.
    fn walk_macro_match(
        &mut self,
        match_src: &str,
        file_start: u32,
        file_end: u32,
        start_line: u32,
    ) -> bool {
        if scan_macro_slice(match_src).has_sigil {
            return false;
        }
        let prefix = "fn __m() { ";
        let synthetic = format!("{prefix}{match_src} }}");
        let Ok(synth_start) = u32::try_from(prefix.len().saturating_add("match ".len())) else {
            return false;
        };
        let remap = Remap {
            synth_start,
            synth_len: 0,
            file_start,
            file_end,
            line: start_line,
            multiline: true,
        };
        let body_span = self.body_span;
        parse_with(&synthetic, |parsed| {
            let root = AstNode::new(parsed.root_node());
            if root.has_error() {
                return false;
            }
            let Some(match_node) = find_kind(root, kinds().match_expression) else {
                return false;
            };
            self.with_nested_walker(&synthetic, remap, |nested| {
                nested.walk(match_node, body_span);
            });
            true
        })
        .unwrap_or(false)
    }

    /// Recursively lowers calls and bindings under `node` using a single reusable `TreeCursor`.
    pub(crate) fn walk(&mut self, node: AstNode<'_>, scope_span: Span) {
        let pushed_err = if scope_span == self.body_span && self.return_err_types.is_empty() {
            let err_ty = self
                .low
                .hir
                .callables
                .get(self.callable_idx)
                .and_then(|callable| {
                    callable
                        .return_types
                        .get(3)
                        .filter(|ty| !ty.is_empty() && !ty.contains('#'))
                        .cloned()
                });
            self.return_err_types.push(err_ty);
            true
        } else {
            false
        };
        if node.kind_id() == kinds().block && scope_span == self.body_span {
            self.note_return_default_target(node);
            if let Some(tail) = block_tail_expr(node, self.src) {
                self.note_return_conversion_target(tail);
            }
        }
        let mut cursor = node.walk();
        self.walk_cursor(&mut cursor, scope_span);
        if pushed_err {
            drop(self.return_err_types.pop());
        }
    }

    /// Walks the subtree focused by `cursor`, restoring `cursor` to that node on exit.
    fn walk_cursor(&mut self, cursor: &mut TreeCursor<'_>, scope_span: Span) {
        let node = AstNode::new(cursor.node());
        let ks = kinds();
        let kind = node.kind_id();
        if ks.is_walk_skip(kind) {
            return;
        }
        let fs = field_ids();
        let mut next_scope = scope_span;
        let mut pushed_block = (false, false);
        let mut pushed_closure_err = false;
        if kind == ks.let_declaration {
            let (pat, ty_node, value_node) = three_fields(node, fs.pattern, fs.type_kw, fs.value);
            if let Some(pattern) = pat {
                self.note_pattern_names(pattern);
                self.let_binding(node, pattern, ty_node, value_node, scope_span);
            }
        } else if kind == ks.match_arm || kind == ks.let_condition {
            if let Some(pattern) = node.child_by_field_id(fs.pattern) {
                self.note_pattern_names(pattern);
            }
        } else if kind == ks.for_expression {
            let (pat, value, body) = three_fields(node, fs.pattern, fs.value, fs.body);
            if let Some(pattern) = pat {
                self.note_pattern_names(pattern);
                if let (Some(val), Some(body_node)) = (value, body) {
                    self.for_binding(node, pattern, val, body_node);
                }
            }
        } else if kind == ks.closure_parameters {
            self.note_pattern_names(node);
        } else if kind == ks.block {
            next_scope = self.span_of(node);
            pushed_block = self.enter_block_scope(node, next_scope);
        } else if kind == ks.call_expression {
            self.call(node);
        } else if kind == ks.macro_invocation {
            self.note_macro_env(node);
            self.macro_call(node);
            return;
        } else if self.walk_expr_node(node, kind) {
            // Handled expression node.
        } else {
            if kind == ks.closure_expression {
                let closure_err = self.closure_return_err_type(node);
                self.return_err_types.push(closure_err);
                pushed_closure_err = true;
            }
            if !self.walk_item_or_closure(node, kind, scope_span) {
                if pushed_closure_err {
                    drop(self.return_err_types.pop());
                }
                return;
            }
        }
        for_each_named_child_cursor(cursor, |child_cursor| {
            self.walk_cursor(child_cursor, next_scope);
        });
        if pushed_closure_err {
            drop(self.return_err_types.pop());
        }
        if pushed_block.1 {
            drop(self.low.block_scopes.pop());
        }
        if pushed_block.0 {
            drop(self.low.block_path.pop());
        }
    }

    /// Handles expression-level nodes inside [`Self::walk_cursor`], returning `true` if `kind`
    /// was dispatched.
    fn walk_expr_node(&mut self, node: AstNode<'_>, kind: u16) -> bool {
        let ks = kinds();
        if kind == ks.try_expression {
            self.note_try_from(node);
        } else if kind == infer::return_expression_kind() {
            if self.return_err_types.len() <= 1
                && let Some(expr) = node.named_child(0)
            {
                self.note_return_conversion_target(expr);
            }
        } else if kind == ks.assignment_expression {
            self.assignment_binding(node);
        } else if kind == ks.if_expression || kind == ks.while_expression {
            self.conditional_let(node);
        } else if kind == ks.match_expression {
            self.match_bindings(node);
        } else if kind == ks.struct_expression {
            self.note_struct_default_fields(node);
        } else if kind == ks.array_expression || kind == ks.field_initializer {
            self.note_held_fn_references(node);
        } else if kind == ks.unary_expression {
            self.unary_deref(node);
            self.operator_call(node);
        } else if kind == ks.binary_expression
            || kind == ks.compound_assignment_expr
            || kind == ks.index_expression
        {
            self.operator_call(node);
        } else {
            return false;
        }
        true
    }

    /// Extracts the `Err` type from an explicit closure return annotation (`|| -> Result<T, E>`).
    fn closure_return_err_type(&mut self, closure: AstNode<'_>) -> Option<String> {
        let ret = closure.child_by_field_id(field_ids().return_type)?;
        let ty = self.lower_body_type(ret);
        let short = ty.text.rsplit(['.', ':']).next().unwrap_or(&ty.text);
        (short == "Result")
            .then_some(ty.err)
            .flatten()
            .filter(|err| !err.is_empty() && !err.contains('#'))
    }

    /// Handles closures, local `use`, `const`/`static`, and nested body items, returning `false`
    /// when `node`'s subtree should not be walked further as part of this body.
    fn walk_item_or_closure(&mut self, node: AstNode<'_>, kind: u16, scope_span: Span) -> bool {
        let ks = kinds();
        if kind == ks.closure_expression {
            self.closure_typed_params(node);
        } else if kind == ks.use_declaration {
            self.record_local_use(node, scope_span);
            return false;
        } else if kind == ks.const_item || kind == ks.static_item {
            self.record_const_or_static(node, scope_span);
        } else if kind == ks.foreign_mod_item {
            self.record_local_extern_c(node, scope_span);
            return false;
        } else if kind == ks.function_item
            || kind == ks.impl_item
            || kind == ks.struct_item
            || kind == ks.union_item
            || kind == ks.enum_item
            || kind == ks.type_item
            || kind == ks.trait_item
        {
            if self.remap.is_none() {
                self.low.body_item(node, self.callable_idx, self.scope);
            }
            return false;
        } else {
            // Other expressions/statements only need recursive traversal.
        }
        true
    }

    /// Pushes lexical block-path and local-type scopes when entering a CST `block` node,
    /// returning `(pushed_path, pushed_scope)`.
    fn enter_block_scope(&mut self, block_node: AstNode<'_>, block_span: Span) -> (bool, bool) {
        if self.remap.is_some() {
            return (false, false);
        }
        let mut pushed_path = false;
        let mut pushed_scope = false;
        if self.low.block_path.is_empty() {
            let enclosing_name = self.low.hir.callables.get(self.callable_idx).map_or_else(
                String::new,
                |callable| {
                    callable.owner_type.as_deref().map_or_else(
                        || callable.name.clone(),
                        |owner| format!("{owner}.{}", callable.name),
                    )
                },
            );
            if !enclosing_name.is_empty() {
                self.low.block_path.push(enclosing_name);
                pushed_path = true;
            }
            let scope_map = self.low.collect_block_types(block_node);
            if !scope_map.is_empty() {
                self.low.block_scopes.push((block_span, scope_map));
                pushed_scope = true;
            }
        } else if has_block_type_decls(block_node) {
            let seg = self.low.next_block_segment();
            self.low.block_path.push(seg);
            pushed_path = true;
            let scope_map = self.low.collect_block_types(block_node);
            self.low.block_scopes.push((block_span, scope_map));
            pushed_scope = true;
        } else {
            // Sub-block declares no local types.
        }
        (pushed_path, pushed_scope)
    }

    /// Records a block-scoped `use` declaration into [`Self::local_uses`].
    fn record_local_use(&mut self, node: AstNode<'_>, scope_span: Span) {
        if let Some(arg) = node.child_by_field_id(field_ids().argument) {
            for entry in collect_use_tree_entries(arg, self.src) {
                if !entry.is_glob && !entry.segments.is_empty() {
                    self.local_uses
                        .push((entry.local, entry.segments, scope_span));
                }
            }
        }
    }

    /// Records a function-local `const` or `static` item's typed binding.
    fn record_const_or_static(&mut self, node: AstNode<'_>, scope_span: Span) {
        let fs = field_ids();
        if let (Some(name_node), Some(ty_node)) = two_fields(node, fs.name, fs.type_kw) {
            let ty = self.lower_body_type(ty_node);
            self.low.push_typed_binding(
                name_node.text(self.src),
                &ty,
                self.callable_idx,
                scope_span,
                self.span_of(node),
            );
        }
    }

    /// Emits a synthetic `#deref` call for explicit `*expr` dereferences of non-reference wrappers.
    fn unary_deref(&mut self, node: AstNode<'_>) {
        let fs = field_ids();
        if node.text(self.src).starts_with('*')
            && let Some(inner) = node
                .child_by_field_id(fs.value)
                .or_else(|| node.named_child(node.named_child_count().saturating_sub(1)))
        {
            let inner_span = self.span_of(node);
            if let Some(recv) = self.chain(inner)
                && !recv.optional
                && !self.ref_locals.contains(&recv.text)
                && !self.is_pointer_chain(&recv, inner_span)
                && !is_primitive(&recv.text)
                && recv.text != "self"
            {
                self.push_call(CallSite::new(
                    "#deref".to_owned(),
                    Some(recv.text),
                    Vec::new(),
                    Some(self.callable_idx),
                    inner_span,
                ));
            }
        }
    }

    /// RUST-12: records an overloadable operator (`a + b`, `a == b`, `a += b`, `a[i]`, `-a`,
    /// `!a`) as a call of its trait method on the left operand (`#add`, `#eq`, `#add_assign`,
    /// `#index`, `#neg`, `#not`), which the core links only to a workspace impl of that
    /// operator trait; on a primitive or std operand it is the language's own operator.
    fn operator_call(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let fs = field_ids();
        let kind = node.kind_id();
        let (operand, op) = if kind == ks.index_expression {
            (node.named_child(0), "[]".to_owned())
        } else if kind == ks.unary_expression {
            let text = node.text(self.src);
            let op = if text.starts_with('-') {
                "-"
            } else if text.starts_with('!') {
                "!"
            } else {
                return;
            };
            (
                node.named_child(node.named_child_count().saturating_sub(1)),
                op.to_owned(),
            )
        } else {
            let (Some(left), Some(right)) = two_fields(node, fs.left, fs.right) else {
                return;
            };
            let start =
                usize::try_from(left.span().end_byte.saturating_sub(node.span().start_byte))
                    .unwrap_or(0);
            let end = usize::try_from(
                right
                    .span()
                    .start_byte
                    .saturating_sub(node.span().start_byte),
            )
            .unwrap_or(0);
            let op = node.text(self.src).get(start..end).unwrap_or("").trim();
            (Some(left), op.to_owned())
        };
        let Some(method) = operator_method(&op, kind == ks.unary_expression) else {
            return;
        };
        let Some(operand_node) = operand else {
            return;
        };
        let span = self.span_of(node);
        let Some(recv) = self.chain(operand_node) else {
            return;
        };
        if recv.optional
            || recv.text.is_empty()
            || recv.text.contains("#unknown")
            || recv.text == "self"
            || is_primitive(&recv.text)
            || is_std_operand_type(&recv.text)
            || self
                .resolve_local_chain_type(&recv.text, span, 0)
                .is_some_and(|ty| is_primitive(&ty) || is_std_operand_type(&ty))
        {
            return;
        }
        let is_value_op = matches!(
            method,
            "add"
                | "sub"
                | "mul"
                | "div"
                | "rem"
                | "bitand"
                | "bitor"
                | "bitxor"
                | "shl"
                | "shr"
                | "neg"
                | "not"
        );
        let receiver_is_ref = if is_value_op {
            self.operand_is_ref(operand_node)
        } else {
            None
        };
        self.push_call(
            CallSite::new(
                format!("#{method}"),
                Some(recv.text),
                Vec::new(),
                Some(self.callable_idx),
                span,
            )
            .with_receiver_is_ref(receiver_is_ref),
        );
    }

    /// Returns whether `operand_node` is statically known to be a reference (`Some(true)`),
    /// an owned value (`Some(false)`), or unknown (`None`).
    fn operand_is_ref(&self, mut operand: AstNode<'_>) -> Option<bool> {
        let ks = kinds();
        while operand.kind_id() == ks.parenthesized_expression {
            operand = operand.named_child(0)?;
        }
        let kind = operand.kind_id();
        if kind == ks.reference_expression {
            return Some(true);
        }
        if kind == ks.struct_expression {
            return Some(false);
        }
        if kind == ks.unary_expression && operand.text(self.src).starts_with('*') {
            if let Some(inner) = operand
                .child_by_field_id(field_ids().value)
                .or_else(|| operand.named_child(operand.named_child_count().saturating_sub(1)))
                && inner.kind_id() == ks.identifier
                && self.ref_locals.contains(inner.text(self.src))
            {
                return Some(false);
            }
            return None;
        }
        if kind == ks.call_expression
            && let Some(func) = operand.child_by_field_id(field_ids().function)
            && func.kind_id() == ks.identifier
        {
            let name = func.text(self.src);
            if (is_type_like(name) || self.low.ctx.is_type_name(name))
                && !self.low.ctx.local_fns.contains(name)
            {
                return Some(false);
            }
        }
        if kind == ks.identifier {
            let bound = local_binding_name(operand.text(self.src));
            if self.ref_locals.contains(&bound) {
                return Some(true);
            }
            if self.val_locals.contains(&bound) {
                return Some(false);
            }
            if self
                .low
                .hir
                .callables
                .get(self.callable_idx)
                .is_some_and(|callable| {
                    callable
                        .params
                        .iter()
                        .any(|param| param.name.as_deref() == Some(operand.text(self.src)))
                })
            {
                return Some(false);
            }
        }
        None
    }

    /// Records body-local `extern "C" { ... }` declarations and `#[link_name = "..."]` overrides.
    fn record_local_extern_c(&mut self, node: AstNode<'_>, scope_span: Span) {
        if !is_c_abi_foreign_mod(node, self.src) {
            return;
        }
        let ks = kinds();
        let fs = field_ids();
        let Some(body) = node.child_by_field_id(fs.body) else {
            return;
        };
        let mut pending_link_name: Option<String> = None;
        for child in body.named_children() {
            let kind = child.kind_id();
            if kind == ks.attribute_item {
                if let Some(link) = extract_attr_string_value(child.text(self.src), "link_name") {
                    pending_link_name = Some(link);
                }
                continue;
            }
            if kind == ks.line_comment || kind == ks.block_comment {
                continue;
            }
            let link_name = pending_link_name.take();
            if kind == ks.function_signature_item
                && let Some(name_node) = child.child_by_field_id(fs.name)
            {
                let rust_name = name_node.text(self.src).to_owned();
                let c_sym = link_name.unwrap_or_else(|| rust_name.clone());
                self.local_extern_c.push((rust_name, c_sym, scope_span));
            }
        }
    }

    /// Emits a conditional `From::from` conversion call on `expr?` when the operand's error
    /// type `E` and the enclosing return error type `F` are both known, distinct, and `F` is
    /// a workspace type.
    fn note_try_from(&mut self, node: AstNode<'_>) {
        if self.remap.is_some() {
            return;
        }
        let Some(dst_err) = self.return_err_types.last().and_then(Clone::clone) else {
            return;
        };
        if dst_err.is_empty()
            || dst_err.contains('#')
            || dst_err.starts_with("func(")
            || is_primitive(&dst_err)
            || self.low.is_external(&dst_err)
        {
            return;
        }
        let Some(inner) = node.named_child(0) else {
            return;
        };
        let inner_ty = self.type_of(inner);
        if inner_ty.head() != Some("Result") {
            return;
        }
        let Some(src_err) = format_rty_for_arg(&inner_ty.arg(1)) else {
            return;
        };
        if src_err.is_empty()
            || src_err.contains('#')
            || src_err.contains('?')
            || src_err.strip_suffix("#ext").unwrap_or(&src_err)
                == dst_err.strip_suffix("#ext").unwrap_or(&dst_err)
        {
            return;
        }
        let span = self.span_of(node);
        let temp = self.temp_name();
        self.bind(
            temp.clone(),
            BindingSource::ExplicitType { type_name: dst_err },
            self.body_span,
            span,
        );
        let mut site = CallSite::new(
            "from".to_owned(),
            Some(temp),
            Vec::new(),
            Some(self.callable_idx),
            span,
        )
        .with_via_trait(Some("From".to_owned()));
        site.arg_types = vec![Some(src_err)];
        self.push_call(site);
    }

    /// Resolves an `extern "C"` declaration in scope (block-local first, then file/inline-mod)
    /// to its C ABI symbol name (`#[link_name = "..."]` override or declared fn name).
    fn resolve_extern_c_symbol(&self, name: &str, span: Span) -> Option<String> {
        if let Some((_, c_sym, _)) =
            self.local_extern_c
                .iter()
                .rev()
                .find(|(rust_name, _, scope)| {
                    rust_name == name
                        && scope.start_byte <= span.start_byte
                        && span.end_byte <= scope.end_byte
                })
        {
            return Some(c_sym.clone());
        }
        self.low.ctx.extern_c_symbol(name).map(str::to_owned)
    }

    /// Unwraps parens, block tails, and `try_expression` around a contextual conversion operand,
    /// returning `(peeled_expr, dst_ty, peeled_dst_ty)`.
    fn peel_conversion_target_expr<'tree, 'dst>(
        &self,
        expr: AstNode<'tree>,
        mut dst_ty: &'dst str,
        mut peeled_dst_ty: Option<&'dst str>,
    ) -> Option<(AstNode<'tree>, &'dst str, Option<&'dst str>)> {
        let ks = kinds();
        let mut cur = expr;
        for _ in 0_u8..4_u8 {
            let kind = cur.kind_id();
            if kind == ks.parenthesized_expression {
                cur = cur.named_child(0)?;
            } else if kind == ks.block {
                cur = block_tail_expr(cur, self.src)?;
            } else if kind == ks.try_expression {
                cur = cur.named_child(0)?;
                dst_ty = peeled_dst_ty.unwrap_or(dst_ty);
                peeled_dst_ty = None;
            } else {
                break;
            }
        }
        Some((cur, dst_ty, peeled_dst_ty))
    }

    /// Records a contextual conversion target (`Dst`) for `.into()`, `.try_into()`, `.parse()`,
    /// `.as_ref()`, or `Default::default()` when `expr` (or its unwrapped `?` / `Some` / `Ok`
    /// operand) lands in a known workspace destination type.
    fn note_contextual_conversion(
        &mut self,
        expr: AstNode<'_>,
        dst_ty: &str,
        peeled_dst_ty: Option<&str>,
    ) {
        if self.remap.is_some() {
            return;
        }
        let Some((cur, dst, peeled_dst)) =
            self.peel_conversion_target_expr(expr, dst_ty, peeled_dst_ty)
        else {
            return;
        };
        let ks = kinds();
        let fs = field_ids();
        if cur.kind_id() != ks.call_expression {
            return;
        }
        let Some(raw_func) = cur.child_by_field_id(fs.function) else {
            return;
        };
        let (func, _) = split_generic(raw_func, self.src);
        let func_kind = func.kind_id();
        if func_kind == ks.identifier
            && matches!(func.text(self.src), "Some" | "Ok")
            && let Some(inner_dst) = peeled_dst
            && let Some(args) = cur.child_by_field_id(fs.arguments)
            && let Some(first_arg) = args.named_child(0)
        {
            self.note_contextual_conversion(first_arg, inner_dst, None);
            return;
        }
        let is_parse = func_kind == ks.field_expression
            && func
                .child_by_field_id(fs.field)
                .is_some_and(|fld| fld.text(self.src) == "parse");
        let effective_dst = if is_parse {
            peeled_dst.unwrap_or(dst)
        } else {
            dst
        };
        if effective_dst.is_empty()
            || effective_dst.contains('#')
            || effective_dst.starts_with("func(")
            || is_primitive(effective_dst)
            || self.low.is_external(effective_dst)
        {
            return;
        }
        if self.is_default_default_call(cur) {
            let start_byte = cur.span().start_byte;
            if !self.default_field_targets.contains_key(&start_byte)
                && self
                    .low
                    .hir
                    .callables
                    .get(self.callable_idx)
                    .is_none_or(|callable| callable.name != "default")
            {
                let d_temp = self.temp_name();
                self.bind(
                    d_temp.clone(),
                    BindingSource::ExplicitType {
                        type_name: effective_dst.to_owned(),
                    },
                    self.body_span,
                    self.span_of(cur),
                );
                drop(self.default_field_targets.insert(start_byte, d_temp));
            }
            return;
        }
        if func_kind == ks.field_expression
            && let Some(field) = func.child_by_field_id(fs.field)
            && matches!(
                field.text(self.src),
                "into" | "try_into" | "parse" | "as_ref"
            )
        {
            drop(
                self.conversion_targets
                    .insert(cur.span().start_byte, effective_dst.to_owned()),
            );
        }
    }

    /// Records the enclosing function's return type as a conversion target for `expr`.
    fn note_return_conversion_target(&mut self, expr: AstNode<'_>) {
        let Some(callable) = self.low.hir.callables.get(self.callable_idx) else {
            return;
        };
        let Some(ret_ty) = callable.return_types.first().cloned() else {
            return;
        };
        let peeled_ret = callable.return_types.get(1).cloned().filter(|inner| {
            let short = ret_ty.rsplit(['.', ':']).next().unwrap_or(&ret_ty);
            matches!(short, "Result" | "Option") && !inner.is_empty() && !inner.contains('#')
        });
        self.note_contextual_conversion(expr, &ret_ty, peeled_ret.as_deref());
    }

    /// Records parameter types of a direct workspace callee as contextual conversion targets
    /// for its arguments (`takes_cfg(raw.into())`, `Foo::new(Default::default())`).
    fn note_call_arg_conversions(&mut self, func: AstNode<'_>, args: AstNode<'_>) {
        if self.remap.is_some() {
            return;
        }
        let ks = kinds();
        let func_kind = func.kind_id();
        let param_types: Option<Vec<String>> = if func_kind == ks.identifier {
            let name = func.text(self.src);
            let real = self.low.ctx.internal_real_name(name).unwrap_or(name);
            let matching: Vec<usize> = self
                .low
                .hir
                .callables
                .iter()
                .enumerate()
                .filter(|(_, callable)| callable.owner_type.is_none() && callable.name == real)
                .map(|(idx, _)| idx)
                .collect();
            let sole_idx = matching.first().copied().filter(|_| matching.len() == 1);
            sole_idx
                .and_then(|idx| self.low.hir.callables.get(idx))
                .map(|callable| {
                    callable
                        .params
                        .iter()
                        .map(|param| param.type_name.clone())
                        .collect()
                })
        } else if func_kind == ks.scoped_identifier {
            let segs = path_segments(func, self.src);
            segs.split_last().and_then(|(method, parents)| {
                let expanded = self.expand_local_use_parents(parents, self.span_of(func));
                let owner_seg = expanded.last()?;
                let resolved_owner = self.resolve_type_word(owner_seg);
                let matching: Vec<usize> = self
                    .low
                    .hir
                    .callables
                    .iter()
                    .enumerate()
                    .filter(|(_, callable)| {
                        callable.owner_type.as_deref() == Some(resolved_owner.as_str())
                            && callable.name == *method
                    })
                    .map(|(idx, _)| idx)
                    .collect();
                let sole_idx = matching.first().copied().filter(|_| matching.len() == 1);
                sole_idx
                    .and_then(|idx| self.low.hir.callables.get(idx))
                    .map(|callable| {
                        callable
                            .params
                            .iter()
                            .filter(|param| param.name.as_deref() != Some("self"))
                            .map(|param| param.type_name.clone())
                            .collect()
                    })
            })
        } else {
            None
        };
        let Some(param_tys) = param_types else {
            return;
        };
        for (arg, param_ty) in args.named_children().zip(param_tys) {
            if !param_ty.is_empty() && !param_ty.contains('#') {
                self.note_contextual_conversion(arg, &param_ty, None);
            }
        }
    }

    /// Rewrites explicit conversion method calls (`.into()`, `.try_into()`, `.parse()`,
    /// `.to_string()`) when target/receiver metadata resolves them directly to workspace `From`,
    /// `TryFrom`, `FromStr`, or manual `Display` impls (or canonical `ToString`).
    #[expect(
        clippy::too_many_arguments,
        reason = "inspects call receiver, qualifier, type args, and contextual destination"
    )]
    fn try_emit_conversion_method(
        &mut self,
        value: AstNode<'_>,
        recv: Option<&Chain>,
        qualifier: &str,
        method: &str,
        type_args: &mut Vec<String>,
        target_dst: Option<String>,
        span: Span,
    ) -> bool {
        if self.remap.is_some() {
            return false;
        }
        let recv_ty = self
            .resolve_local_chain_type(qualifier, span, 0)
            .or_else(|| {
                let chain = recv?;
                self.resolve_local_chain_type(&chain.text, span, 0)
            })
            .or_else(|| format_rty_for_arg(&self.type_of(value)));
        match method {
            "to_string" => {
                self.try_emit_to_string_conversion(recv_ty.as_deref(), qualifier, type_args, span)
            }
            "parse" => {
                self.try_emit_parse_conversion(recv_ty.as_deref(), type_args, target_dst, span)
            }
            "into" | "try_into" => {
                self.try_emit_into_conversion(value, recv_ty, method, target_dst, span)
            }
            _ => false,
        }
    }

    /// Rewrites `.to_string()` on `path::Display` or a workspace type with manual `impl Display`.
    fn try_emit_to_string_conversion(
        &mut self,
        recv_ty: Option<&str>,
        qualifier: &str,
        type_args: &mut Vec<String>,
        span: Span,
    ) -> bool {
        let Some(ty) = recv_ty else {
            return false;
        };
        if matches!(ty, "Display" | "std.Display#ext" | "core__fmt.Display") {
            let qual = self
                .low
                .module_call_callee("alloc::string", "ToString", span);
            self.push_call(
                CallSite::new(
                    "to_string".to_owned(),
                    Some(qual),
                    mem::take(type_args),
                    Some(self.callable_idx),
                    span,
                )
                .with_path_qualifier(true),
            );
            return true;
        }
        let base = ty.split('<').next().unwrap_or(ty);
        let has_manual_display = self.low.hir.callables.iter().any(|callable| {
            callable.name == "fmt"
                && callable.owner_type.as_deref() == Some(base)
                && callable.implements.as_deref().is_some_and(|tr| {
                    tr.strip_suffix("#ext")
                        .unwrap_or(tr)
                        .rsplit(['.', ':'])
                        .next()
                        == Some("Display")
                })
        });
        if has_manual_display {
            self.push_call(
                CallSite::new(
                    "fmt".to_owned(),
                    Some(qualifier.to_owned()),
                    Vec::new(),
                    Some(self.callable_idx),
                    span,
                )
                .with_via_trait(Some("Display".to_owned())),
            );
            return true;
        }
        false
    }

    /// Rewrites `.parse::<T>()` / `let t: T = s.parse()` to `<T as FromStr>::from_str` when `T`
    /// is a workspace type.
    fn try_emit_parse_conversion(
        &mut self,
        recv_ty: Option<&str>,
        type_args: &[String],
        target_dst: Option<String>,
        span: Span,
    ) -> bool {
        if recv_ty.is_some_and(|ty| {
            let base = ty.split('<').next().unwrap_or(ty);
            !is_string_type_name(base)
                && self
                    .low
                    .ctx
                    .owner_methods
                    .get(base)
                    .is_some_and(|methods| methods.contains("parse"))
        }) {
            return false;
        }
        let raw_dst = type_args
            .first()
            .map(|raw| {
                let clean = strip_rust_lifetimes(raw);
                let trimmed = clean.trim().trim_start_matches('&').trim();
                let base = trimmed.split('<').next().unwrap_or(trimmed).trim();
                if base.contains("::") {
                    let segs: Vec<String> = base.split("::").map(str::to_owned).collect();
                    if let Some((last, parents)) = segs.split_last()
                        && self
                            .low
                            .ctx
                            .expand_external(parents)
                            .first()
                            .is_some_and(|root| is_std_root(root))
                    {
                        return last.clone();
                    }
                    segs.last()
                        .map_or_else(|| base.to_owned(), |last| self.resolve_type_word(last))
                } else {
                    self.resolve_type_word(base)
                }
            })
            .or(target_dst);
        let Some(dst) = raw_dst else {
            return false;
        };
        if dst.is_empty()
            || dst == "_"
            || dst.contains('#')
            || dst.starts_with("func(")
            || is_primitive(&dst)
            || self.low.is_external(&dst)
        {
            return false;
        }
        let temp = self.temp_name();
        self.bind(
            temp.clone(),
            BindingSource::ExplicitType { type_name: dst },
            self.body_span,
            span,
        );
        self.push_call(
            CallSite::new(
                "from_str".to_owned(),
                Some(temp),
                Vec::new(),
                Some(self.callable_idx),
                span,
            )
            .with_via_trait(Some("FromStr".to_owned())),
        );
        true
    }

    /// Rewrites contextual `.into()` / `.try_into()` calls to `<Dst as From<Src>>::from` or
    /// `TryFrom::try_from` when `Dst` is a distinct non-alias workspace type.
    fn try_emit_into_conversion(
        &mut self,
        value: AstNode<'_>,
        recv_ty: Option<String>,
        method: &str,
        target_dst: Option<String>,
        span: Span,
    ) -> bool {
        let Some(dst) = target_dst else {
            return false;
        };
        if dst.is_empty()
            || dst.contains('#')
            || dst.starts_with("func(")
            || is_primitive(&dst)
            || self.low.is_external(&dst)
        {
            return false;
        }
        let src_ty = recv_ty.or_else(|| format_rty_for_arg(&self.type_of(value)));
        let dst_base = dst.split('<').next().unwrap_or(&dst);
        if let Some(src) = src_ty.as_deref() {
            let src_base = src.split('<').next().unwrap_or(src);
            if src_base == dst_base {
                return false;
            }
            if self
                .low
                .ctx
                .owner_methods
                .get(src_base)
                .is_some_and(|methods| methods.contains(method))
            {
                return false;
            }
        }
        if self.low.hir.types.iter().any(|decl| {
            decl.kind == TypeKind::Alias
                && decl.name == dst_base
                && decl
                    .alias_target
                    .as_deref()
                    .is_some_and(|target| is_primitive(target) || self.low.is_external(target))
        }) {
            return false;
        }
        let (target_fn, trait_name) = if method == "try_into" {
            ("try_from", "TryFrom")
        } else {
            ("from", "From")
        };
        let temp = self.temp_name();
        self.bind(
            temp.clone(),
            BindingSource::ExplicitType { type_name: dst },
            self.body_span,
            span,
        );
        let mut site = CallSite::new(
            target_fn.to_owned(),
            Some(temp),
            Vec::new(),
            Some(self.callable_idx),
            span,
        )
        .with_via_trait(Some(trait_name.to_owned()));
        if let Some(src) = src_ty.filter(|txt| !txt.is_empty() && !txt.contains(['#', '?'])) {
            site.arg_types = vec![Some(src)];
        }
        self.push_call(site);
        true
    }

    /// Adds the identifiers under `pattern` to [`Self::pattern_names`].
    fn note_pattern_names(&mut self, pattern: AstNode<'_>) {
        let ident_kind = kinds().identifier;
        if pattern.kind_id() == ident_kind {
            self.insert_pattern_name(pattern.text(self.src));
            return;
        }
        let mut cursor = pattern.walk();
        loop {
            let raw = cursor.node();
            if raw.kind_id() == ident_kind {
                self.insert_pattern_name(AstNode::new(raw).text(self.src));
            } else if raw.is_named() && cursor.goto_first_child() {
                continue;
            } else {
                // Leaf or anonymous token.
            }
            while !cursor.goto_next_sibling() {
                if !cursor.goto_parent() {
                    return;
                }
            }
        }
    }

    /// Pushes a binding scoped to `scope_span`.
    fn bind(&mut self, name: String, source: BindingSource, scope_span: Span, span: Span) {
        self.low.push_binding(Binding::new(
            name,
            source,
            Some(self.callable_idx),
            scope_span,
            span,
        ));
    }

    /// Pushes a call site.
    fn push_call(&mut self, call: CallSite) {
        self.low.hir.calls.push(call);
    }

    // ---- chains --------------------------------------------------------------------

    /// Normalizes an expression into a receiver chain, if it has a statically known shape.
    #[expect(
        clippy::cognitive_complexity,
        clippy::too_many_lines,
        reason = "flat kind_id dispatch over Rust expression forms"
    )]
    fn chain(&mut self, node: AstNode<'_>) -> Option<Chain> {
        if let Some(inferred) = self.inferred_chain(node) {
            return Some(inferred);
        }
        let ks = kinds();
        let kind = node.kind_id();
        if kind == ks.self_kw {
            Some(Chain::value(self.self_root()))
        } else if kind == ks.unary_expression && node.text(self.src).starts_with('!') {
            // `!x` is a `bool` unless `x` is a type with its own `Not` impl.
            let operand = node.named_child(node.named_child_count().saturating_sub(1))?;
            let span = self.span_of(node);
            match self.chain(operand) {
                Some(ch)
                    if !ch.optional
                        && self
                            .resolve_local_chain_type(&ch.text, span, 0)
                            .is_some_and(|ty| !is_primitive(&ty)) =>
                {
                    None
                }
                Some(_) | None => Some(Chain::value("bool".to_owned())),
            }
        } else if kind == ks.unary_expression {
            self.deref_chain(node)
        } else if kind == ks.identifier {
            match node.text(self.src) {
                "None" => Some(Chain::value("Option".to_owned())),
                name => Some(Chain::value(local_binding_name(name))),
            }
        } else if kind == ks.field_expression {
            let fs = field_ids();
            let (Some(value), Some(field)) = two_fields(node, fs.value, fs.field) else {
                return None;
            };
            let recv = self.chain(value)?;
            if recv.optional {
                return None;
            }
            let field_text = field.text(self.src);
            if field_text.bytes().all(|byte| byte.is_ascii_digit()) {
                let node_span = self.span_of(node);
                if (recv.text.ends_with(')') || recv.call_base.is_some())
                    && let Ok(idx) = field_text.parse::<u32>()
                    && usize::try_from(idx).is_ok_and(|pos| pos < MAX_TUPLE_ELEMS)
                {
                    let call_str = recv.call_base.as_deref().unwrap_or(&recv.text).to_owned();
                    let slot = 4_u32.saturating_add(idx);
                    let elem_temp = self.call_return(&call_str, slot, node_span);
                    return Some(Chain::value(elem_temp));
                }
                let tuple_elem = format!("{}#{field_text}", recv.text);
                if self
                    .resolve_local_chain_type(&tuple_elem, node_span, 0)
                    .is_some()
                    || self
                        .low
                        .has_callable_binding(self.callable_idx, &tuple_elem)
                {
                    return Some(Chain::value(tuple_elem));
                }
                if recv.text.contains('.') {
                    let flat_elem = format!("{}#{field_text}", recv.text.replace('.', "#"));
                    if self.low.has_callable_binding(self.callable_idx, &flat_elem) {
                        return Some(Chain::value(flat_elem));
                    }
                }
            }
            Some(Chain::value(format!("{}.{field_text}", recv.text)))
        } else if kind == ks.call_expression {
            self.call_chain(node)
        } else if kind == ks.try_expression {
            let inner = node.named_child(0)?;
            let recv = self.chain(inner)?;
            Some(self.unwrap_chain(recv, self.span_of(node)))
        } else if kind == ks.await_expression {
            let inner = node
                .child_by_field_id(field_ids().value)
                .or_else(|| node.named_child(node.named_child_count().saturating_sub(1)))?;
            let recv = self.chain(inner)?;
            let node_span = self.span_of(node);
            if !recv.optional
                && self
                    .resolve_local_chain_type(&recv.text, node_span, 0)
                    .is_some_and(|ty| {
                        let base = ty
                            .split('<')
                            .next()
                            .unwrap_or(&ty)
                            .strip_suffix("#ext")
                            .unwrap_or(&ty)
                            .rsplit('.')
                            .next()
                            .unwrap_or(&ty);
                        matches!(base, "Future" | "IntoFuture" | "JoinHandle")
                    })
            {
                return Some(self.unwrap_chain(recv, node_span));
            }
            Some(recv)
        } else if kind == ks.reference_expression || kind == ks.parenthesized_expression {
            let inner = node
                .child_by_field_id(field_ids().value)
                .or_else(|| node.named_child(node.named_child_count().saturating_sub(1)))?;
            self.chain(inner)
        } else if kind == ks.unsafe_block || kind == ks.block {
            // `unsafe { Self::error(this) }`: the value of the block's tail expression.
            let block = if kind == ks.block {
                node
            } else {
                node.named_children()
                    .find(|child| child.kind_id() == ks.block)?
            };
            let tail = block_tail_expr(block, self.src)?;
            self.chain(tail)
        } else if kind == ks.string_literal || kind == ks.raw_string_literal {
            let text = node.text(self.src);
            if text.starts_with('b') {
                // A byte string (`b"abc"`) is an array of bytes, with a slice's methods.
                Some(Chain::value("slice".to_owned()))
            } else if text.starts_with('c') {
                None
            } else {
                Some(Chain::value("str".to_owned()))
            }
        } else if kind == ks.char_literal {
            Some(Chain::value("char".to_owned()))
        } else if kind == ks.boolean_literal {
            Some(Chain::value("bool".to_owned()))
        } else if kind == ks.range_expression {
            self.low.note_external_root("core");
            Some(Chain::value("core.Range#ext".to_owned()))
        } else if kind == ks.scoped_identifier {
            self.scoped_ident_chain(node)
        } else if kind == ks.integer_literal || kind == ks.float_literal {
            // Only a suffixed literal (`0_u32`, `1.5f64`) has a type known without inference.
            let text = node.text(self.src);
            let suffix = [
                "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128",
                "isize", "f32", "f64",
            ]
            .into_iter()
            // `0x1f32` is a hex number, not an `f32`; `u`/`i` are no hex digits.
            .find(|suffix| {
                text.ends_with(suffix) && !(text.starts_with("0x") && suffix.starts_with('f'))
            })?;
            Some(Chain::value(suffix.to_owned()))
        } else if kind == ks.struct_expression {
            let name = node.child_by_field_id(field_ids().name)?;
            self.struct_type(name).map(Chain::value)
        } else if kind == ks.array_expression {
            // An array (`[0_u8; 20]`, `[a, b]`) has the slice methods (`len`, `iter`, ..), as
            // an array type (`[T; N]`) is lowered.
            let temp = self.temp_name();
            let span = self.span_of(node);
            self.bind(
                temp.clone(),
                BindingSource::ExplicitType {
                    type_name: "slice".to_owned(),
                },
                self.body_span,
                span,
            );
            let Some(elem_chain) = node.named_child(0).and_then(|first| self.chain(first)) else {
                return Some(Chain::value(temp));
            };
            if elem_chain.optional || elem_chain.text.is_empty() || elem_chain.text == "#unknown" {
                return Some(Chain::value(temp));
            }
            let source = if is_type_like(&elem_chain.text) && !elem_chain.text.contains(['.', '('])
            {
                BindingSource::ExplicitType {
                    type_name: elem_chain.text,
                }
            } else {
                BindingSource::FieldAccess {
                    expr: elem_chain.text,
                }
            };
            self.bind(format!("{temp}{ELEM}"), source, self.body_span, span);
            Some(Chain::value(temp))
        } else if kind == ks.macro_invocation {
            self.note_macro_env(node);
            self.macro_chain(node)
        } else if kind == ks.index_expression {
            let value = node.named_child(0)?;
            let recv = self.chain(value)?;
            let span = self.span_of(node);
            let is_range = node.named_child(1).map_or_else(
                || node.text(self.src).contains(".."),
                |index_node| index_node.kind_id() == ks.range_expression,
            );
            if is_range {
                if self.is_string_chain(&recv, span) {
                    return Some(Chain::value("str".to_owned()));
                }
                return Some(recv);
            }
            Some(self.elem_chain(recv, span))
        } else if kind == ks.binary_expression {
            let left = node.child_by_field_id(field_ids().left)?;
            let right = node.child_by_field_id(field_ids().right)?;
            let op_start =
                usize::try_from(left.span().end_byte.saturating_sub(node.span().start_byte))
                    .ok()?;
            let op_end = usize::try_from(
                right
                    .span()
                    .start_byte
                    .saturating_sub(node.span().start_byte),
            )
            .ok()?;
            let op = node
                .text(self.src)
                .get(op_start..op_end)
                .unwrap_or("")
                .trim();
            // A comparison (`PartialEq::eq`, `PartialOrd::lt`, ..) or a short-circuit operator
            // is a `bool` whatever its operands are.
            if matches!(op, "==" | "!=" | "<" | ">" | "<=" | ">=" | "&&" | "||") {
                return Some(Chain::value("bool".to_owned()));
            }
            if matches!(
                op,
                "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^" | "<<" | ">>"
            ) {
                let span = self.span_of(node);
                // Arithmetic on a primitive integer or float (`a.len() + 1`) is that primitive:
                // the std operator impls of a primitive take and return the primitive.
                let left_chain = self
                    .chain(left)
                    .filter(|ch| !ch.optional && !ch.text.is_empty() && ch.text != "#unknown");
                if let Some(ch) = &left_chain {
                    let left_ty = if is_primitive(&ch.text) {
                        Some(ch.text.clone())
                    } else {
                        self.resolve_local_chain_type(&ch.text, span, 0)
                    };
                    let Some(prim) = left_ty.filter(|text| is_primitive(text) && text != "pointer")
                    else {
                        return Some(ch.clone());
                    };
                    // `2.0 * v` with `impl Mul<V> for f32` is whatever that impl gives (`V`).
                    if let Some(rhs) = self.chain(right)
                        && !rhs.optional
                        && self
                            .resolve_local_chain_type(&rhs.text, span, 0)
                            .is_some_and(|rhs_ty| !is_primitive(&rhs_ty))
                    {
                        return Some(rhs);
                    }
                    return Some(Chain::value(prim));
                }
                if matches!(op, "<<" | ">>") {
                    return None;
                }
                if let Some(ch) = self.chain(right)
                    && !ch.optional
                    && !ch.text.is_empty()
                    && ch.text != "#unknown"
                    && !is_primitive(&ch.text)
                    && self
                        .resolve_local_chain_type(&ch.text, span, 0)
                        .is_none_or(|ty| !is_primitive(&ty))
                {
                    return Some(ch);
                }
            }
            None
        } else if kind == ks.match_expression {
            self.match_value_chain(node)
        } else if kind == ks.if_expression {
            self.if_value_chain(node)
        } else if kind == ks.type_cast_expression {
            let ty_node = node.child_by_field_id(field_ids().type_kw)?;
            let lowered = self.lower_body_type(ty_node);
            let target = lowered.text;
            let is_typed_pointer = target == "pointer"
                && lowered
                    .elem
                    .as_deref()
                    .is_some_and(|elem| !elem.text.is_empty() && !elem.text.contains(['#', ' ']));
            // `(end as usize).min(len)`: a cast to a primitive is that primitive.
            if is_primitive(&target) && target != "pointer" {
                return Some(Chain::value(target));
            }
            if !is_typed_pointer
                && (target.is_empty()
                    || target.contains(['#', ' '])
                    || is_primitive(&target)
                    || target.contains("#ext"))
            {
                return None;
            }
            let span = self.span_of(node);
            let temp = self.temp_name();
            self.bind(
                temp.clone(),
                BindingSource::ExplicitType { type_name: target },
                self.body_span,
                span,
            );
            if let Some(elem) = lowered.elem
                && !elem.text.is_empty()
                && !elem.text.contains(['#', ' '])
            {
                self.bind(
                    format!("{temp}{ELEM}"),
                    BindingSource::ExplicitType {
                        type_name: elem.text,
                    },
                    self.body_span,
                    span,
                );
            }
            Some(Chain::value(temp))
        } else {
            None
        }
    }

    /// Normalizes a `scoped_identifier` expression (`Enum::Variant`, `super::STATIC`) into its
    /// value chain.
    fn scoped_ident_chain(&mut self, node: AstNode<'_>) -> Option<Chain> {
        let segments = path_segments(node, self.src);
        let (last, parents) = segments.split_last()?;
        if !parents.last().is_some_and(|parent| is_type_like(parent)) {
            if let Some(module) = self
                .low
                .ctx
                .module_path_spec(parents, self.low.in_inline_mod)
            {
                let span = self.span_of(node);
                let callee = self.low.module_chain_callee(&module, last, span);
                return Some(Chain::value(callee));
            }
            return None;
        }
        if !is_type_like(last) {
            return None;
        }
        let is_const_ident = last.chars().nth(1).is_some() && !last.chars().any(char::is_lowercase);
        match self.low.resolve_root(parents) {
            PathRoot::Internal(Some(ty)) => {
                let span = self.span_of(node);
                let qual = self.type_chain_qualifier(parents, ty, span);
                if is_const_ident && !qual.is_empty() && !qual.contains('#') {
                    return Some(self.assoc_const_or_enum_chain(qual, last, span));
                }
                Some(Chain::value(qual))
            }
            PathRoot::SelfType => self.scope.self_text.clone().map(|qual| {
                if is_const_ident && !qual.is_empty() && !qual.contains('#') {
                    self.assoc_const_or_enum_chain(qual, last, self.span_of(node))
                } else {
                    Chain::value(qual)
                }
            }),
            PathRoot::External(root) if !is_std_root(&root) && prelude_module(&root).is_none() => {
                self.low.note_external_root(&root);
                if parents.len() >= 2 {
                    let expanded = self.low.ctx.expand_external(parents);
                    if let Some((ty, module)) = expanded.split_last()
                        && !module.is_empty()
                        && !module.first().is_some_and(|first| is_std_root(first))
                        && is_type_like(ty)
                        && module.iter().all(|seg| !is_type_like(seg))
                    {
                        let span = self.span_of(node);
                        return Some(Chain::value(self.low.module_chain_callee(
                            &module.join("::"),
                            ty,
                            span,
                        )));
                    }
                }
                Some(Chain::value(parents.join("::")))
            }
            PathRoot::Internal(None) | PathRoot::External(_) | PathRoot::Unknown => None,
        }
    }

    /// Lowers an ALL-CAPS scoped item (`Type::CONST` or `Enum::VARIANT`) as an `OrFallback`
    /// that resolves `Type.CONST` (and `Type.CONST#elem`) when `Type` declares an associated
    /// constant field, falling back to `Type` for enum unit variants like `Token::EOF`.
    fn assoc_const_or_enum_chain(&mut self, qual: String, name: &str, span: Span) -> Chain {
        let ty_temp = self.temp_name();
        self.bind(
            ty_temp.clone(),
            BindingSource::ExplicitType {
                type_name: qual.clone(),
            },
            self.body_span,
            span,
        );
        let const_temp = self.temp_name();
        self.bind(
            const_temp.clone(),
            BindingSource::FieldAccess {
                expr: format!("{ty_temp}.{name}"),
            },
            self.body_span,
            span,
        );
        let combined = self.temp_name();
        self.bind(
            combined.clone(),
            BindingSource::OrFallback {
                declared: Some(const_temp),
                fallback: Box::new(BindingSource::ExplicitType {
                    type_name: qual.clone(),
                }),
            },
            self.body_span,
            span,
        );
        self.bind(
            format!("{combined}{ELEM}"),
            BindingSource::OrFallback {
                declared: Some(format!("{ty_temp}.{name}{ELEM}")),
                fallback: Box::new(BindingSource::ExplicitType { type_name: qual }),
            },
            self.body_span,
            span,
        );
        Chain::value(combined)
    }

    /// Lowers `vec![elem, ..]` into a `Vec` chain, recording `#elem` when the first element is
    /// `self` or an already-typed local binding.
    fn vec_macro_chain(&mut self, node: AstNode<'_>) -> Chain {
        let ks = kinds();
        let span = self.span_of(node);
        if let Some(tokens) = node
            .named_children()
            .find(|child| child.kind_id() == ks.token_tree)
        {
            let text = tokens.text(self.src);
            if let Some(inner) = text.get(1..text.len().saturating_sub(1)) {
                let first = inner
                    .split([',', ';'])
                    .next()
                    .unwrap_or("")
                    .trim()
                    .trim_start_matches('&')
                    .trim_start_matches("mut ")
                    .trim();
                let elem_expr = if first == "self" {
                    Some(self.self_root())
                } else if !first.is_empty()
                    && first
                        .bytes()
                        .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
                {
                    let bound = local_binding_name(first);
                    self.resolve_local_chain_type(&bound, span, 0)
                        .is_some()
                        .then_some(bound)
                } else {
                    None
                };
                if let Some(expr) = elem_expr {
                    let temp = self.temp_name();
                    self.bind(
                        temp.clone(),
                        BindingSource::ExplicitType {
                            type_name: "Vec".to_owned(),
                        },
                        self.body_span,
                        span,
                    );
                    self.bind(
                        format!("{temp}{ELEM}"),
                        BindingSource::FieldAccess { expr },
                        self.body_span,
                        span,
                    );
                    return Chain::value(temp);
                }
            }
        }
        Chain::value("Vec".to_owned())
    }

    /// Normalizes a macro invocation in expression/receiver position: `format!(..)` types as
    /// `String`; a single-argument call-wrapping macro (`tri!(self.parse())`, `ready!(fut)`)
    /// propagates its inner call expression peeled like `?`.
    fn macro_chain(&mut self, node: AstNode<'_>) -> Option<Chain> {
        let mac = node.child_by_field_id(field_ids().macro_kw)?;
        let segments = path_segments(mac, self.src);
        let mac_name = segments.last().map(String::as_str)?;
        if mac_name == "format" {
            return Some(Chain::value("String".to_owned()));
        }
        if mac_name == "vec" {
            return Some(self.vec_macro_chain(node));
        }
        // Std macros whose value has a fixed type (`matches!(..).then(..)`).
        if segments.len() == 1 || segments.first().is_some_and(|root| is_std_root(root)) {
            let fixed = match mac_name {
                "matches" | "cfg" => Some("bool"),
                "concat" | "stringify" | "include_str" | "env" | "file" | "module_path" => {
                    Some("str")
                }
                "line" | "column" => Some("u32"),
                _ => None,
            };
            if let Some(ty) = fixed {
                return Some(Chain::value(ty.to_owned()));
            }
        }
        if self.remap.is_some() || is_non_unwrapping_macro(mac_name) {
            return None;
        }
        let ks = kinds();
        let tokens = node
            .named_children()
            .find(|child| child.kind_id() == ks.token_tree)?;
        let text = tokens.text(self.src);
        let inner = text.get(1..text.len().saturating_sub(1))?;
        let scan = scan_macro_slice(inner);
        if !scan.has_trigger || scan.has_sigil || scan.has_top_level_semi || inner.trim().is_empty()
        {
            return None;
        }
        let prefix = "fn __m() { __m(";
        let synthetic = format!("{prefix}{inner}); }}");
        let synth_start = u32::try_from(prefix.len()).ok()?;
        let tokens_span = tokens.span();
        let remap = Remap {
            synth_start,
            synth_len: 0,
            file_start: tokens_span.start_byte.saturating_add(1),
            file_end: tokens_span.end_byte,
            line: tokens_span.start_line,
            multiline: true,
        };
        let inner_chain = parse_with(&synthetic, |parsed| {
            let root = AstNode::new(parsed.root_node());
            if root.has_error() {
                return None;
            }
            let args = find_kind(root, ks.arguments)?;
            if args.named_child_count() != 1 {
                return None;
            }
            let arg = args.named_child(0)?;
            if arg.kind_id() != ks.call_expression {
                return None;
            }
            self.with_nested_walker(&synthetic, remap, |nested| nested.chain(arg))
        })
        .ok()
        .flatten()?;
        Some(self.unwrap_chain(inner_chain, self.span_of(node)))
    }

    /// Normalizes a unary expression (`*ptr`, `*val`, `**self`), peeling nested `*` prefixes
    /// and unwrapping raw pointers and generic `Deref` wrappers like `Gc<T>` to their element type.
    fn deref_chain(&mut self, node: AstNode<'_>) -> Option<Chain> {
        let ks = kinds();
        let span = self.span_of(node);
        let mut current = node;
        let mut deref_count: u32 = 0;
        loop {
            let cur_kind = current.kind_id();
            if cur_kind == ks.parenthesized_expression
                && let Some(inner) = current.named_child(0)
            {
                current = inner;
                continue;
            }
            if cur_kind == ks.unary_expression
                && current.text(self.src).starts_with('*')
                && let Some(inner) = current
                    .child_by_field_id(field_ids().value)
                    .or_else(|| current.named_child(current.named_child_count().saturating_sub(1)))
            {
                deref_count = deref_count.saturating_add(1);
                current = inner;
                continue;
            }
            break;
        }
        let target = if deref_count == 0 {
            current
                .child_by_field_id(field_ids().value)
                .or_else(|| current.named_child(current.named_child_count().saturating_sub(1)))?
        } else {
            current
        };
        let recv = self.chain(target)?;
        if deref_count >= 2 && target.kind_id() == ks.self_kw {
            if let Some(bound) = self
                .scope
                .assoc_bounds
                .iter()
                .find_map(|((_, assoc), bound)| (assoc == "Target").then(|| bound.clone()))
            {
                let temp = self.temp_name();
                self.bind(
                    temp.clone(),
                    BindingSource::ExplicitType { type_name: bound },
                    self.body_span,
                    span,
                );
                return Some(Chain::value(temp));
            }
            if let Some(deref_target) = self
                .scope
                .owner
                .as_deref()
                .and_then(|owner| self.low.ctx.deref_targets.get(owner))
                .cloned()
            {
                if deref_target == "#generic" {
                    return None;
                }
                if matches!(deref_target.as_str(), "str" | "slice" | "slice_u8")
                    || is_primitive(&deref_target)
                {
                    return Some(Chain::value(deref_target));
                }
                let temp = self.temp_name();
                self.bind(
                    temp.clone(),
                    BindingSource::ExplicitType {
                        type_name: deref_target,
                    },
                    self.body_span,
                    span,
                );
                return Some(Chain::value(temp));
            }
        }
        if deref_count >= 2
            && self.ref_locals.contains(&recv.text)
            && self.is_wrapper_chain(&recv, span)
        {
            return Some(self.elem_chain(recv, span));
        }
        if deref_count >= 1
            && (self.is_pointer_chain(&recv, span) || self.is_deref_wrapper_chain(&recv, span))
        {
            return Some(self.elem_chain(recv, span));
        }
        Some(recv)
    }

    /// The value of `match v { Lookup::Match(m) => m, _ => continue }`: that of the first
    /// arm whose value has a chain, as every arm has the match's type and a diverging arm
    /// (`continue`, `bail!(..)`) has none. An arm yielding the single payload of its
    /// tuple-variant pattern yields that payload of `v`; an arm whose value names anything
    /// else its own pattern binds is skipped, since that binding is not visible outside it.
    fn match_value_chain(&mut self, node: AstNode<'_>) -> Option<Chain> {
        let scrutinee = node.child_by_field_id(field_ids().value)?;
        let body = node.child_by_field_id(field_ids().body)?;
        let mut matched: Option<Option<Chain>> = None;
        for arm in body.named_children() {
            let (Some(pat), Some(value)) = (
                arm.child_by_field_id(field_ids().pattern),
                arm.child_by_field_id(field_ids().value),
            ) else {
                continue;
            };
            let words = |text: &'_ str| -> Vec<String> {
                text.split(|ch: char| !(ch.is_alphanumeric() || ch == '_'))
                    .filter(|word| !word.is_empty())
                    .map(str::to_owned)
                    .collect()
            };
            let value_text = value.text(self.src);
            let root = words(value_text).into_iter().next().unwrap_or_default();
            if !words(pat.text(self.src)).contains(&root) {
                if let Some(chain) = self.chain(value) {
                    return Some(chain);
                }
                continue;
            }
            let Some(variant) = single_payload_variant(pat, &root, self.src) else {
                continue;
            };
            let outer = matched
                .get_or_insert_with(|| self.chain(scrutinee))
                .clone()?;
            let payload = match variant.as_str() {
                "Some" | "Ok" => Some(self.unwrap_chain(outer, self.span_of(arm))),
                "Err" | "None" => None,
                _ if !outer.optional => Some(Chain::value(format!("{}.{variant}#0", outer.text))),
                _ => None,
            };
            let Some(payload_chain) = payload else {
                continue;
            };
            if value_text.trim() == root {
                return Some(payload_chain);
            }
            let bound_root = local_binding_name(&root);
            if let Some(arm_chain) = self.chain(value)
                && let Some(suffix) = arm_chain
                    .text
                    .strip_prefix(&bound_root)
                    .filter(|rest| rest.starts_with('.'))
            {
                return Some(Chain {
                    text: format!("{}{suffix}", payload_chain.text),
                    ..arm_chain
                });
            }
        }
        None
    }

    /// The value of `if let Some(shared) = &self.shared { shared } else { return; }` or
    /// `if cond { a } else { b }`: returns the consequence's chain (peeling a single-payload
    /// `if let` binding when the consequence yields it), falling back to the `else` branch
    /// when the consequence diverges.
    fn if_value_chain(&mut self, node: AstNode<'_>) -> Option<Chain> {
        let consequence = node.child_by_field_id(field_ids().consequence);
        if let Some(cond) = node.child_by_field_id(field_ids().condition)
            && cond.kind_id() == kinds().let_condition
            && let (Some(pat), Some(scrutinee), Some(cons_block)) = (
                cond.child_by_field_id(field_ids().pattern),
                cond.child_by_field_id(field_ids().value),
                consequence,
            )
            && let Some(tail) = block_tail_expr(cons_block, self.src)
        {
            let tail_text = tail.text(self.src).trim();
            let root = tail_text
                .split(|ch: char| !(ch.is_alphanumeric() || ch == '_'))
                .find(|word| !word.is_empty())
                .unwrap_or_default();
            if !root.is_empty()
                && let Some(variant) = single_payload_variant(pat, root, self.src)
                && let Some(outer) = self.chain(scrutinee)
            {
                let payload = match variant.as_str() {
                    "Some" | "Ok" => Some(self.unwrap_chain(outer, self.span_of(node))),
                    "Err" | "None" => None,
                    _ if !outer.optional => {
                        Some(Chain::value(format!("{}.{variant}#0", outer.text)))
                    }
                    _ => None,
                };
                if let Some(payload_chain) = payload {
                    if tail_text == root {
                        return Some(payload_chain);
                    }
                    let bound_root = local_binding_name(root);
                    if let Some(arm_chain) = self.chain(tail)
                        && let Some(suffix) = arm_chain
                            .text
                            .strip_prefix(&bound_root)
                            .filter(|rest| rest.starts_with('.'))
                    {
                        return Some(Chain {
                            text: format!("{}{suffix}", payload_chain.text),
                            ..arm_chain
                        });
                    }
                }
            }
        }
        if let Some(cons_block) = consequence
            && let Some(chain) = self.chain(cons_block)
        {
            return Some(chain);
        }
        let alt = node.child_by_field_id(field_ids().alternative)?;
        let alt_body = alt.named_child(0)?;
        self.chain(alt_body)
    }

    /// Returns `true` when `node`'s first argument is `Result::ok`.
    fn is_result_ok_arg(&self, node: AstNode<'_>) -> bool {
        node.child_by_field_id(field_ids().arguments)
            .and_then(|args| args.named_child(0))
            .is_some_and(|arg| {
                matches!(
                    arg.text(self.src).trim(),
                    "Result::ok" | "std::result::Result::ok" | "core::result::Result::ok"
                )
            })
    }

    /// Normalizes a call expression into a chain.
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches method, scoped, and bare call chains"
    )]
    fn call_chain(&mut self, node: AstNode<'_>) -> Option<Chain> {
        let raw_func = peel_parens(node.child_by_field_id(field_ids().function)?);
        let func = strip_generic(raw_func);
        let type_args = self.lowered_turbofish_args(raw_func);
        let ks = kinds();
        let func_kind = func.kind_id();
        if func_kind == ks.field_expression {
            let fs = field_ids();
            let (Some(value), Some(field_node)) = two_fields(func, fs.value, fs.field) else {
                return None;
            };
            let method = field_node.text(self.src).to_owned();
            if method == "collect"
                && let Some(collected) = self.collect_turbofish_chain(raw_func, self.span_of(node))
            {
                return Some(collected);
            }
            if is_bool_predicate_method(&method) {
                return Some(Chain::value("bool".to_owned()));
            }
            if method == "to_string" {
                return Some(Chain::value("String".to_owned()));
            }
            let Some(recv) = self.chain(value) else {
                return is_fallible_bool_predicate(&method)
                    .then(|| Chain::value("bool".to_owned()));
            };
            let span = self.span_of(node);
            if method == "zip"
                && (recv.elem_of.is_some() || self.is_container_or_external_chain(&recv, span))
                && let Some(other) = self.first_arg_chain(node)
            {
                return Some(self.zip_chain(recv, other, span));
            }
            if ((matches!(method.as_str(), "map" | "and_then") && recv.optional)
                || (method == "and_then" && !recv.optional))
                && let Some(args) = node.child_by_field_id(field_ids().arguments)
                && let Some(mapped) = self.optional_map_chain(&recv, &method, args, span)
            {
                return Some(mapped);
            }
            if method == "map"
                && !recv.optional
                && self.is_container_or_external_chain(&recv, span)
                && let Some(args) = node.child_by_field_id(field_ids().arguments)
                && let Some(mapped) = self.map_tuple_chain(&recv, args, span)
            {
                return Some(mapped);
            }
            if method == "filter_map" && !recv.optional && self.is_result_ok_arg(node) {
                return Some(elem_adapter_chain(recv, &method, false));
            }
            if matches!(method.as_str(), "filter_map" | "find_map")
                && !recv.optional
                && self.is_container_or_external_chain(&recv, span)
                && let Some(args) = node.child_by_field_id(field_ids().arguments)
                && let Some(mapped) = self.filter_map_chain(&recv, &method, args, span)
            {
                return Some(mapped);
            }
            if method == "unwrap_or"
                && let Some(fallback) = self.first_arg_chain(node)
                && !fallback.text.is_empty()
                && fallback.text != "#unknown"
                && (recv.text == "#unknown"
                    || ((!recv.optional
                        && !recv.text.ends_with(')')
                        && self
                            .resolve_local_chain_type(&format!("{}{ELEM}", recv.text), span, 0)
                            .is_none()
                        || self.resolve_local_chain_type(&recv.text, span, 0).is_none())
                        && (self.is_in_repo_type(&fallback.text)
                            || self
                                .resolve_local_chain_type(&fallback.text, span, 0)
                                .is_some())))
            {
                return Some(fallback);
            }
            if matches!(method.as_str(), "get" | "get_mut")
                && !recv.optional
                && type_args.is_empty()
                && node
                    .child_by_field_id(field_ids().arguments)
                    .and_then(|args| args.named_child(0))
                    .is_some_and(|arg| arg.kind_id() == ks.range_expression)
            {
                return Some(Chain::optional_typed(recv.text, "Option"));
            }
            let has_turbofish = raw_func.kind_id() == ks.generic_function;
            let arg_count = node
                .child_by_field_id(field_ids().arguments)
                .map_or(0, AstNode::named_child_count);
            self.method_chain(recv, &method, &type_args, has_turbofish, arg_count, span)
        } else if func_kind == ks.scoped_identifier {
            self.scoped_call_chain(node, func)
        } else if func_kind == ks.identifier {
            let name = func.text(self.src);
            match name {
                "Some" => Some(Chain::optional_typed(
                    self.first_arg_chain(node)
                        .map_or_else(|| "#unknown".to_owned(), |inner| inner.text),
                    "Option",
                )),
                "Ok" => Some(Chain::optional_typed(
                    self.first_arg_chain(node)
                        .map_or_else(|| "#unknown".to_owned(), |inner| inner.text),
                    "Result",
                )),
                "Err" => Some(Chain::optional_typed("#unknown".to_owned(), "Result")),
                "Self" => self.scope.self_text.clone().map(Chain::value),
                _ if (self.low.resolve_block_type(name).is_some()
                    || self.low.ctx.is_type_name(name))
                    && !self.low.ctx.local_fns.contains(name) =>
                {
                    let resolved =
                        self.block_type_at(name, self.span_of(node))
                            .unwrap_or_else(|| {
                                self.low
                                    .ctx
                                    .internal_real_name(name)
                                    .unwrap_or(name)
                                    .to_owned()
                            });
                    Some(Chain::value(resolved))
                }
                _ => {
                    if let Some((ret_ty, is_fallible)) =
                        self.closure_returns.get(&local_binding_name(name)).cloned()
                    {
                        let span = self.span_of(node);
                        let temp = self.temp_name();
                        self.bind(
                            temp.clone(),
                            BindingSource::ExplicitType { type_name: ret_ty },
                            self.body_span,
                            span,
                        );
                        return Some(if is_fallible {
                            Chain::optional(temp)
                        } else {
                            Chain::value(temp)
                        });
                    }
                    if let Some(fn_ret) = self.local_fn_call_chain(name, self.span_of(node)) {
                        return Some(fn_ret);
                    }
                    if let Some((param, assoc)) =
                        self.low.ctx.assoc_return_fns.get(&(None, name.to_owned()))
                        && let Some(bound) = self
                            .scope
                            .assoc_bounds
                            .get(&(param.clone(), assoc.clone()))
                            .cloned()
                    {
                        let temp = self.temp_name();
                        self.bind(
                            temp.clone(),
                            BindingSource::ExplicitType { type_name: bound },
                            self.body_span,
                            self.span_of(node),
                        );
                        return Some(Chain::value(temp));
                    }
                    if let Some(real) = self.low.ctx.external_real_name(name) {
                        return Some(Chain::value(format!("{name}.{real}()")));
                    }
                    if let Some(qualified) = self
                        .low
                        .mod_fn_callee(&[], name)
                        .or_else(|| self.aliased_mod_fn(name))
                    {
                        return Some(Chain::value(format!("{qualified}()")));
                    }
                    let real = self.low.ctx.internal_real_name(name).unwrap_or(name);
                    Some(Chain::value(format!("{real}()")))
                }
            }
        } else {
            None
        }
    }

    /// Normalizes a path-qualified call expression (`Type::new(..)`, `super::foo(..)`) into a
    /// receiver chain.
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches slice/UFCS, wrapper ctors, and internal/external path roots"
    )]
    fn scoped_call_chain(&mut self, node: AstNode<'_>, func: AstNode<'_>) -> Option<Chain> {
        let segments = path_segments(func, self.src);
        let (name, raw_parents) = segments.split_last()?;
        let expanded_parents = self.expand_local_use_parents(raw_parents, self.span_of(node));
        let parents = expanded_parents.as_slice();
        if let Some(slice_ty) = slice_ufcs_type(func, self.src) {
            let temp = self.temp_name();
            self.bind(
                temp.clone(),
                BindingSource::ExplicitType {
                    type_name: slice_ty.to_owned(),
                },
                self.body_span,
                self.span_of(node),
            );
            return Some(Chain::value(format!("{temp}.{name}()")));
        }
        if let Some((ty_node, _trait_node)) = ufcs_type_and_trait(func) {
            let span = self.span_of(node);
            if let Some(qual) = self.ufcs_concrete_qualifier(ty_node, span) {
                if matches!(name.as_str(), "default" | "from" | "from_iter") {
                    return Some(Chain::value(qual));
                }
                return Some(Chain::value(format!("{qual}.{name}()")));
            }
        }
        if let Some(unwrapped) = self.std_wrapper_ctor_chain(parents, name, node) {
            return Some(unwrapped);
        }
        let root = self.low.resolve_root(parents);
        let self_text = self.scope.self_text.clone();
        if is_type_like(name) {
            return match root {
                PathRoot::Internal(Some(ty)) => Some(Chain::value(ty)),
                PathRoot::SelfType => self_text.map(Chain::value),
                PathRoot::External(crate_root) if !is_std_root(&crate_root) => {
                    Some(self.external_scoped_call_chain(node, crate_root, parents, name))
                }
                PathRoot::Internal(None) | PathRoot::External(_) | PathRoot::Unknown => None,
            };
        }
        match root {
            // `proto::Conn::new(io)` or `<SELF>::as_ref(..)`: resolve generic bounds and
            // associated-type paths just like `scoped_call`, and type `T::default()` directly
            // as `T` (so `#[derive(Default)]` types resolve).
            PathRoot::Internal(Some(ty)) => {
                let span = self.span_of(node);
                let qualifier = if let Some(assoc) = self.assoc_path_qualifier(parents) {
                    assoc
                } else if let Some(bounds) = self.scope.bounds.get(&ty).cloned()
                    && let Some(primary) = self
                        .scope
                        .generics
                        .get(&ty)
                        .and_then(Option::as_ref)
                        .filter(|bound| !bound.contains('#'))
                        .cloned()
                        .or_else(|| bounds.first().cloned())
                {
                    let temp = self.temp_name();
                    let binding = Binding::new(
                        temp.clone(),
                        BindingSource::ExplicitType { type_name: primary },
                        Some(self.callable_idx),
                        self.body_span,
                        span,
                    )
                    .with_bounds(bounds);
                    self.low.push_binding(binding);
                    temp
                } else {
                    match self.scope.generics.get(&ty) {
                        Some(Some(bound)) if !bound.contains('#') => bound.clone(),
                        Some(_) | None => {
                            let qual = self.type_chain_qualifier(parents, ty, span);
                            self.bind_in_repo_shadowed(qual, span)
                        }
                    }
                };
                if matches!(name.as_str(), "default" | "from" | "from_iter")
                    && !self.scope.generics.contains_key(&qualifier)
                {
                    return Some(Chain::value(qualifier));
                }
                Some(Chain::value(format!("{qualifier}.{name}()")))
            }
            // `super::escaped(..)`: use a `::`-free import alias so the core does not split
            // the root call segment on `::`.
            PathRoot::Internal(None) => {
                let span = self.span_of(node);
                let callee = self
                    .low
                    .ctx
                    .module_path_spec(parents, self.low.in_inline_mod)
                    .map_or_else(
                        || name.clone(),
                        |module| self.low.module_chain_callee(&module, name, span),
                    );
                Some(Chain::value(format!("{callee}()")))
            }
            PathRoot::SelfType => {
                let self_root = self.self_type_root();
                if matches!(name.as_str(), "default" | "from" | "from_iter") {
                    return Some(Chain::value(self_root));
                }
                Some(Chain::value(format!("{self_root}.{name}()")))
            }
            // `ignore::WalkBuilder::new(..)`: the whole path, as the call keeps it (see
            // `scoped_call`), not a function `new` of the crate root.
            PathRoot::External(crate_root) => {
                Some(self.external_scoped_call_chain(node, crate_root, parents, name))
            }
            PathRoot::Unknown => None,
        }
    }

    /// Normalizes an external path-qualified call (`Vec::from(x)`, `tool::cli::Builder::new()`)
    /// into a receiver chain.
    #[expect(
        clippy::too_many_lines,
        reason = "handles transmute, String/std-io chains, From/Default/enum ctors, and module paths"
    )]
    fn external_scoped_call_chain(
        &mut self,
        node: AstNode<'_>,
        crate_root: String,
        parents: &[String],
        name: &str,
    ) -> Chain {
        if is_std_root(&crate_root) && name == "transmute" {
            if let Some(raw_func) = node.child_by_field_id(field_ids().function)
                && let Some(dst_ty) = self.transmute_target_type(raw_func)
            {
                let temp = self.temp_name();
                self.low.push_typed_binding(
                    &temp,
                    &dst_ty,
                    self.callable_idx,
                    self.body_span,
                    self.span_of(node),
                );
                return Chain::value(temp);
            }
            if let Some(arg) = self.first_arg_chain(node) {
                return arg;
            }
        }
        if parents.last().map(String::as_str) == Some("String")
            && matches!(name, "from_utf8" | "from_utf16" | "from_utf8_lossy")
        {
            let temp = self.temp_name();
            self.bind(
                temp.clone(),
                BindingSource::ExplicitType {
                    type_name: "String".to_owned(),
                },
                self.body_span,
                self.span_of(node),
            );
            return if name == "from_utf8_lossy" {
                Chain::value(temp)
            } else {
                Chain::optional(temp)
            };
        }
        if let Some(chain) = self.std_io_scoped_call_chain(node, parents, name) {
            return chain;
        }
        // `Path::new(p)`, `String::with_capacity(n)`: a std type without elements to track.
        if matches!(name, "new" | "with_capacity")
            && let [ty] = parents
            && matches!(ty.as_str(), "String" | "Path" | "PathBuf" | "OsString")
            && !self.is_in_repo_type(ty)
        {
            return Chain::value(ty.clone());
        }
        if (matches!(name, "default" | "from" | "from_iter")
            || (is_type_like(name) && !is_std_root(&crate_root)))
            && let Some(ty) = parents.last()
            && is_type_like(ty)
            && !matches!(ty.as_str(), "Default" | "From" | "FromIterator" | "TryFrom")
            && (is_std_non_trait_type(ty) || !is_std_root(&crate_root))
        {
            let type_name = if is_std_non_trait_type(ty) {
                ty.clone()
            } else {
                let expanded = self.low.ctx.expand_external(parents);
                if expanded.len() >= 2
                    && !expanded.first().is_some_and(|first| is_std_root(first))
                    && let Some((last_ty, module)) = expanded.split_last()
                    && !module.is_empty()
                    && module.iter().all(|seg| !is_type_like(seg))
                {
                    self.low.external_type_text(module, last_ty)
                } else {
                    parents.join("::")
                }
            };
            self.low.note_external_root(&crate_root);
            let temp = self.temp_name();
            self.bind(
                temp.clone(),
                BindingSource::ExplicitType { type_name },
                self.body_span,
                self.span_of(node),
            );
            return Chain::value(temp);
        }
        self.low.note_external_root(&crate_root);
        let std_path = self.low.ctx.expand_external(parents);
        let std_spelled = std_path.first().is_some_and(|first| is_std_root(first));
        let qual = if is_std_root(&crate_root) || std_spelled {
            // `std::sync::OnceLock::new()`, `std::fs::read_to_string(..)`: named by the module
            // (and type) the path spells, as [`Self::external_scoped_qualifier`] does. A
            // path through an imported module (`use std::io; io::BufWriter::new(..)`) spells
            // the same one (RUST3-5).
            let spelled = if std_spelled {
                std_path.as_slice()
            } else {
                parents
            };
            let std_root = if std_spelled {
                spelled
                    .first()
                    .cloned()
                    .unwrap_or_else(|| crate_root.clone())
            } else {
                crate_root.clone()
            };
            if let [_, module @ .., last] = spelled
                && !module.is_empty()
                && module.iter().all(|seg| !is_type_like(seg))
                && is_type_like(last)
            {
                let module_path = format!("{std_root}::{}", module.join("::"));
                self.low
                    .module_chain_callee(&module_path, last, self.span_of(node))
            } else if parents.len() >= 2 && parents.iter().all(|seg| !is_type_like(seg)) {
                let callee =
                    self.low
                        .module_chain_callee(&parents.join("::"), name, self.span_of(node));
                return Chain::value(format!("{callee}()"));
            } else if is_std_root(&crate_root) {
                crate_root
            } else {
                parents.join("::")
            }
        } else {
            let expanded = self.low.ctx.expand_external(parents);
            if expanded.len() >= 2 && !expanded.first().is_some_and(|first| is_std_root(first)) {
                if expanded.iter().all(|seg| !is_type_like(seg)) {
                    let callee = self.low.module_chain_callee(
                        &expanded.join("::"),
                        name,
                        self.span_of(node),
                    );
                    return Chain::value(format!("{callee}()"));
                }
                if parents.len() >= 2
                    && let Some((ty, module)) = expanded.split_last()
                    && is_type_like(ty)
                    && !module.is_empty()
                    && module.iter().all(|seg| !is_type_like(seg))
                {
                    self.low
                        .module_chain_callee(&module.join("::"), ty, self.span_of(node))
                } else {
                    parents.join("::")
                }
            } else {
                parents.join("::")
            }
        };
        // `fs::write(p)` after `use std::fs;`: the root is the imported module, which only a
        // `::` path names (`fs.write()` would be a method of a value named `fs`).
        if let [module] = parents
            && qual == *module
            && !is_type_like(module)
        {
            return Chain::value(format!("{qual}::{name}()"));
        }
        Chain::value(format!("{qual}.{name}()"))
    }

    /// Normalizes std `fs`/`net` constructors (`TcpStream::connect`, `std::fs::metadata`)
    /// returning `io::Result<T>` when `T` implements an in-file workspace trait.
    fn std_io_scoped_call_chain(
        &mut self,
        node: AstNode<'_>,
        parents: &[String],
        name: &str,
    ) -> Option<Chain> {
        let ret_ty = if matches!(name, "connect" | "bind" | "open" | "create")
            && let Some(ty) = parents.last()
            && is_type_like(ty)
        {
            ty.as_str()
        } else if parents.last().map(String::as_str) == Some("fs") {
            match name {
                "metadata" | "symlink_metadata" => "Metadata",
                "read_dir" => "ReadDir",
                _ => return None,
            }
        } else {
            return None;
        };
        let trait_name = self.local_impl_trait_for(ret_ty)?;
        let temp = self.temp_name();
        self.bind(
            temp.clone(),
            BindingSource::ExplicitType {
                type_name: trait_name,
            },
            self.body_span,
            self.span_of(node),
        );
        Some(Chain::optional(temp))
    }

    /// Returns the lowered destination type of a `transmute::<Src, Dst>(..)` call when `Dst`
    /// is a concrete, non-external workspace type (or slice/container of one).
    fn transmute_target_type(&mut self, raw_func: AstNode<'_>) -> Option<Ty> {
        let ks = kinds();
        if raw_func.kind_id() != ks.generic_function {
            return None;
        }
        let args = raw_func.child_by_field_id(field_ids().type_arguments)?;
        let mut type_args = Vec::new();
        for arg in args.named_children() {
            let arg_kind = arg.kind_id();
            if arg_kind != ks.lifetime && arg_kind != ks.type_binding && !ks.is_literal(arg_kind) {
                type_args.push(arg);
            }
        }
        let dst = *type_args.get(1)?;
        let ty = self.lower_body_type(dst);
        (!ty.text.is_empty()
            && !ty.text.contains(['#', '(', ')', ' '])
            && !self.low.is_external(&ty.text))
        .then_some(ty)
    }

    /// Lowers the non-lifetime turbofish type arguments of `raw_func`
    /// (`e.cast::<ErrorImpl<E>>` -> `["ErrorImpl"]`) when every argument lowers to a clean,
    /// crate-local or primitive type name.
    fn lowered_turbofish_args(&mut self, raw_func: AstNode<'_>) -> Vec<String> {
        let ks = kinds();
        let mut out = Vec::new();
        if raw_func.kind_id() != ks.generic_function {
            return out;
        }
        let Some(args) = raw_func.child_by_field_id(field_ids().type_arguments) else {
            return out;
        };
        for arg in args.named_children() {
            let arg_kind = arg.kind_id();
            if arg_kind == ks.lifetime || arg_kind == ks.type_binding || ks.is_literal(arg_kind) {
                continue;
            }
            let mut ty_text = self.lower_body_type(arg).text;
            if self.remap.is_none()
                && !ty_text.is_empty()
                && !ty_text.contains(['#', '<', ' '])
                && !self.low.is_external(&ty_text)
                && let Some(with_args) = self.low.bound_args_text(arg, &ty_text, self.scope)
            {
                ty_text = with_args;
            }
            if ty_text.is_empty()
                || ty_text.contains(['#', '(', ')', ' '])
                || self.low.is_external(&ty_text)
            {
                return Vec::new();
            }
            out.push(ty_text);
        }
        out
    }

    /// Applies a method call to a receiver chain.
    #[expect(
        clippy::cognitive_complexity,
        clippy::too_many_lines,
        reason = "dispatches pointer/cell/wrapper/adapter/optional/element method chains"
    )]
    fn method_chain(
        &mut self,
        recv: Chain,
        method: &str,
        type_args: &[String],
        has_turbofish: bool,
        arg_count: usize,
        span: Span,
    ) -> Option<Chain> {
        if matches!(method, "as_ref" | "as_mut") {
            if self.is_pointer_chain(&recv, span) {
                let elem = self.elem_chain(recv, span);
                return Some(Chain::optional(elem.text));
            }
            if self.is_nonnull_chain(&recv, span) {
                return Some(self.elem_chain(recv, span));
            }
            // `Pin<&mut Self>::as_mut(&mut self) -> Pin<&mut Self>`, `Pin::as_ref`, and
            // `Pin::get_mut` preserve the pinned owner type rather than unwrapping `self#elem`.
            if arg_count == 0
                && !recv.optional
                && !self.has_local_owner_method(&recv, method, span)
                && self.is_pin_chain(&recv, span)
            {
                return Some(recv);
            }
        }
        if method == "get_mut"
            && arg_count == 0
            && !recv.optional
            && !self.has_local_owner_method(&recv, method, span)
            && self.is_pin_chain(&recv, span)
        {
            return Some(recv);
        }
        // `AtomicPtr<T>::load` / `swap` / `get_mut` / `into_inner` yield `*mut T` (or `&mut *mut T`),
        // so bind a `pointer` temporary whose `#elem` is `recv#elem` (`T`), making `*ptr` and
        // `ptr.as_ref()` resolve to `T`.
        if matches!(method, "load" | "swap" | "get_mut" | "into_inner")
            && !recv.optional
            && self.is_atomic_ptr_chain(&recv, span)
        {
            let elem = self.elem_chain(recv, span);
            let temp = self.temp_name();
            self.bind(
                temp.clone(),
                BindingSource::ExplicitType {
                    type_name: "pointer".to_owned(),
                },
                self.body_span,
                span,
            );
            self.bind(
                format!("{temp}{ELEM}"),
                BindingSource::FieldAccess { expr: elem.text },
                self.body_span,
                span,
            );
            return Some(Chain::value(temp));
        }
        // Pin-projection methods (`self.project()`, `self.project_ref()`) generated by
        // `#[pin_project]` / `pin_project!` macros expose the same fields as the receiver.
        if matches!(method, "project" | "project_ref")
            && arg_count == 0
            && !recv.optional
            && !self.has_local_owner_method(&recv, method, span)
        {
            return Some(recv);
        }
        // `Pin<&mut Option<T>>::as_pin_mut(self) -> Option<Pin<&mut T>>` and `as_pin_ref`
        // preserve the `Option<T>` receiver chain so `.unwrap()` / `if let Some(x)` unwraps `T`.
        if matches!(method, "as_pin_mut" | "as_pin_ref")
            && arg_count == 0
            && !self.has_local_owner_method(&recv, method, span)
        {
            return Some(recv);
        }
        if matches!(method, "get_unchecked" | "get_unchecked_mut")
            && !recv.optional
            && !self.has_local_owner_method(&recv, method, span)
        {
            return Some(self.elem_chain(recv, span));
        }
        if matches!(
            method,
            "split_first" | "split_last" | "split_first_mut" | "split_last_mut"
        ) && !recv.optional
            && !self.has_local_owner_method(&recv, method, span)
        {
            return Some(self.split_slice_chain(recv, span));
        }
        if matches!(method, "split_at" | "split_at_mut") && !recv.optional {
            return Some(self.split_at_slice_chain(recv, span));
        }
        if (matches!(
            method,
            "borrow" | "borrow_mut" | "into_inner" | "get_mut" | "get_or_init"
        ) && self.is_cell_chain(&recv, span))
            || (matches!(method, "get" | "replace") && self.is_copy_cell_chain(&recv, span))
        {
            return Some(self.elem_chain(recv, span));
        }
        // `obj.cell.borrow()` / `obj.cell.borrow_mut()` on a field whose type is not locally
        // resolved: prefer `obj.cell#elem` (e.g. `RefCell<T>` -> `T`) and fall back to `obj.cell`.
        if matches!(method, "borrow" | "borrow_mut")
            && !recv.optional
            && recv.text.contains('.')
            && !recv.text.ends_with(')')
            && self.resolve_local_chain_type(&recv.text, span, 0).is_none()
        {
            let temp = self.temp_name();
            self.bind(
                temp.clone(),
                BindingSource::OrFallback {
                    declared: Some(format!("{}{ELEM}", recv.text)),
                    fallback: Box::new(BindingSource::FieldAccess { expr: recv.text }),
                },
                self.body_span,
                span,
            );
            return Some(Chain::value(temp));
        }
        if matches!(method, "lock" | "read" | "write") {
            if self.is_lock_result_chain(&recv, span) {
                let elem = self.elem_chain(recv, span);
                return Some(Chain::optional_typed(elem.text, "LockResult"));
            }
            if self.is_direct_lock_chain(&recv, span) {
                return Some(self.elem_chain(recv, span));
            }
            // `obj.mu.lock()` on a field whose type is not locally resolved or is a crate-internal
            // lock (`crate::...::Mutex`/`RwLock`): prefer a workspace method return type, else
            // fall back to `obj.mu#elem` (`Mutex<T>` -> `T`).
            let is_internal_lock = !recv.optional
                && !recv.text.ends_with(')')
                && self
                    .resolve_local_chain_type(&recv.text, span, 0)
                    .is_some_and(|ty| self.is_internal_lock_type(&ty));
            if is_internal_lock
                || (method == "lock"
                    && !recv.optional
                    && recv.text.contains('.')
                    && !recv.text.ends_with(')')
                    && self.resolve_local_chain_type(&recv.text, span, 0).is_none())
            {
                let call_temp = self.call_return(&format!("{}.{method}()", recv.text), 1, span);
                let combined = self.temp_name();
                self.bind(
                    combined.clone(),
                    BindingSource::OrFallback {
                        declared: Some(call_temp),
                        fallback: Box::new(BindingSource::FieldAccess {
                            expr: format!("{}{ELEM}", recv.text),
                        }),
                    },
                    self.body_span,
                    span,
                );
                self.bind(
                    format!("{combined}{ELEM}"),
                    BindingSource::FieldAccess {
                        expr: combined.clone(),
                    },
                    self.body_span,
                    span,
                );
                return Some(Chain::value(combined));
            }
        }
        // `obj.cell.get()` (0-arg `Cell::get` on a cross-file field whose type is not locally
        // resolved): prefer a workspace `.get()` return type, else fall back to `obj.cell#elem`.
        if method == "get"
            && arg_count == 0
            && !recv.optional
            && recv.text.contains('.')
            && !recv.text.ends_with(')')
            && self.resolve_local_chain_type(&recv.text, span, 0).is_none()
        {
            let call_temp = self.call_return(&format!("{}.get()", recv.text), 1, span);
            let combined = self.temp_name();
            self.bind(
                combined.clone(),
                BindingSource::OrFallback {
                    declared: Some(call_temp),
                    fallback: Box::new(BindingSource::FieldAccess {
                        expr: format!("{}{ELEM}", recv.text),
                    }),
                },
                self.body_span,
                span,
            );
            return Some(Chain::value(combined));
        }
        if matches!(method, "as_ref" | "as_mut" | "deref" | "deref_mut")
            && (self.is_wrapper_chain(&recv, span)
                || (matches!(method, "as_ref" | "as_mut") && self.is_pointer_chain(&recv, span)))
            && !(matches!(method, "as_ref" | "as_mut")
                && self.has_local_owner_method(&recv, method, span))
        {
            if matches!(method, "as_ref" | "as_mut")
                && !self.is_pointer_chain(&recv, span)
                && !recv.text.is_empty()
                && !self
                    .resolve_local_chain_type(&recv.text, span, 0)
                    .is_some_and(|ty| {
                        let base = ty.split('<').next().unwrap_or(&ty);
                        ty.contains("#ext") || self.low.ctx.local_types.contains(base)
                    })
            {
                let call_expr = format!("{}.{method}()", recv.text);
                let call_temp = self.call_return(&call_expr, 0, span);
                let elem = self.elem_chain(recv, span);
                let combined = self.temp_name();
                self.bind(
                    combined.clone(),
                    BindingSource::OrFallback {
                        declared: Some(call_temp),
                        fallback: Box::new(BindingSource::FieldAccess { expr: elem.text }),
                    },
                    self.body_span,
                    span,
                );
                return Some(Chain::value(combined));
            }
            return Some(self.elem_chain(recv, span));
        }
        // Generic `P: AsRef<T>` / `P: Borrow<T>` or `impl AsRef<T>`: `.as_ref()` / `.borrow()`
        // yields the target type recorded in `recv#elem`.
        if matches!(method, "as_ref" | "as_mut" | "borrow" | "borrow_mut")
            && !recv.optional
            && !recv.text.ends_with(')')
            && let Some(ty) = self.resolve_local_chain_type(&recv.text, span, 0)
            && (ty.ends_with("#generic")
                || matches!(
                    ty.strip_suffix("#ext").unwrap_or(&ty).rsplit('.').next(),
                    Some("AsRef" | "AsMut" | "Borrow" | "BorrowMut")
                ))
            && self
                .resolve_local_chain_type(&format!("{}{ELEM}", recv.text), span, 0)
                .is_some_and(|elem| !elem.is_empty() && elem != "#unknown")
        {
            return Some(self.elem_chain(recv, span));
        }
        if matches!(method, "borrow" | "borrow_mut" | "to_owned")
            && !recv.optional
            && !recv.text.is_empty()
            && !self
                .resolve_local_chain_type(&recv.text, span, 0)
                .is_some_and(|ty| {
                    let base = ty
                        .split('<')
                        .next()
                        .unwrap_or(&ty)
                        .strip_suffix("#ext")
                        .unwrap_or(&ty)
                        .rsplit('.')
                        .next()
                        .unwrap_or(&ty);
                    ty.contains("#ext")
                        || is_std_non_trait_type(base)
                        || matches!(base, "slice" | "slice_u8" | "str" | "Option" | "Result")
                })
        {
            let call_expr = format!("{}.{method}()", recv.text);
            let call_temp = self.call_return(&call_expr, 0, span);
            let combined = self.temp_name();
            self.bind(
                combined.clone(),
                BindingSource::OrFallback {
                    declared: Some(call_temp),
                    fallback: Box::new(BindingSource::FieldAccess {
                        expr: recv.text.clone(),
                    }),
                },
                self.body_span,
                span,
            );
            return Some(Chain::value(combined));
        }
        let apply_identity = is_identity_method(method)
            && !(matches!(method, "as_ref" | "as_mut")
                && (!recv.optional && !self.is_option_or_external_chain(&recv, span)
                    || self.has_non_identity_method(&recv, method, span)));
        if apply_identity
            || self.is_self_return_method(&recv, method, span)
            || matches!(
                method,
                "map_err" | "inspect" | "inspect_err" | "transpose" | "or_else" | "or"
            )
            || (method == "by_ref"
                && (recv.elem_of.is_some()
                    || self
                        .resolve_local_chain_type(&recv.text, span, 0)
                        .is_none_or(|ty| self.low.is_external(&ty))))
        {
            return Some(recv);
        }
        if matches!(method, "keys" | "into_keys")
            && !recv.optional
            && let Some(key_chain) = Self::map_key_chain(&recv)
        {
            let temp = self.temp_name();
            self.bind(
                format!("{temp}{ELEM}"),
                BindingSource::FieldAccess {
                    expr: key_chain.text,
                },
                self.body_span,
                span,
            );
            return Some(Chain::value(temp));
        }
        if method == "flatten" && !recv.optional {
            // `m.values().flatten()`: the elements of each element (`m#elem#elem`), with the
            // flattened iterator itself typed by the core.
            let iter_text = format!("{}.flatten()", recv.text);
            let elem = self.elem_chain(recv.clone(), span);
            let inner = format!("{}{ELEM}", elem.text);
            if !(elem.optional || elem.text.is_empty() || elem.text.contains("#unknown")) {
                // Where the element's own elements are not typed in this file (a field of
                // a type declared elsewhere), the core tries them first; an element that
                // has none is an `Option`, which this model names by its payload.
                let flat_elem = if self.resolve_local_chain_type(&inner, span, 0).is_some() {
                    BindingSource::FieldAccess { expr: inner }
                } else {
                    BindingSource::OrFallback {
                        declared: Some(inner),
                        fallback: Box::new(BindingSource::FieldAccess { expr: elem.text }),
                    }
                };
                let temp = self.temp_name();
                self.bind(
                    temp.clone(),
                    BindingSource::FieldAccess { expr: iter_text },
                    self.body_span,
                    span,
                );
                self.bind(format!("{temp}{ELEM}"), flat_elem, self.body_span, span);
                let mut flat = Chain::value(temp.clone());
                flat.elem_of = Some(Box::new(Chain::value(temp)));
                return Some(flat);
            }
        }
        if matches!(method, "enumerate" | "iter_indices") {
            return Some(elem_adapter_chain(recv, method, true));
        }
        if is_slice_adapter_method(method) {
            let mut adapter = elem_adapter_chain(recv, method, false);
            adapter.slice_adapter = true;
            return Some(adapter);
        }
        let has_deref_iter = matches!(method, "iter" | "iter_mut")
            && !self.has_local_owner_method(&recv, method, span)
            && self
                .resolve_local_chain_type(&recv.text, span, 0)
                .is_some_and(|ty| {
                    let base = ty.split('<').next().unwrap_or(&ty);
                    self.low.iter_items.contains_key(base)
                });
        let skip_custom_iter_adapter = matches!(
            method,
            "iter" | "iter_mut" | "into_iter" | "values" | "values_mut" | "into_values"
        ) && recv.elem_of.is_none()
            && !has_deref_iter
            && !self.is_container_or_external_chain(&recv, span);
        if recv.optional
            && recv.opt_type.unwrap_or("Option") == "Option"
            && matches!(method, "iter" | "iter_mut" | "into_iter")
            && !recv.text.is_empty()
            && !recv.text.contains("#unknown")
        {
            return Some(self.iterated_option(recv, span));
        }
        if (is_elem_adapter_method(method)
            && !skip_custom_iter_adapter
            && (method != "take"
                || recv.elem_of.is_some()
                || self.is_option_or_external_chain(&recv, span)))
            || (method == "replace"
                && (recv.elem_of.is_some() || self.is_option_or_external_chain(&recv, span)))
        {
            return Some(elem_adapter_chain(recv, method, false));
        }
        if is_bool_predicate_method(method)
            || matches!(
                method,
                "is_some" | "is_none" | "is_ok" | "is_err" | "is_file" | "is_dir" | "is_symlink"
            )
        {
            return Some(Chain::value("bool".to_owned()));
        }
        if matches!(
            method,
            "load"
                | "swap"
                | "fetch_add"
                | "fetch_sub"
                | "fetch_and"
                | "fetch_nand"
                | "fetch_or"
                | "fetch_xor"
                | "fetch_max"
                | "fetch_min"
        ) && !recv.optional
            && let Some(prim) = self.atomic_primitive_type(&recv, span)
        {
            return Some(Chain::value(prim.to_owned()));
        }
        if matches!(
            method,
            "checked_add"
                | "checked_sub"
                | "checked_mul"
                | "checked_div"
                | "checked_rem"
                | "checked_neg"
                | "checked_shl"
                | "checked_shr"
                | "checked_duration_since"
        ) && !recv.optional
            && !self.has_local_owner_method(&recv, method, span)
        {
            return Some(Chain::optional_typed(recv.text, "Option"));
        }
        if let Some(opt) = self.std_option_method_chain(&recv, method, span) {
            return Some(opt);
        }
        if method == "upgrade" && !recv.optional {
            let elem = self.elem_chain(recv, span);
            return Some(Chain::optional(elem.text));
        }
        if matches!(method, "ok_or" | "ok_or_else")
            || (matches!(method, "context" | "with_context")
                && !self.has_local_owner_method(&recv, method, span))
        {
            return Some(if recv.optional {
                Chain::optional_typed(recv.text, "Result")
            } else {
                recv
            });
        }
        if method == "ok" {
            let inner = self.unwrap_chain(recv, span);
            return Some(Chain::optional_typed(inner.text, "Option"));
        }
        if is_unwrap_method(method) {
            return Some(self.unwrap_chain(recv, span));
        }
        if recv.optional {
            return self.optional_method_chain(recv, method, span);
        }
        if let Some(typed) = self.turbofish_option_chain(method, type_args, span) {
            return Some(typed);
        }
        if method == "as_str"
            && type_args.is_empty()
            && !recv.optional
            && self.is_string_chain(&recv, span)
            && !self.has_local_owner_method(&recv, method, span)
        {
            return Some(Chain::value("str".to_owned()));
        }
        if let Some(prim) = match method {
            "as_u64" => Some("u64"),
            "as_i64" => Some("i64"),
            "as_f64" => Some("f64"),
            "as_u32" => Some("u32"),
            "as_i32" => Some("i32"),
            "as_usize" => Some("usize"),
            "as_isize" => Some("isize"),
            "as_bool" => Some("bool"),
            _ => None,
        } && type_args.is_empty()
            && !self.has_local_owner_method(&recv, method, span)
            && self
                .resolve_local_chain_type(&recv.text, span, 0)
                .is_none_or(|ty| self.low.is_external(&ty))
        {
            return Some(Chain::optional_typed(prim.to_owned(), "Option"));
        }
        if is_elem_method(method)
            && !has_turbofish
            && type_args.is_empty()
            && (!matches!(method, "find" | "get_mut") || arg_count == 1)
            && (!matches!(
                method,
                "get"
                    | "get_mut"
                    | "first"
                    | "last"
                    | "pop"
                    | "remove"
                    | "swap_remove"
                    | "shift_remove"
                    | "find"
            ) || recv.elem_of.is_some()
                || self.is_container_or_external_chain(&recv, span))
            // RUST-4: a workspace type's own `get`/`pop`/`first` (`Cell<T>::get`) is that
            // method, whose declared result types the value; not a container access.
            && !self.has_local_owner_method(&recv, method, span)
            && !self.is_imported_workspace_generic(&recv, span)
        {
            if matches!(
                method,
                "get"
                    | "get_mut"
                    | "first"
                    | "last"
                    | "pop"
                    | "remove"
                    | "swap_remove"
                    | "shift_remove"
            ) && recv.elem_of.is_none()
                && !recv.optional
                && self.resolve_local_chain_type(&recv.text, span, 0).is_none()
                && self
                    .resolve_local_chain_type(&format!("{}{ELEM}", recv.text), span, 0)
                    .is_none()
            {
                let call_expr = format!("{}.{method}()", recv.text);
                let call_temp = self.call_return(&call_expr, 1, span);
                let elem = self.elem_chain(recv, span);
                let combined = self.temp_name();
                // The elements of the element (`HashMap<K, Vec<T>>::get` yields a `Vec<T>`,
                // whose elements are `T`), when the container nests; else the element itself.
                let nested_elem = format!("{}{ELEM}", elem.text);
                self.bind(
                    combined.clone(),
                    BindingSource::OrFallback {
                        declared: Some(call_temp),
                        fallback: Box::new(BindingSource::FieldAccess { expr: elem.text }),
                    },
                    self.body_span,
                    span,
                );
                self.bind(
                    format!("{combined}{ELEM}"),
                    BindingSource::OrFallback {
                        declared: Some(nested_elem),
                        fallback: Box::new(BindingSource::FieldAccess {
                            expr: combined.clone(),
                        }),
                    },
                    self.body_span,
                    span,
                );
                // `v.get(i)` / `v.pop()` is an `Option` of the element (`combined`), as the typed
                // branch below says; only `?`/`unwrap` peel it (`Vec::remove` returns the element).
                return Some(
                    if matches!(method, "get" | "get_mut" | "first" | "last" | "pop") {
                        Chain::optional(combined)
                    } else {
                        Chain::value(combined)
                    },
                );
            }
            let elem = self.elem_chain(recv, span);
            return Some(Chain::optional(elem.text));
        }
        if type_args.is_empty()
            && let Some(known) = self.std_method_result_chain(&recv, method, span)
        {
            return Some(known);
        }
        if (recv.text == "str" && is_std_string_method(method))
            || (recv.text == "String" && !self.is_in_repo_type("String"))
        {
            return None;
        }
        if recv.text.contains('.')
            && let Some(bound_ty) = self.generic_field_bound_type(&recv.text, span)
        {
            let temp = self.temp_name();
            self.bind(
                temp.clone(),
                BindingSource::ExplicitType {
                    type_name: bound_ty,
                },
                self.body_span,
                span,
            );
            return Some(Chain::value(if type_args.is_empty() {
                format!("{temp}.{method}()")
            } else {
                format!("{temp}.{method}<{}>()", type_args.join(", "))
            }));
        }
        if type_args.is_empty() {
            Some(Chain::value(format!("{}.{method}()", recv.text)))
        } else {
            Some(Chain::value(format!(
                "{}.{method}<{}>()",
                recv.text,
                type_args.join(", ")
            )))
        }
    }

    /// The value of `recv.method()` when `recv` is a std type whose method has a result the
    /// library fixes ([`std_returns::external_member_return`]): `s.trim()` is a `str`,
    /// `v.len()` a `usize`, `s.strip_prefix(p)` an `Option` of `str` (so `?` peels it). Only
    /// plain value results; iterators and element accessors keep their own tracking.
    fn std_method_result_chain(&self, recv: &Chain, method: &str, span: Span) -> Option<Chain> {
        if recv.optional || recv.elem_of.is_some() {
            return None;
        }
        // Types whose value carries no element the extractor tracks, so `Self` loses nothing.
        let scalar = |ty: &str| {
            (is_primitive(ty) && ty != "pointer")
                || matches!(ty, "String" | "Path" | "PathBuf" | "OsStr" | "OsString")
        };
        let ty = if scalar(&recv.text) {
            recv.text.clone()
        } else {
            let local = self.resolve_local_chain_type(&recv.text, span, 0)?;
            let generic_base = local.split('<').next().unwrap_or(&local);
            let base = generic_base.strip_suffix("#ext").unwrap_or(generic_base);
            base.rsplit(['.', ':']).next().unwrap_or(base).to_owned()
        };
        let container = matches!(
            ty.as_str(),
            "Vec" | "VecDeque" | "HashMap" | "HashSet" | "BTreeMap" | "BTreeSet"
        );
        if !(scalar(&ty) || container)
            || self.is_in_repo_type(&ty)
            || self.has_local_owner_method(recv, method, span)
        {
            return None;
        }
        let named = |ret: &'static str| {
            if ret == "Self" {
                ty.clone()
            } else {
                ret.to_owned()
            }
        };
        let plain = |ret: &str| {
            (is_primitive(ret) && ret != "pointer")
                || matches!(ret, "String" | "PathBuf" | "Path")
                || ret == "Self" && !container
        };
        match std_returns::external_member_return(true, &ty, method, 0)? {
            wrapper @ ("Option" | "Result") => {
                let peeled = std_returns::external_member_return(true, &ty, method, 1)?;
                plain(peeled).then(|| Chain::optional_typed(named(peeled), wrapper))
            }
            ret if plain(ret) => Some(Chain::value(named(ret))),
            _ => None,
        }
    }

    /// Recognizes std `Path`/`OsStr`/`str`/`fs` methods returning `Option<..>` or `io::Result<T>`
    /// (when `T` implements an in-file workspace trait) on external/std receivers.
    fn std_option_method_chain(&mut self, recv: &Chain, method: &str, span: Span) -> Option<Chain> {
        if recv.optional {
            return None;
        }
        let is_std_recv = self
            .resolve_local_chain_type(&recv.text, span, 0)
            .is_none_or(|ty| {
                self.low.is_external(&ty)
                    || matches!(ty.as_str(), "str" | "String" | "Path" | "PathBuf" | "OsStr")
            });
        if !is_std_recv {
            return None;
        }
        if let Some(io_ty) = match method {
            "read_dir" => Some("ReadDir"),
            "metadata" => Some("Metadata"),
            "modified" | "accessed" | "created" => Some("SystemTime"),
            _ => None,
        } {
            if let Some(trait_name) = self.local_impl_trait_for(io_ty) {
                let temp = self.temp_name();
                self.bind(
                    temp.clone(),
                    BindingSource::ExplicitType {
                        type_name: trait_name,
                    },
                    self.body_span,
                    span,
                );
                return Some(Chain::optional(temp));
            }
            if io_ty == "SystemTime" && !self.is_in_repo_type("SystemTime") {
                let temp = self.temp_name();
                self.bind(
                    temp.clone(),
                    BindingSource::ExplicitType {
                        type_name: "SystemTime".to_owned(),
                    },
                    self.body_span,
                    span,
                );
                return Some(Chain::optional(temp));
            }
        }
        if !matches!(
            method,
            "to_str"
                | "strip_prefix"
                | "strip_suffix"
                | "file_name"
                | "file_stem"
                | "extension"
                | "parent"
        ) {
            return None;
        }
        // On a value known to be a `Path`, the results are paths and `OsStr` components.
        let is_path = self
            .resolve_local_chain_type(&recv.text, span, 0)
            .is_some_and(|ty| {
                let generic_base = ty.split('<').next().unwrap_or(&ty);
                let base = generic_base.strip_suffix("#ext").unwrap_or(generic_base);
                matches!(
                    base.rsplit(['.', ':']).next().unwrap_or(base),
                    "Path" | "PathBuf"
                )
            });
        if is_path {
            return Some(match method {
                "strip_prefix" => Chain::optional_typed("Path".to_owned(), "Result"),
                "parent" => Chain::optional_typed("Path".to_owned(), "Option"),
                "to_str" => Chain::optional_typed("str".to_owned(), "Option"),
                _ => Chain::optional_typed("OsStr".to_owned(), "Option"),
            });
        }
        let inner = if matches!(method, "to_str" | "strip_prefix" | "strip_suffix") {
            "str"
        } else {
            "#unknown"
        };
        Some(Chain::optional_typed(inner.to_owned(), "Option"))
    }

    /// Returns the first in-file workspace trait implemented for `ty_name` (`impl Custom for ReadDir`).
    fn local_impl_trait_for(&self, ty_name: &str) -> Option<String> {
        self.low
            .ctx
            .impl_traits_by_owner
            .get(ty_name)?
            .iter()
            .find(|tr| {
                self.low.ctx.local_types.contains(tr.as_str()) || self.low.ctx.is_internal_alias(tr)
            })
            .cloned()
    }

    /// Handles turbofish typed-lookup/downcast methods (`slot.get::<T>()`, `val.downcast_ref::<T>()`),
    /// returning an optional chain typed as the single concrete workspace type argument `T`.
    fn turbofish_option_chain(
        &mut self,
        method: &str,
        type_args: &[String],
        span: Span,
    ) -> Option<Chain> {
        if method == "cast"
            && let [target] = type_args
            && !target.is_empty()
            && !target.contains(['#', '_', '<', ' '])
            && self.is_in_repo_type(target)
        {
            let temp = self.temp_name();
            self.bind(
                temp.clone(),
                BindingSource::ExplicitType {
                    type_name: "pointer".to_owned(),
                },
                self.body_span,
                span,
            );
            self.bind(
                format!("{temp}{ELEM}"),
                BindingSource::ExplicitType {
                    type_name: target.clone(),
                },
                self.body_span,
                span,
            );
            return Some(Chain::value(temp));
        }
        let is_unchecked = matches!(method, "downcast_ref_unchecked" | "downcast_mut_unchecked");
        if !is_unchecked && !matches!(method, "downcast_ref" | "downcast_mut") {
            return None;
        }
        let [raw_target] = type_args else {
            return None;
        };
        let target = strip_rust_lifetimes(raw_target);
        let base = target.split('<').next().unwrap_or(&target);
        if base.is_empty() || target.contains(['#', '_', ' ']) || !self.is_in_repo_type(base) {
            return None;
        }
        let temp = self.temp_name();
        self.bind(
            temp.clone(),
            BindingSource::ExplicitType { type_name: target },
            self.body_span,
            span,
        );
        if is_unchecked {
            Some(Chain::value(temp))
        } else {
            Some(Chain::optional(temp))
        }
    }

    /// RUST3-R3: the chain of an `Option` iterated (`opt.into_iter()`): an iterator of its
    /// payload, no longer an `Option`. What follows (`flatten`, `map`) is the iterator's,
    /// and `flatten` yields the payload's own elements, not the payload.
    fn iterated_option(&mut self, recv: Chain, span: Span) -> Chain {
        let temp = self.temp_name();
        let iterator = self
            .low
            .external_type_text(&["core".to_owned()], "Iterator");
        self.bind(
            temp.clone(),
            BindingSource::ExplicitType {
                type_name: iterator,
            },
            self.body_span,
            span,
        );
        self.bind(
            format!("{temp}{ELEM}{ELEM}"),
            BindingSource::FieldAccess {
                expr: format!("{}{ELEM}", recv.text),
            },
            self.body_span,
            span,
        );
        self.bind(
            format!("{temp}{ELEM}"),
            BindingSource::FieldAccess { expr: recv.text },
            self.body_span,
            span,
        );
        let mut iterated = Chain::value(temp.clone());
        iterated.elem_of = Some(Box::new(Chain::value(temp)));
        iterated
    }

    /// Handles method calls on an `optional` (`Option`/`LockResult`) chain.
    fn optional_method_chain(&mut self, recv: Chain, method: &str, span: Span) -> Option<Chain> {
        if recv.opt_type == Some("LockResult") && !is_result_combinator(method) {
            return Some(self.unwrap_chain(recv, span));
        }
        if recv.opt_type.unwrap_or("Option") == "Option" {
            if matches!(method, "filter" | "or_else" | "flatten") {
                return Some(recv);
            }
            if matches!(method, "map" | "and_then") {
                return Some(Chain::optional_typed("#unknown".to_owned(), "Option"));
            }
            if !is_std_option_method(method)
                && closure_param_index(method).is_none()
                && !is_result_combinator(method)
                && !is_unwrap_method(method)
                && !is_identity_method(method)
                && !matches!(method, "is_some" | "is_none" | "take")
            {
                return Some(Chain::optional_typed(recv.text, "Result"));
            }
        }
        if recv.opt_type == Some("Result")
            && !is_result_combinator(method)
            && !is_unwrap_method(method)
            && !is_identity_method(method)
            && closure_param_index(method).is_none()
            && !matches!(
                method,
                "is_ok"
                    | "is_err"
                    | "ok"
                    | "err"
                    | "map"
                    | "and_then"
                    | "map_err"
                    | "or_else"
                    | "or"
                    | "and"
                    | "flatten"
                    | "transpose"
                    | "inspect"
                    | "inspect_err"
                    | "copied"
                    | "cloned"
            )
        {
            return Some(recv);
        }
        None
    }

    /// Builds a synthetic collection temp for `a.zip(b)` whose element tuple slots `#0`/`#1`
    /// hold `a#elem` and `b#elem`.
    fn zip_chain(&mut self, left: Chain, right: Chain, span: Span) -> Chain {
        let temp = self.temp_name();
        // The zipped iterator itself (`a.iter().zip(b).any(..)`), typed by the core.
        if !left.optional && !left.text.is_empty() && left.text != "#unknown" {
            self.bind(
                temp.clone(),
                BindingSource::FieldAccess {
                    expr: format!("{}.zip()", left.text),
                },
                self.body_span,
                span,
            );
        }
        let left_elem = self.elem_chain(left, span);
        let right_elem = self.elem_chain(right, span);
        self.bind(
            format!("{temp}{ELEM}#0"),
            BindingSource::FieldAccess {
                expr: left_elem.text,
            },
            self.body_span,
            span,
        );
        self.bind(
            format!("{temp}{ELEM}#1"),
            BindingSource::FieldAccess {
                expr: right_elem.text,
            },
            self.body_span,
            span,
        );
        Chain::value(temp)
    }

    /// Propagates the output of a direct function/constructor argument passed to
    /// `Option::map`/`Option::and_then` (e.g. `.map(Type)`, `.and_then(Weak::upgrade)`,
    /// `.and_then(first_named_child)`).
    fn optional_fn_ref_chain(
        &mut self,
        recv: &Chain,
        method: &str,
        args: AstNode<'_>,
        span: Span,
    ) -> Option<Chain> {
        let ks = kinds();
        let first = args.named_child(0)?;
        let kind = first.kind_id();
        if kind != ks.identifier && kind != ks.scoped_identifier {
            return None;
        }
        let text = first.text(self.src).trim();
        let opt_ty = recv.opt_type.unwrap_or("Option");
        if method == "and_then" && (text == "Weak::upgrade" || text.ends_with("::Weak::upgrade")) {
            let unwrapped = self.unwrap_chain(recv.clone(), span);
            let elem = self.elem_chain(unwrapped, span);
            return Some(Chain::optional_typed(elem.text, "Option"));
        }
        let last_seg = text.rsplit("::").next().unwrap_or(text);
        if last_seg.starts_with(|ch: char| ch.is_ascii_uppercase())
            && self.is_in_repo_type(last_seg)
        {
            let temp = self.temp_name();
            self.bind(
                temp.clone(),
                BindingSource::ExplicitType {
                    type_name: last_seg.to_owned(),
                },
                self.body_span,
                span,
            );
            return Some(Chain::optional_typed(temp, opt_ty));
        }
        let ret_idx = u32::from(method == "and_then");
        if kind == ks.identifier {
            let first_span = self.span_of(first);
            let real = self.low.ctx.internal_real_name(text).unwrap_or(text);
            let is_fn_ref = !matches!(text, "Some" | "Ok" | "Err" | "None")
                && !self.pattern_names.contains(text)
                && !self.is_local_value(text, first_span)
                && (self.low.ctx.local_fns.contains(text)
                    || self.low.ctx.local_fns.contains(real)
                    || (self.low.ctx.is_internal_alias(text) && !is_type_like(real))
                    || self.is_local_fn_use(text, first_span));
            if is_fn_ref {
                let call_expr = self
                    .low
                    .mod_fn_callee(&[], text)
                    .or_else(|| self.aliased_mod_fn(text))
                    .map_or_else(|| format!("{text}()"), |qualified| format!("{qualified}()"));
                let temp = self.call_return(&call_expr, ret_idx, span);
                return Some(Chain::optional_typed(temp, opt_ty));
            }
        } else {
            let segments = path_segments(first, self.src);
            if let Some((last, parents)) = segments.split_last()
                && !is_type_like(last)
                && matches!(
                    self.low.ctx.resolve_path(parents),
                    PathRoot::Internal(_) | PathRoot::SelfType
                )
                && let Some(chain) = self.scoped_call_chain(first, first)
                && chain.text.ends_with("()")
            {
                let temp = self.call_return(&chain.text, ret_idx, span);
                return Some(Chain::optional_typed(temp, opt_ty));
            }
        }
        None
    }

    /// Propagates the closure output of `Option::map`/`Option::and_then` (and `Result`
    /// equivalents) into a typed optional chain, rewriting references to the closure parameter
    /// to a body-scoped temporary holding the unwrapped receiver.
    fn optional_map_chain(
        &mut self,
        recv: &Chain,
        method: &str,
        args: AstNode<'_>,
        span: Span,
    ) -> Option<Chain> {
        let ks = kinds();
        let Some(closure) = args
            .named_children()
            .find(|arg| arg.kind_id() == ks.closure_expression)
        else {
            return self.optional_fn_ref_chain(recv, method, args, span);
        };
        let body = closure.child_by_field_id(field_ids().body)?;
        let param_name = closure
            .child_by_field_id(field_ids().parameters)
            .and_then(|list| list.named_child(0))
            .and_then(|param| pattern_ident(param, self.src))
            .map(|name| local_binding_name(&name));
        let _: bool = self.closure_params(Some(recv), method, args);
        let out_chain = self.chain(body)?;
        if out_chain.text.is_empty() || out_chain.text == "#unknown" {
            return None;
        }
        let rewritten = if let Some(param) = param_name.as_deref()
            && (out_chain.text == param
                || out_chain
                    .text
                    .strip_prefix(param)
                    .is_some_and(|rest| rest.starts_with('.')))
        {
            let unwrapped = self.unwrap_chain(recv.clone(), span);
            let temp = self.temp_name();
            self.bind(
                temp.clone(),
                BindingSource::FieldAccess {
                    expr: unwrapped.text,
                },
                self.body_span,
                span,
            );
            if out_chain.text == param {
                temp
            } else {
                let tail = out_chain.text.get(param.len()..).unwrap_or_default();
                format!("{temp}{tail}")
            }
        } else {
            out_chain.text
        };
        let opt_ty = recv.opt_type.unwrap_or("Option");
        if method == "and_then" {
            if out_chain.optional {
                Some(Chain::optional_typed(
                    rewritten,
                    out_chain.opt_type.unwrap_or(opt_ty),
                ))
            } else {
                // The closure body already returns an `Option<U>` / `Result<U, E>` value
                // (e.g. a call expression whose return type is `Option<U>`); do not double-wrap.
                Some(Chain::value(rewritten))
            }
        } else {
            Some(Chain::optional_typed(rewritten, opt_ty))
        }
    }

    /// Propagates `.map(|pat| expr)` closure outputs (both single values and tuples) into a
    /// synthetic collection temp so chained combinators (`.collect()`, `.flat_map(|(a, b)| ..)`)
    /// know the mapped element type.
    /// Copies just-bound closure parameter sources into body-scoped temporaries so tuple-returning
    /// `.map(|(a, b)| (a, b.field))` chains remain resolvable outside the closure span.
    fn collect_closure_param_rewrites(
        &mut self,
        closure: AstNode<'_>,
        span: Span,
    ) -> Vec<(String, String)> {
        let mut rewrites = Vec::new();
        if let Some(params) = closure.child_by_field_id(field_ids().parameters) {
            let mut names = Vec::new();
            collect_pattern_idents(params, self.src, &mut names);
            for raw_name in names {
                let pname = local_binding_name(&raw_name);
                let source = self
                    .low
                    .hir
                    .bindings
                    .iter()
                    .rev()
                    .find(|binding| {
                        binding.name == pname
                            && binding.enclosing_callable == Some(self.callable_idx)
                    })
                    .map(|binding| binding.source.clone());
                if let Some(src) = source {
                    let p_temp = self.temp_name();
                    self.bind(p_temp.clone(), src, self.body_span, span);
                    rewrites.push((pname, p_temp));
                }
            }
        }
        rewrites
    }

    /// Tracks the mapped element type of an iterator `.map(Type::method)` or `.map(free_fn)` call.
    fn map_fn_path_chain(&mut self, recv: &Chain, args: AstNode<'_>, span: Span) -> Option<Chain> {
        let ks = kinds();
        if args.named_child_count() != 1 {
            return None;
        }
        let arg = args.named_child(0)?;
        let call_expr = if arg.kind_id() == ks.scoped_identifier {
            let segs = path_segments(arg, self.src);
            let [.., parent, method] = segs.as_slice() else {
                return None;
            };
            if !is_type_like(parent) {
                return None;
            }
            let elem = self.elem_chain(recv.clone(), span);
            let elem_temp = self.temp_name();
            self.bind(
                elem_temp.clone(),
                BindingSource::FieldAccess { expr: elem.text },
                self.body_span,
                span,
            );
            format!("{elem_temp}.{method}()")
        } else if arg.kind_id() == ks.identifier {
            let name = arg.text(self.src);
            if is_type_like(name) {
                return None;
            }
            format!("{name}()")
        } else {
            return None;
        };
        let temp = self.temp_name();
        self.bind(
            format!("{temp}{ELEM}"),
            BindingSource::CallReturn {
                expr: call_expr,
                return_index: 0,
            },
            self.body_span,
            span,
        );
        self.bind_mapped_temp(&temp, recv, span);
        let mut mapped = Chain::value(temp.clone());
        mapped.elem_of = Some(Box::new(Chain::value(temp)));
        Some(mapped)
    }

    /// Binds `temp`, the value of `recv.map(..)` whose elements the caller tracked under
    /// `temp#elem`, to that call, so the core types the adapter itself (`Iterator::map` gives
    /// an iterator) and a call on it (`.collect()`, `.count()`) has a receiver.
    fn bind_mapped_temp(&mut self, temp: &str, recv: &Chain, span: Span) {
        if recv.optional || recv.text.is_empty() || recv.text == "#unknown" {
            return;
        }
        self.bind(
            temp.to_owned(),
            BindingSource::FieldAccess {
                expr: format!("{}.map()", recv.text),
            },
            self.body_span,
            span,
        );
    }

    /// Tracks the mapped element type of an iterator `.map(|...| ...)` or `.map(Type::method)` call.
    fn map_tuple_chain(&mut self, recv: &Chain, args: AstNode<'_>, span: Span) -> Option<Chain> {
        let ks = kinds();
        let Some(closure) = args
            .named_children()
            .find(|arg| arg.kind_id() == ks.closure_expression)
        else {
            return self.map_fn_path_chain(recv, args, span);
        };
        let body = closure.child_by_field_id(field_ids().body)?;
        let _: bool = self.closure_params(Some(recv), "map", args);
        if body.kind_id() == ks.tuple_expression && body.named_child_count() > 0 {
            let param_rewrites = self.collect_closure_param_rewrites(closure, span);
            let temp = self.temp_name();
            let mut any = false;
            for (idx, elem_node) in body.named_children().take(MAX_TUPLE_ELEMS).enumerate() {
                if let Some(elem_chain) = self.chain(elem_node)
                    && !elem_chain.optional
                {
                    let expr_text = rewrite_param_prefix(elem_chain.text, &param_rewrites);
                    self.bind(
                        format!("{temp}{ELEM}#{idx}"),
                        BindingSource::FieldAccess { expr: expr_text },
                        self.body_span,
                        span,
                    );
                    any = true;
                }
            }
            if any {
                self.bind_mapped_temp(&temp, recv, span);
            }
            return any.then(|| {
                let mut mapped = Chain::value(temp.clone());
                mapped.elem_of = Some(Box::new(Chain::value(temp)));
                mapped
            });
        }
        let out_chain = self.chain(body)?;
        if out_chain.optional || out_chain.text == "#unknown" {
            return None;
        }
        let param_name = closure
            .child_by_field_id(field_ids().parameters)
            .and_then(|list| list.named_child(0))
            .and_then(|param| pattern_ident(param, self.src))
            .map(|name| local_binding_name(&name));
        let rewritten = if let Some(param) = param_name.as_deref()
            && (out_chain.text == param
                || out_chain
                    .text
                    .strip_prefix(param)
                    .is_some_and(|rest| rest.starts_with('.')))
        {
            let elem = self.elem_chain(recv.clone(), span);
            let elem_temp = self.temp_name();
            self.bind(
                elem_temp.clone(),
                BindingSource::FieldAccess { expr: elem.text },
                self.body_span,
                span,
            );
            if out_chain.text == param {
                elem_temp
            } else {
                let tail = out_chain.text.get(param.len()..).unwrap_or_default();
                format!("{elem_temp}{tail}")
            }
        } else {
            out_chain.text
        };
        let temp = self.temp_name();
        self.bind(
            format!("{temp}{ELEM}"),
            BindingSource::FieldAccess { expr: rewritten },
            self.body_span,
            span,
        );
        self.bind_mapped_temp(&temp, recv, span);
        let mut mapped = Chain::value(temp.clone());
        mapped.elem_of = Some(Box::new(Chain::value(temp)));
        Some(mapped)
    }

    /// The element of `recv.filter_map(|x| ..)` (or the value of `find_map`): what the closure
    /// returns, unwrapped from its `Option`, with the closure parameter replaced by `recv`'s
    /// element so the binding holds outside the closure.
    fn filter_map_chain(
        &mut self,
        recv: &Chain,
        method: &str,
        args: AstNode<'_>,
        span: Span,
    ) -> Option<Chain> {
        let ks = kinds();
        let closure = args
            .named_children()
            .find(|arg| arg.kind_id() == ks.closure_expression)?;
        let body = closure.child_by_field_id(field_ids().body)?;
        // A body rooted in the parameter (`|x| x.child()`) is read with the parameter bound;
        // any other body (`|id| table.get(id.idx())`) is read without binding it here, so the
        // ordinary closure walk binds the parameter once.
        let param_text = closure
            .child_by_field_id(field_ids().parameters)
            .and_then(|list| list.named_child(0))
            .and_then(|param_node| pattern_ident(param_node, self.src))?;
        let body_text = body.text(self.src);
        if body_text == param_text
            || body_text
                .strip_prefix(param_text.as_str())
                .is_some_and(|rest| rest.starts_with('.'))
        {
            let _: bool = self.closure_params(Some(recv), method, args);
        }
        let out_chain = self.chain(body)?;
        if out_chain.text.is_empty() || out_chain.text.contains("#unknown") {
            return None;
        }
        let param_name = closure
            .child_by_field_id(field_ids().parameters)
            .and_then(|list| list.named_child(0))
            .and_then(|param_node| pattern_ident(param_node, self.src))
            .map(|name| local_binding_name(&name));
        let text = match param_name.as_deref() {
            Some(param)
                if out_chain.text == param
                    || out_chain
                        .text
                        .strip_prefix(param)
                        .is_some_and(|rest| rest.starts_with('.')) =>
            {
                let elem = self.elem_chain(recv.clone(), span);
                let elem_temp = self.temp_name();
                self.bind(
                    elem_temp.clone(),
                    BindingSource::FieldAccess { expr: elem.text },
                    self.body_span,
                    span,
                );
                let tail = out_chain.text.get(param.len()..).unwrap_or_default();
                format!("{elem_temp}{tail}")
            }
            Some(param)
                if out_chain
                    .text
                    .split(['.', '(', '#'])
                    .next()
                    .is_some_and(|head| head == param) =>
            {
                return None;
            }
            _ => out_chain.text.clone(),
        };
        let value = self.unwrap_chain(Chain { text, ..out_chain }, span);
        if value.text.is_empty() || value.text.contains("#unknown") {
            return None;
        }
        if method == "find_map" {
            return Some(Chain::optional_typed(value.text, "Option"));
        }
        let temp = self.temp_name();
        self.bind(
            temp.clone(),
            BindingSource::FieldAccess {
                expr: format!("{}.filter_map()", recv.text),
            },
            self.body_span,
            span,
        );
        self.bind(
            format!("{temp}{ELEM}"),
            BindingSource::FieldAccess { expr: value.text },
            self.body_span,
            span,
        );
        let mut mapped = Chain::value(temp.clone());
        mapped.elem_of = Some(Box::new(Chain::value(temp)));
        Some(mapped)
    }

    /// Returns the chain of the first argument of a call.
    fn first_arg_chain(&mut self, call: AstNode<'_>) -> Option<Chain> {
        let args = call.child_by_field_id(field_ids().arguments)?;
        let first = args.named_child(0)?;
        self.chain(first)
    }

    /// Returns the chain for one element of the collection `recv`.
    fn elem_chain(&mut self, recv: Chain, span: Span) -> Chain {
        if recv.optional {
            return Chain::value(recv.text);
        }
        if self.external_self().as_deref() == Some(recv.text.as_str())
            && let Some(elem) = self.scope.self_elem.clone()
        {
            let temp = self.temp_name();
            self.bind(
                temp.clone(),
                BindingSource::ExplicitType { type_name: elem },
                self.body_span,
                span,
            );
            return Chain::value(temp);
        }
        if let Some(base) = recv.elem_of {
            if let Some(adapter_method) = recv
                .text
                .strip_suffix("()")
                .and_then(|head| head.rsplit('.').next())
                && self.is_custom_iter_method(&base, adapter_method, span)
            {
                return Chain::value(self.call_return(&recv.text, 2, span));
            }
            return self.elem_chain(*base, span);
        }
        if let Some(base) = recv.call_base {
            let temp = self.call_return(&base, 2, span);
            return Chain {
                text: temp,
                optional: false,
                opt_type: None,
                call_base: Some(base),
                elem_of: None,
                enumerated: false,
                slice_adapter: false,
            };
        }
        if recv.text.ends_with(')') {
            let temp = self.call_return(&recv.text, 2, span);
            return Chain {
                text: temp,
                optional: false,
                opt_type: None,
                call_base: Some(recv.text),
                elem_of: None,
                enumerated: false,
                slice_adapter: false,
            };
        }
        if self.external_self().as_deref() == Some(recv.text.as_str()) {
            return Chain::value(format!("self{ELEM}"));
        }
        if recv.text.contains('.') {
            let flat_elem = format!("{}{ELEM}", recv.text.replace('.', "#"));
            if self.low.has_callable_binding(self.callable_idx, &flat_elem) {
                return Chain::value(flat_elem);
            }
        }
        let direct = format!("{}{ELEM}", recv.text);
        let has_elem_binding = self.low.has_callable_binding(self.callable_idx, &direct);
        if !has_elem_binding
            && self.resolve_local_chain_type(&direct, span, 0).is_none()
            && self
                .resolve_local_chain_type(&recv.text, span, 0)
                .is_some_and(|ty| {
                    let base = ty
                        .split('<')
                        .next()
                        .unwrap_or(&ty)
                        .rsplit('.')
                        .next()
                        .unwrap_or(&ty);
                    !ty.is_empty()
                        && !ty.contains('#')
                        && !ty.starts_with("std.")
                        && !ty.starts_with("core.")
                        && !ty.starts_with("alloc.")
                        && !is_primitive(&ty)
                        && !is_std_non_trait_type(base)
                        && !is_map_type(base)
                        && !matches!(base, "pointer" | "slice" | "slice_u8" | "Option" | "Result")
                        && (base != "Vec" || self.is_in_repo_type("Vec"))
                })
        {
            return Chain::value(format!("{}.{ELEM}", recv.text));
        }
        Chain::value(direct)
    }

    /// Peels `Option`/`Result`/`Poll` from a chain (`?`, `unwrap`, `ready!`, `Some(x)` patterns).
    fn unwrap_chain(&mut self, chain: Chain, span: Span) -> Chain {
        if chain.optional {
            return Chain::value(chain.text);
        }
        if chain.call_base.is_some() {
            // Already unwrapped through `return_types[1]` (which peels `Poll`/`Result`/`Option`).
            return chain;
        }
        if let Some(base) = chain.elem_of {
            // `o.take()?` on an `Option` field: the element of the field.
            return self.elem_chain(*base, span);
        }
        if chain.text.ends_with(')') {
            let temp = self.call_return(&chain.text, 1, span);
            return Chain {
                text: temp,
                optional: false,
                opt_type: None,
                call_base: Some(chain.text),
                elem_of: None,
                enumerated: false,
                slice_adapter: false,
            };
        }
        let next_elem = format!("{}{ELEM}", chain.text);
        if chain.text.ends_with(ELEM)
            && self.resolve_local_chain_type(&next_elem, span, 0).is_none()
        {
            return chain;
        }
        Chain::value(next_elem)
    }

    /// Resolves a call to a locally-typed `Fn`/`FnMut`/`FnOnce`/`fn` value (`let res = func();`)
    /// into a synthetic temporary typed by its return-type slots.
    fn local_fn_call_chain(&mut self, name: &str, span: Span) -> Option<Chain> {
        let local_ty = self.resolve_local_chain_type(name, span, 0)?;
        let slots = fn_type_return(&local_ty)?;
        let full = slots.first()?.clone();
        if full.is_empty() || full == "#unknown" || full.ends_with("#generic") {
            return None;
        }
        let temp = self.temp_name();
        self.bind(
            temp.clone(),
            BindingSource::ExplicitType { type_name: full },
            self.body_span,
            span,
        );
        if let Some(peeled) = slots.get(1)
            && !peeled.is_empty()
            && peeled != "#unknown"
        {
            self.bind(
                format!("{temp}{ELEM}"),
                BindingSource::ExplicitType {
                    type_name: peeled.clone(),
                },
                self.body_span,
                span,
            );
        }
        if let Some(elem) = slots.get(2)
            && !elem.is_empty()
            && elem != "#unknown"
        {
            self.bind(
                format!("{temp}{ELEM}{ELEM}"),
                BindingSource::ExplicitType {
                    type_name: elem.clone(),
                },
                self.body_span,
                span,
            );
        }
        if let Some(err) = slots.get(3)
            && !err.is_empty()
            && err != "#unknown"
        {
            self.bind(
                format!("{temp}{ERR}"),
                BindingSource::ExplicitType {
                    type_name: err.clone(),
                },
                self.body_span,
                span,
            );
        }
        Some(Chain::value(temp))
    }

    /// Binds a temporary to `return_types[return_index]` of the call chain `call`.
    ///
    /// The core reads a non-first return type only for single-call expressions, so
    /// the receiver of the last call is bound to its own temporary first.
    fn call_return(&mut self, call: &str, return_index: u32, span: Span) -> String {
        let call_expr = match call.rsplit_once('.') {
            Some((prefix, method)) if prefix.contains('(') => {
                let temp = self.temp_name();
                self.bind(
                    temp.clone(),
                    BindingSource::FieldAccess {
                        expr: prefix.to_owned(),
                    },
                    self.body_span,
                    span,
                );
                format!("{temp}.{method}")
            }
            Some(_) | None => call.to_owned(),
        };
        let temp = self.temp_name();
        self.bind(
            temp.clone(),
            BindingSource::CallReturn {
                expr: call_expr,
                return_index,
            },
            self.body_span,
            span,
        );
        temp
    }

    /// Root of `self` chains: `self`, or the encoded type when `Self` is external
    /// (`impl AsDisplay for Path`), since the core types `self` as the impl owner.
    fn self_root(&self) -> String {
        self.external_self().unwrap_or_else(|| "self".to_owned())
    }

    /// Root of `Self::` chains, see [`Self::self_root`].
    fn self_type_root(&self) -> String {
        self.external_self().unwrap_or_else(|| "Self".to_owned())
    }

    /// Returns the type string of `Self` when it is not a crate-local type.
    fn external_self(&self) -> Option<String> {
        self.scope
            .self_text
            .as_ref()
            .filter(|text| {
                self.low.is_external(text)
                    || self
                        .scope
                        .owner
                        .as_deref()
                        .is_some_and(|owner| owner.starts_with("dyn "))
            })
            .cloned()
    }

    /// Returns a fresh synthetic binding name.
    fn temp_name(&mut self) -> String {
        self.temp_count = self.temp_count.saturating_add(1);
        format!("#t{}", self.temp_count)
    }

    /// Returns the type named by a struct expression or struct pattern path.
    fn struct_type(&self, name: AstNode<'_>) -> Option<String> {
        let segments = path_segments(name, self.src);
        let (last, parents) = segments.split_last()?;
        if let Some(parent) = parents.last()
            && is_type_like(parent)
        {
            return Some(self.resolve_type_word(parent));
        }
        Some(self.resolve_type_word(last))
    }

    /// Resolves `Self`, block-local types, and internal aliases in a single type name.
    fn resolve_type_word(&self, word: &str) -> String {
        if word == "Self" {
            return self
                .scope
                .self_text
                .clone()
                .unwrap_or_else(|| word.to_owned());
        }
        if let Some(qualified) = self.low.resolve_block_type(word) {
            return qualified.to_owned();
        }
        self.low
            .ctx
            .internal_real_name(word)
            .unwrap_or(word)
            .to_owned()
    }

    // ---- bindings ------------------------------------------------------------------

    /// Binds `name` to the value `chain` (plus its `#elem` companion).
    fn bind_value(&mut self, name: &str, chain: Chain, scope_span: Span, span: Span) {
        let bound_name = local_binding_name(name);
        if !chain.optional && matches!(chain.text.as_str(), "str" | "String" | "Option") {
            self.bind(
                bound_name,
                BindingSource::ExplicitType {
                    type_name: chain.text,
                },
                scope_span,
                span,
            );
            return;
        }
        if chain.optional {
            self.bind(
                bound_name.clone(),
                BindingSource::ExplicitType {
                    type_name: chain.opt_type.unwrap_or("Option").to_owned(),
                },
                scope_span,
                span,
            );
            self.bind(
                format!("{bound_name}{ELEM}"),
                BindingSource::FieldAccess { expr: chain.text },
                scope_span,
                span,
            );
            return;
        }
        let elem =
            if chain.text.ends_with(')') || chain.call_base.is_some() || chain.elem_of.is_some() {
                None
            } else {
                Some(format!("{}{ELEM}", chain.text))
            };
        self.bind(
            bound_name.clone(),
            BindingSource::FieldAccess {
                expr: chain.text.clone(),
            },
            scope_span,
            span,
        );
        let expr = elem.unwrap_or_else(|| self.elem_chain(chain.clone(), span).text);
        let companion = BindingSource::FieldAccess { expr };
        self.bind(format!("{bound_name}{ELEM}"), companion, scope_span, span);
        if !chain.text.ends_with(')')
            && chain.call_base.is_none()
            && chain.elem_of.is_none()
            && (self.is_map_chain(&chain, span)
                || self
                    .low
                    .has_callable_binding(self.callable_idx, &format!("{}{KEY}", chain.text))
                || chain.text.contains('.'))
        {
            self.bind(
                format!("{bound_name}{KEY}"),
                BindingSource::FieldAccess {
                    expr: format!("{}{KEY}", chain.text),
                },
                scope_span,
                span,
            );
        }
    }

    /// Binds a pattern with an explicit type annotation (`x: Foo`, `(a, b): (Foo, Bar)`).
    fn bind_typed_pattern(
        &mut self,
        pat: AstNode<'_>,
        ty_node: AstNode<'_>,
        scope_span: Span,
        span: Span,
    ) -> bool {
        if self.remap.is_some() {
            return false;
        }
        let ks = kinds();
        if let Some(name) = pattern_ident(pat, self.src) {
            let bound_name = local_binding_name(&name);
            let is_ref = ty_node.kind_id() == ks.reference_type;
            self.set_ref_local(bound_name.clone(), is_ref);
            if is_ref {
                let _: bool = self.val_locals.remove(&bound_name);
            } else {
                let _: bool = self.val_locals.insert(bound_name.clone());
            }
            let ty = self.lower_body_type(ty_node);
            self.low
                .push_typed_binding(&bound_name, &ty, self.callable_idx, scope_span, span);
            return true;
        }
        let inner_ty = if ty_node.kind_id() == ks.reference_type {
            ty_node
                .child_by_field_id(field_ids().type_kw)
                .unwrap_or(ty_node)
        } else {
            ty_node
        };
        if pat.kind_id() == ks.tuple_pattern && inner_ty.kind_id() == ks.tuple_type {
            let mut bound_any = false;
            for (sub_pat, sub_ty) in pat.named_children().zip(inner_ty.named_children()) {
                bound_any |= self.bind_typed_pattern(sub_pat, sub_ty, scope_span, span);
            }
            return bound_any;
        }
        false
    }

    /// The functions the value expression `value` names, each with the conditional arm it is
    /// named in: one for a fn item (`add`, `a::helper`), one per arm for an `if`/`else` or
    /// `match` all of whose arms are fn items. `None` for any other value.
    fn fn_value_targets(&mut self, value: AstNode<'_>) -> Option<Vec<(String, Option<Span>)>> {
        let ks = kinds();
        let fs = field_ids();
        let kind = value.kind_id();
        let mut arms = Vec::new();
        if kind == ks.if_expression {
            let consequence = value.child_by_field_id(fs.consequence)?;
            let alternative = value.child_by_field_id(fs.alternative)?.named_child(0)?;
            arms.push(consequence);
            arms.push(alternative);
        } else if kind == ks.match_expression {
            arms.extend(
                value
                    .child_by_field_id(fs.body)?
                    .named_children()
                    .filter(|arm| arm.kind_id() == ks.match_arm)
                    .filter_map(|arm| arm.child_by_field_id(fs.value)),
            );
        } else {
            return Some(vec![(self.fn_item_value_target(value)?, None)]);
        }
        let mut out = Vec::new();
        for arm in arms {
            let tail = if arm.kind_id() == ks.block {
                block_tail_expr(arm, self.src)?
            } else {
                arm
            };
            for (target, _) in self.fn_value_targets(tail)? {
                out.push((target, Some(self.span_of(arm))));
            }
        }
        (!out.is_empty()).then_some(out)
    }

    /// Lowers `let pat[: T] = value;`.
    #[expect(
        clippy::too_many_lines,
        reason = "handles typed, tuple, block-hoisted, and shadowed let bindings"
    )]
    fn let_binding(
        &mut self,
        node: AstNode<'_>,
        pat: AstNode<'_>,
        ty_node: Option<AstNode<'_>>,
        value_node: Option<AstNode<'_>>,
        scope_span: Span,
    ) {
        self.note_shared_local(pat, ty_node, value_node);
        if let Some(name) = pattern_ident(pat, self.src)
            && let Some(value) = value_node
            && (ty_node.is_some() || value.kind_id() != kinds().identifier)
            && let Some(targets) = self.fn_value_targets(value)
        {
            // `let g: fn(i32) -> i32 = add;`, `let op = if c { add } else { sub };`: a call
            // of the local calls the function it holds, one of them when arms differ.
            let node_span = self.span_of(node);
            for (target, arm) in targets {
                let mut binding = Binding::new(
                    local_binding_name(&name),
                    BindingSource::FunctionValue { target },
                    Some(self.callable_idx),
                    after(node_span, scope_span),
                    node_span,
                );
                binding.arm = arm;
                self.low.push_binding(binding);
            }
            return;
        }
        if let Some(ty_ast) = ty_node {
            let node_span = self.span_of(node);
            let after_span = after(node_span, scope_span);
            let end_span = Span::new(
                node_span.end_line,
                node_span.end_line,
                node_span.end_byte,
                node_span.end_byte,
            );
            if let Some(value) = value_node {
                let dst_ty = self.lower_body_type(ty_ast);
                let peeled_dst = dst_ty
                    .elem
                    .as_deref()
                    .map(|inner| inner.text.as_str())
                    .filter(|_| {
                        matches!(
                            dst_ty.text.rsplit(['.', ':']).next(),
                            Some("Result" | "Option")
                        )
                    });
                self.note_contextual_conversion(value, &dst_ty.text, peeled_dst);
            }
            if self.bind_typed_pattern(pat, ty_ast, after_span, end_span) {
                // When the explicit annotation has a wildcard element (`let v: Vec<_> = ...`),
                // fill in `v#elem` from the initializer chain.
                if let Some(name) = pattern_ident(pat, self.src)
                    && let Some(value) = value_node
                {
                    let bound_name = local_binding_name(&name);
                    let elem_name = format!("{bound_name}{ELEM}");
                    if self
                        .resolve_local_chain_type(&elem_name, after_span, 0)
                        .is_none_or(|ty| matches!(ty.as_str(), "#unknown" | "_"))
                        && let Some(init_chain) = self.chain(value)
                    {
                        let elem = self.elem_chain(init_chain, node_span);
                        if !elem.text.is_empty() && elem.text != "#unknown" {
                            self.bind(
                                elem_name,
                                BindingSource::FieldAccess { expr: elem.text },
                                after_span,
                                end_span,
                            );
                        }
                    }
                }
                return;
            }
        }
        let Some(value) = value_node else {
            return;
        };
        let ks = kinds();
        let val_kind = value.kind_id();
        if let Some(name) = pattern_ident(pat, self.src) {
            let bound_name = local_binding_name(&name);
            let is_ref = val_kind == ks.reference_expression
                || (val_kind == ks.identifier
                    && self
                        .ref_locals
                        .contains(&local_binding_name(value.text(self.src))));
            self.set_ref_local(bound_name.clone(), is_ref);
            let is_val = !is_ref
                && (val_kind == ks.struct_expression
                    || (val_kind == ks.unary_expression && value.text(self.src).starts_with('*'))
                    || (val_kind == ks.identifier
                        && self
                            .val_locals
                            .contains(&local_binding_name(value.text(self.src))))
                    || (val_kind == ks.call_expression
                        && value
                            .child_by_field_id(field_ids().function)
                            .is_some_and(|func| {
                                func.kind_id() == ks.identifier && {
                                    let fn_name = func.text(self.src);
                                    (is_type_like(fn_name) || self.low.ctx.is_type_name(fn_name))
                                        && !self.low.ctx.local_fns.contains(fn_name)
                                }
                            })));
            if is_val {
                let _: bool = self.val_locals.insert(bound_name);
            } else {
                let _: bool = self.val_locals.remove(&bound_name);
            }
        }
        if let Some(name) = pattern_ident(pat, self.src)
            && let Some(target) = self.fn_item_value_target(value)
        {
            // RUST-10: `let f = a::helper; f()` calls `a::helper`.
            let node_span = self.span_of(node);
            self.bind(
                local_binding_name(&name),
                BindingSource::FunctionValue { target },
                after(node_span, scope_span),
                node_span,
            );
            return;
        }
        if val_kind == ks.closure_expression {
            if let Some(name) = pattern_ident(pat, self.src) {
                let node_span = self.span_of(node);
                let bound_name = local_binding_name(&name);
                if let Some(ret_node) = value.child_by_field_id(field_ids().return_type) {
                    let ret_ty = self.lower_body_type(ret_node);
                    let short_ret = ret_ty.text.rsplit('.').next().unwrap_or(&ret_ty.text);
                    let is_fallible =
                        matches!(short_ret, "Option" | "Result") || short_ret.ends_with("Result");
                    if is_fallible
                        && let Some(inner) = ret_ty.elem.as_deref()
                        && !inner.text.is_empty()
                        && inner.text != "#unknown"
                    {
                        drop(
                            self.closure_returns
                                .insert(bound_name.clone(), (inner.text.clone(), true)),
                        );
                    } else if !ret_ty.text.is_empty() && ret_ty.text != "#unknown" {
                        drop(
                            self.closure_returns
                                .insert(bound_name.clone(), (ret_ty.text, false)),
                        );
                    } else {
                        // Unusable closure return type.
                    }
                }
                self.bind(
                    bound_name,
                    BindingSource::FunctionValue {
                        target: "<closure>".to_owned(),
                    },
                    after(node_span, scope_span),
                    node_span,
                );
            }
            return;
        }
        let pat_is_tuple = pat.kind_id() == ks.tuple_pattern;
        if pat_is_tuple && let Some(tuple_expr) = extract_tuple_expr(value, self.src) {
            let target_scope = after(self.span_of(node), scope_span);
            let node_span = self.span_of(node);
            let val_span = self.span_of(value);
            let from_nested_block = value.kind_id() != ks.tuple_expression;
            for sub_pat in pat.named_children() {
                let pos = tuple_pattern_position(pat, sub_pat, self.src);
                if let Some(sub_val) = tuple_expr.named_child(pos) {
                    let sub_chain = self
                        .chain(sub_val)
                        .map(|found| {
                            if from_nested_block {
                                self.hoist_block_local(found, val_span, target_scope, node_span)
                            } else {
                                found
                            }
                        })
                        .map(|found| self.unshadow(found, sub_pat, node_span));
                    self.bind_pattern(sub_pat, sub_chain, target_scope, node_span);
                }
            }
            return;
        }
        let target_scope = after(self.span_of(node), scope_span);
        let node_span = self.span_of(node);
        let val_span = self.span_of(value);
        let from_nested_block =
            val_kind == ks.block || val_kind == ks.if_expression || val_kind == ks.match_expression;
        let chain = self
            .chain(value)
            .map(|found| {
                if from_nested_block {
                    self.hoist_block_local(found, val_span, target_scope, node_span)
                } else {
                    found
                }
            })
            .map(|found| self.unshadow(found, pat, node_span));
        self.bind_pattern(pat, chain, target_scope, node_span);
        if pat_is_tuple && pat.named_child_count() == 2 {
            self.bind_channel_turbofish(pat, value, target_scope, node_span);
        }
    }

    /// Hoists a block-local root binding (`let (a, b) = { let tmp = ...; (tmp.x, tmp.y) };`)
    /// into a temporary scoped to `target_scope` so the outer binding can still resolve its type
    /// after the inner block ends.
    fn hoist_block_local(
        &mut self,
        chain: Chain,
        val_span: Span,
        target_scope: Span,
        span: Span,
    ) -> Chain {
        let (root, rest) = chain
            .text
            .split_once('.')
            .map_or((chain.text.as_str(), ""), |(head, tail)| (head, tail));
        if root.is_empty() || root.starts_with('#') || matches!(root, "self" | "Self") {
            return chain;
        }
        let is_block_local = self.low.hir.bindings.iter().rev().any(|binding| {
            binding.name == root
                && binding.scope_span.start_byte >= val_span.start_byte
                && binding.scope_span.end_byte <= val_span.end_byte
        });
        if !is_block_local {
            return chain;
        }
        let root_owned = root.to_owned();
        let rest_owned = rest.to_owned();
        let temp = self.temp_name();
        let mut hoisted = false;
        for suffix in ["", ELEM, "#wrapper"] {
            let prev_name = format!("{root_owned}{suffix}");
            let previous = self
                .low
                .hir
                .bindings
                .iter()
                .rev()
                .find(|binding| {
                    binding.name == prev_name
                        && binding.scope_span.start_byte >= val_span.start_byte
                        && binding.scope_span.end_byte <= val_span.end_byte
                })
                .map(|binding| binding.source.clone());
            if let Some(source) = previous {
                self.bind(format!("{temp}{suffix}"), source, target_scope, span);
                if suffix.is_empty() {
                    hoisted = true;
                }
            }
        }
        if !hoisted {
            return chain;
        }
        Chain {
            text: if rest_owned.is_empty() {
                temp
            } else {
                format!("{temp}.{rest_owned}")
            },
            ..chain
        }
    }

    /// Rewrites `let x = x.clone();`-style chains whose root is the name being bound:
    /// the root then names the previous `x`, which is copied into a temporary.
    fn unshadow(&mut self, chain: Chain, pat: AstNode<'_>, span: Span) -> Chain {
        let Some(raw_name) = pattern_ident(pat, self.src) else {
            return chain;
        };
        let name = local_binding_name(&raw_name);
        let (root, rest) = chain
            .text
            .split_once('.')
            .map_or((chain.text.as_str(), ""), |(head, tail)| (head, tail));
        if root != name {
            return chain;
        }
        let rest_owned = rest.to_owned();
        let temp = self.temp_name();
        for suffix in ["", ELEM, "#wrapper"] {
            let prev_name = format!("{name}{suffix}");
            let previous = self
                .low
                .hir
                .bindings
                .iter()
                .rev()
                .find(|binding| {
                    binding.name == prev_name
                        && binding.enclosing_callable == Some(self.callable_idx)
                })
                .map(|binding| binding.source.clone());
            if let Some(source) = previous {
                self.bind(format!("{temp}{suffix}"), source, self.body_span, span);
            }
        }
        let text = if rest_owned.is_empty() {
            temp
        } else {
            format!("{temp}.{rest_owned}")
        };
        Chain { text, ..chain }
    }

    /// Destructures a non-identifier function parameter pattern (`Struct { a, b }: Struct`,
    /// `(x, y): (A, B)`, `Wrap(inner): Wrap`) against its synthetic `#p<n>` binding.
    pub(crate) fn bind_param_pattern(
        &mut self,
        pat: AstNode<'_>,
        synth_name: &str,
        scope_span: Span,
        span: Span,
    ) {
        self.bind_pattern(
            pat,
            Some(Chain::value(synth_name.to_owned())),
            scope_span,
            span,
        );
    }

    /// Binds the identifiers of a pattern matched against `chain`.
    fn bind_pattern(
        &mut self,
        pat: AstNode<'_>,
        chain: Option<Chain>,
        scope_span: Span,
        span: Span,
    ) {
        let ks = kinds();
        let kind = pat.kind_id();
        if kind == ks.reference_pattern
            && let Some(inner_pat) = pat
                .named_children()
                .find(|child| child.kind_id() != ks.mutable_specifier)
            && inner_pat.kind_id() != ks.identifier
        {
            self.bind_pattern(inner_pat, chain, scope_span, span);
            return;
        }
        if kind == ks.struct_pattern {
            self.bind_struct_pattern(pat, chain.as_ref(), scope_span, span);
            return;
        }
        if kind == ks.match_pattern {
            if let Some(inner) = pat.named_child(0) {
                self.bind_pattern(inner, chain, scope_span, span);
            }
            return;
        }
        if kind == ks.or_pattern {
            for alt in pat.named_children() {
                self.bind_pattern(alt, chain.clone(), scope_span, span);
            }
            return;
        }
        if kind == ks.tuple_struct_pattern {
            self.bind_tuple_struct(pat, chain, scope_span, span);
            return;
        }
        let Some(value) = chain else {
            return;
        };
        if kind == ks.identifier
            || kind == ks.mut_pattern
            || kind == ks.ref_pattern
            || kind == ks.reference_pattern
        {
            if let Some(name) = pattern_ident(pat, self.src) {
                self.bind_value(&name, value, scope_span, span);
            }
        } else if kind == ks.tuple_pattern {
            self.bind_tuple_pattern(pat, value, scope_span, span);
        } else if kind == ks.slice_pattern {
            self.bind_slice_pattern(pat, &value, scope_span, span);
        } else if kind == ks.captured_pattern {
            if let Some(ident) = pat.named_child(0) {
                self.bind_pattern(ident, Some(value.clone()), scope_span, span);
            }
            if let Some(inner) = pat.named_child(1) {
                self.bind_pattern(inner, Some(value), scope_span, span);
            }
        } else {
            // Other pattern forms do not bind names.
        }
    }

    /// Binds `[x, y, rest @ ..]` slice patterns: element bindings receive `value#elem`, and
    /// `rest @ ..` subslice bindings receive `value`.
    fn bind_slice_pattern(
        &mut self,
        pat: AstNode<'_>,
        value: &Chain,
        scope_span: Span,
        span: Span,
    ) {
        let ks = kinds();
        for child in pat.named_children() {
            let child_kind = child.kind_id();
            if child_kind == ks.remaining_field_pattern {
                continue;
            }
            if child_kind == ks.captured_pattern
                && child
                    .named_children()
                    .any(|node| node.kind_id() == ks.remaining_field_pattern)
            {
                if let Some(name) = child.named_child(0).map(|ident| ident.text(self.src)) {
                    self.bind_value(name, value.clone(), scope_span, span);
                }
                continue;
            }
            let elem = self.elem_chain(value.clone(), span);
            self.bind_pattern(child, Some(elem), scope_span, span);
        }
    }

    /// Binds `(a, b)` tuple patterns for `.enumerate()`, map iteration `(key, val)`, and
    /// tuple-typed chains (`#0`, `#1`, ...).
    #[expect(
        clippy::too_many_lines,
        reason = "handles enumerated, map, slice-pair, call-return, and indexed tuple patterns"
    )]
    fn bind_tuple_pattern(&mut self, pat: AstNode<'_>, value: Chain, scope_span: Span, span: Span) {
        if value.enumerated {
            let inner = Chain {
                enumerated: false,
                ..value
            };
            for child in pat.named_children() {
                match tuple_pattern_position(pat, child, self.src) {
                    0 => {
                        if let Some(idx_name) = pattern_ident(child, self.src) {
                            self.bind(
                                local_binding_name(&idx_name),
                                BindingSource::ExplicitType {
                                    type_name: "usize".to_owned(),
                                },
                                scope_span,
                                span,
                            );
                        }
                    }
                    1 => {
                        let is_map_pair = child.kind_id() == kinds().tuple_pattern
                            && tuple_pattern_arity(child, self.src) == 2
                            && self.is_map_chain(&inner, span);
                        let bound = if is_map_pair {
                            inner.clone()
                        } else {
                            self.elem_chain(inner.clone(), span)
                        };
                        self.bind_pattern(child, Some(bound), scope_span, span);
                    }
                    _ => {}
                }
            }
            return;
        }
        let arity = tuple_pattern_arity(pat, self.src);
        if arity == 2 && self.is_map_chain(&value, span) {
            for child in pat.named_children() {
                match tuple_pattern_position(pat, child, self.src) {
                    0 => {
                        let key_chain = Self::map_key_chain(&value);
                        self.bind_pattern(child, key_chain, scope_span, span);
                    }
                    1 => {
                        let val_chain = self.elem_chain(value.clone(), span);
                        self.bind_pattern(child, Some(val_chain), scope_span, span);
                    }
                    _ => {}
                }
            }
            return;
        }
        if value.optional {
            return;
        }
        if arity == 2
            && let Some(recv_base) = value
                .text
                .strip_suffix(".as_slices()")
                .or_else(|| value.text.strip_suffix(".as_mut_slices()"))
        {
            for sub_pat in pat.named_children() {
                let pos = tuple_pattern_position(pat, sub_pat, self.src);
                if pos < 2
                    && let Some(name) = pattern_ident(sub_pat, self.src)
                {
                    let bound_name = local_binding_name(&name);
                    self.bind(
                        bound_name.clone(),
                        BindingSource::ExplicitType {
                            type_name: "slice".to_owned(),
                        },
                        scope_span,
                        span,
                    );
                    self.bind(
                        format!("{bound_name}{ELEM}"),
                        BindingSource::FieldAccess {
                            expr: format!("{recv_base}{ELEM}"),
                        },
                        scope_span,
                        span,
                    );
                }
            }
            return;
        }
        if value.text.ends_with(')') || value.call_base.is_some() {
            let call_str = value.call_base.as_deref().unwrap_or(&value.text).to_owned();
            for sub_pat in pat.named_children() {
                let pos = tuple_pattern_position(pat, sub_pat, self.src);
                if pos < MAX_TUPLE_ELEMS
                    && let Ok(slot_offset) = u32::try_from(pos)
                {
                    let slot = 4_u32.saturating_add(slot_offset);
                    let elem_temp = self.call_return(&call_str, slot, span);
                    self.bind(
                        format!("{elem_temp}{ELEM}"),
                        BindingSource::FieldAccess {
                            expr: elem_temp.clone(),
                        },
                        self.body_span,
                        span,
                    );
                    // `let (a, b) = pair()` with `pair() -> (Option<Node>, ..)`: `a` is the
                    // `Option` (wrapper slot) and its element the peeled slot; without a
                    // wrapper it is the element itself.
                    let wrapper_slot = u32::try_from(TUPLE_WRAPPER_SLOT)
                        .unwrap_or(u32::MAX)
                        .saturating_add(slot_offset);
                    let wrapper_temp = self.call_return(&call_str, wrapper_slot, span);
                    let value_temp = self.temp_name();
                    self.bind(
                        value_temp.clone(),
                        BindingSource::OrFallback {
                            declared: Some(wrapper_temp),
                            fallback: Box::new(BindingSource::FieldAccess {
                                expr: elem_temp.clone(),
                            }),
                        },
                        self.body_span,
                        span,
                    );
                    self.bind(
                        format!("{value_temp}{ELEM}"),
                        BindingSource::FieldAccess { expr: elem_temp },
                        self.body_span,
                        span,
                    );
                    self.bind_pattern(sub_pat, Some(Chain::value(value_temp)), scope_span, span);
                }
            }
            return;
        }
        let tuple_base = if value.text.starts_with("#t")
            && !self.has_local_binding(&format!("{}#0", value.text))
        {
            if let Some(BindingSource::FieldAccess { expr }) = self
                .low
                .hir
                .bindings
                .iter()
                .rev()
                .find(|binding| {
                    binding.name == value.text
                        && binding.enclosing_callable == Some(self.callable_idx)
                })
                .map(|binding| &binding.source)
            {
                expr.clone()
            } else {
                return;
            }
        } else if let Some(BindingSource::FieldAccess { expr }) = self
            .low
            .hir
            .bindings
            .iter()
            .rev()
            .find(|binding| {
                binding.name == value.text && binding.enclosing_callable == Some(self.callable_idx)
            })
            .map(|binding| &binding.source)
        {
            expr.clone()
        } else {
            let base_ident = value.text.trim_end_matches(ELEM).trim_end_matches(ELEM);
            if !base_ident.contains(['.', '(', '#'])
                && let Some(BindingSource::FieldAccess { expr }) = self
                    .low
                    .hir
                    .bindings
                    .iter()
                    .rev()
                    .find(|binding| {
                        binding.name == base_ident
                            && binding.enclosing_callable == Some(self.callable_idx)
                    })
                    .map(|binding| &binding.source)
            {
                expr.clone()
            } else {
                value.text
            }
        };
        for sub_pat in pat.named_children() {
            let pos = tuple_pattern_position(pat, sub_pat, self.src);
            let elem_chain = Chain::value(format!("{tuple_base}#{pos}"));
            self.bind_pattern(sub_pat, Some(elem_chain), scope_span, span);
        }
    }

    /// Binds `Some(x)`, `Ok(x)` and `Enum::Variant(a, b)` patterns.
    #[expect(
        clippy::too_many_lines,
        reason = "handles Option/Result/Either and general enum tuple-struct patterns"
    )]
    fn bind_tuple_struct(
        &mut self,
        pat: AstNode<'_>,
        value: Option<Chain>,
        scope_span: Span,
        span: Span,
    ) {
        let Some(type_node) = pat.child_by_field_id(field_ids().type_kw) else {
            return;
        };
        let segments = path_segments(type_node, self.src);
        let Some((variant, enum_parents)) = segments.split_last() else {
            return;
        };
        let pat_text = pat.text(self.src);
        let pat_start = pat.span().start_byte;
        let open_rel = pat_text.find('(');
        let mut fallback_pos: u32 = 0;
        for idx in 0..pat.named_child_count() {
            let Some(child) = pat.named_child(idx) else {
                continue;
            };
            if self.span_of(child).start_byte == self.span_of(type_node).start_byte {
                continue;
            }
            let position = open_rel
                .and_then(|open| {
                    let rel =
                        usize::try_from(child.span().start_byte.checked_sub(pat_start)?).ok()?;
                    let prefix = pat_text.get(open.saturating_add(1)..rel)?;
                    u32::try_from(split_top_level(prefix, ',').len().saturating_sub(1)).ok()
                })
                .unwrap_or(fallback_pos);
            let is_either = enum_parents.is_empty()
                || enum_parents.last().map(String::as_str) == Some("Either");
            match variant.as_str() {
                "Some" | "Ok" => {
                    let inner = value.map(|val| self.unwrap_chain(val, span));
                    self.bind_pattern(child, inner, scope_span, span);
                    return;
                }
                "Left" if is_either => {
                    let inner = value.map(|val| self.unwrap_chain(val, span));
                    self.bind_pattern(child, inner, scope_span, span);
                    return;
                }
                "Err" => {
                    if let Some(val) = value.as_ref() {
                        self.bind_err_variant(child, val, scope_span, span);
                    }
                    return;
                }
                "Right" if is_either => {
                    if let Some(val) = value.as_ref() {
                        self.bind_err_variant(child, val, scope_span, span);
                    }
                    return;
                }
                "None" => return,
                _ => {}
            }
            let has_internal_enum = !enum_parents.is_empty()
                && matches!(
                    self.low.resolve_root(enum_parents),
                    PathRoot::Internal(Some(_)) | PathRoot::SelfType
                );
            let use_value = value.as_ref().is_some_and(|val| {
                if val.optional {
                    return false;
                }
                if val.text.starts_with("#t") && !has_internal_enum {
                    return self
                        .low
                        .find_binding_in_scope(self.callable_idx, &val.text, span)
                        .is_some_and(|binding| {
                            matches!(
                                binding.source,
                                BindingSource::CallReturn {
                                    expr: _,
                                    return_index: _,
                                }
                            )
                        });
                }
                !self
                    .resolve_local_chain_type(&val.text, span, 0)
                    .is_some_and(|ty| ty.contains('#'))
                    && (!has_internal_enum
                        || val.text.contains('.')
                        || val.text.ends_with(')')
                        || self.resolve_local_chain_type(&val.text, span, 0).is_some())
            });
            let explicit_enum_base = if enum_parents.is_empty() {
                None
            } else {
                match self.low.resolve_root(enum_parents) {
                    PathRoot::Internal(Some(ty)) => {
                        Some(self.type_chain_qualifier(enum_parents, ty, span))
                    }
                    PathRoot::SelfType => self.scope.self_text.clone(),
                    PathRoot::External(_)
                        if enum_parents.last().is_some_and(|seg| is_type_like(seg)) =>
                    {
                        let full = self.low.ctx.expand_external(enum_parents);
                        if !full.first().is_some_and(|root| is_std_root(root))
                            && let Some((real, module)) = full.split_last()
                        {
                            let ext_ty = self.low.external_type_text(module, real);
                            let temp = self.temp_name();
                            self.bind(
                                temp.clone(),
                                BindingSource::ExplicitType { type_name: ext_ty },
                                self.body_span,
                                span,
                            );
                            Some(temp)
                        } else {
                            None
                        }
                    }
                    PathRoot::Internal(None) | PathRoot::External(_) | PathRoot::Unknown => None,
                }
            };
            let base = if use_value {
                value.as_ref().map(|val| val.text.clone())
            } else if explicit_enum_base.is_some() {
                explicit_enum_base.clone()
            } else {
                value
                    .as_ref()
                    .filter(|val| !val.optional)
                    .map(|val| val.text.clone())
            };
            if let Some(base_text) = base {
                let is_tuple_struct = enum_parents.is_empty()
                    && (self
                        .low
                        .find_type(variant)
                        .is_some_and(|decl| decl.kind == TypeKind::Struct)
                        || (base_text == "self"
                            && self
                                .scope
                                .owner
                                .as_deref()
                                .and_then(|owner| owner.rsplit('.').next())
                                == Some(variant.as_str()))
                        || self
                            .resolve_local_chain_type(&base_text, span, 0)
                            .as_deref()
                            .is_some_and(|ty| ty.split('<').next() == Some(variant.as_str())));
                let field_expr = if is_tuple_struct {
                    format!("{base_text}.{position}")
                } else {
                    format!("{base_text}.{variant}#{position}")
                };
                if use_value
                    && !is_tuple_struct
                    && self.resolve_local_chain_type(&base_text, span, 0).is_none()
                    && let Some(enum_base) = explicit_enum_base
                    && enum_base != base_text
                    && let Some(ident) = pattern_ident(child, self.src)
                {
                    let bound_name = local_binding_name(&ident);
                    let fallback_expr = format!("{enum_base}.{variant}#{position}");
                    self.bind(
                        bound_name.clone(),
                        BindingSource::OrFallback {
                            declared: Some(field_expr.clone()),
                            fallback: Box::new(BindingSource::FieldAccess {
                                expr: fallback_expr.clone(),
                            }),
                        },
                        scope_span,
                        span,
                    );
                    self.bind(
                        format!("{bound_name}{ELEM}"),
                        BindingSource::OrFallback {
                            declared: Some(format!("{field_expr}{ELEM}")),
                            fallback: Box::new(BindingSource::FieldAccess {
                                expr: format!("{fallback_expr}{ELEM}"),
                            }),
                        },
                        scope_span,
                        span,
                    );
                } else {
                    self.bind_pattern(child, Some(Chain::value(field_expr)), scope_span, span);
                }
            }
            fallback_pos = fallback_pos.saturating_add(1);
        }
    }

    /// Binds the secondary (`Err`/`Right`) payload of a `Result<T, E>` or `Either<L, R>` pattern.
    fn bind_err_variant(&mut self, child: AstNode<'_>, val: &Chain, scope_span: Span, span: Span) {
        if val.optional || val.elem_of.is_some() {
            return;
        }
        let err_chain = if val.text.ends_with(')') {
            Chain::value(self.call_return(&val.text, 3, span))
        } else {
            let direct = format!("{}{ERR}", val.text);
            if self.resolve_local_chain_type(&direct, span, 0).is_some() {
                Chain::value(direct)
            } else {
                Chain::value(format!("{}.{ERR}", val.text))
            }
        };
        // Custom `*Result` aliases (`IResult<I, O, E>`, `PResult<OM, I, O, E>`) record `E`
        // directly in `return_types[3]`; unwrap a nested `Err::Error(e)` / `Err::Failure(e)`
        // wrapper pattern so `e` binds to `err_chain` instead of `Err.Error#0` (`E#generic`).
        if child.kind_id() == kinds().tuple_struct_pattern
            && let Some(inner_ty) = child.child_by_field_id(field_ids().type_kw)
            && let [.., enum_name, variant] = path_segments(inner_ty, self.src).as_slice()
            && enum_name == "Err"
            && matches!(variant.as_str(), "Error" | "Failure")
            && let Some(payload) = child
                .named_children()
                .find(|sub| self.span_of(*sub).start_byte != self.span_of(inner_ty).start_byte)
        {
            self.bind_pattern(payload, Some(err_chain), scope_span, span);
            return;
        }
        self.bind_pattern(child, Some(err_chain), scope_span, span);
    }

    /// Binds `Variant { a, b: pat, .. }` and `Struct { a, .. }` patterns.
    fn bind_struct_pattern(
        &mut self,
        pat: AstNode<'_>,
        value: Option<&Chain>,
        scope_span: Span,
        span: Span,
    ) {
        if value.is_some_and(|chain| chain.optional) {
            return;
        }
        let Some(type_node) = pat.child_by_field_id(field_ids().type_kw) else {
            return;
        };
        let base = if let Some(chain) = value {
            if self
                .resolve_local_chain_type(&chain.text, span, 0)
                .is_some()
            {
                chain.text.clone()
            } else {
                self.struct_type(type_node)
                    .unwrap_or_else(|| chain.text.clone())
            }
        } else {
            let Some(ty_name) = self.struct_type(type_node) else {
                return;
            };
            ty_name
        };
        let segments = path_segments(type_node, self.src);
        let prefix = if let [.., parent, variant] = segments.as_slice()
            && is_type_like(parent)
        {
            format!("{variant}#")
        } else {
            String::new()
        };
        let ks = kinds();
        for_each_named_child(pat, |field_pat| {
            let fp_kind = field_pat.kind_id();
            if fp_kind == ks.shorthand_field_identifier
                || fp_kind == ks.mut_pattern
                || fp_kind == ks.ref_pattern
                || fp_kind == ks.reference_pattern
            {
                if let Some(field_text) = pattern_ident(field_pat, self.src) {
                    let field_chain = Chain::value(format!("{base}.{prefix}{field_text}"));
                    self.bind_value(&field_text, field_chain, scope_span, span);
                }
                return;
            }
            if fp_kind != ks.field_pattern {
                return;
            }
            if let Some(field_name) = field_pat.child_by_field_id(field_ids().name) {
                let field_text = field_name.text(self.src).to_owned();
                let field_chain = Chain::value(format!("{base}.{prefix}{field_text}"));
                match field_pat.child_by_field_id(field_ids().pattern) {
                    Some(sub) => self.bind_pattern(sub, Some(field_chain), scope_span, span),
                    None => self.bind_value(&field_text, field_chain, scope_span, span),
                }
            } else if let Some(sub) = field_pat.child_by_field_id(field_ids().pattern)
                && let Some(field_text) = pattern_ident(sub, self.src)
            {
                let field_chain = Chain::value(format!("{base}.{prefix}{field_text}"));
                self.bind_value(&field_text, field_chain, scope_span, span);
            } else {
                // Unrecognized field pattern form.
            }
        });
    }

    /// Binds an uninitialized local (`let mut x; x = expr;`) from its assignment RHS.
    fn assignment_binding(&mut self, node: AstNode<'_>) {
        let fs = field_ids();
        let (Some(left), Some(right)) = two_fields(node, fs.left, fs.right) else {
            return;
        };
        if left.kind_id() != kinds().identifier {
            return;
        }
        let name = left.text(self.src);
        let bound_name = local_binding_name(name);
        if let Some(targets) = self.fn_value_targets(right) {
            // `g = sub;`: from here on `g()` calls `sub`; assigned in a branch or loop, it
            // may still hold what it held before (`Binding::arm`).
            let span = self.span_of(node);
            let ks = kinds();
            let mut arm = None;
            let mut inner = node;
            while let Some(outer) = inner.parent() {
                let kind = outer.kind_id();
                if kind == ks.function_item || kind == ks.closure_expression {
                    break;
                }
                if kind == ks.if_expression
                    || kind == ks.match_arm
                    || kind == ks.while_expression
                    || kind == ks.for_expression
                {
                    arm = Some(self.span_of(inner));
                    break;
                }
                inner = outer;
            }
            for (target, value_arm) in targets {
                let mut binding = Binding::new(
                    bound_name.clone(),
                    BindingSource::FunctionValue { target },
                    Some(self.callable_idx),
                    after(span, self.body_span),
                    span,
                );
                binding.arm = value_arm.or(arm);
                self.low.push_binding(binding);
            }
            return;
        }
        let already_bound = self
            .low
            .has_callable_binding(self.callable_idx, &bound_name);
        if already_bound {
            return;
        }
        if let Some(chain) = self.chain(right)
            && chain.text != bound_name
            && !chain.text.starts_with(&format!("{bound_name}."))
            && !chain.text.starts_with(&format!("{bound_name}#"))
        {
            let span = self.span_of(node);
            self.bind_value(name, chain, self.body_span, span);
        }
    }

    /// Lowers `for pat in value { ... }`.
    fn for_binding(
        &mut self,
        node: AstNode<'_>,
        pat: AstNode<'_>,
        value: AstNode<'_>,
        body: AstNode<'_>,
    ) {
        let Some(recv) = self.chain(value) else {
            return;
        };
        let node_span = self.span_of(node);
        let body_span = self.span_of(body);
        if recv.enumerated
            && pat.kind_id() != kinds().tuple_pattern
            && let Some(name) = pattern_ident(pat, self.src)
        {
            let bound_name = local_binding_name(&name);
            let inner = Chain {
                enumerated: false,
                ..recv
            };
            let elem = self.elem_chain(inner, node_span);
            self.bind(
                format!("{bound_name}#0"),
                BindingSource::ExplicitType {
                    type_name: "usize".to_owned(),
                },
                body_span,
                node_span,
            );
            self.bind(
                format!("{bound_name}#1"),
                BindingSource::FieldAccess { expr: elem.text },
                body_span,
                node_span,
            );
            return;
        }
        let peeled_pat = if pat.kind_id() == kinds().reference_pattern {
            pat.named_children()
                .find(|child| child.kind_id() != kinds().mutable_specifier)
                .unwrap_or(pat)
        } else {
            pat
        };
        let bound_chain = if peeled_pat.kind_id() == kinds().tuple_pattern
            && (recv.enumerated
                || (peeled_pat.named_child_count() == 2 && self.is_map_chain(&recv, node_span))
                || ((recv.text.ends_with(')') || recv.call_base.is_some())
                    && recv.elem_of.is_none()))
        {
            recv
        } else {
            self.elem_chain(recv, node_span)
        };
        self.bind_pattern(peeled_pat, Some(bound_chain), body_span, node_span);
    }

    /// Lowers `if let` / `while let` conditions (including `let` chains).
    fn conditional_let(&mut self, node: AstNode<'_>) {
        let fs = field_ids();
        let Some(condition) = node.child_by_field_id(fs.condition) else {
            return;
        };
        let ks = kinds();
        let cond_kind = condition.kind_id();
        if cond_kind != ks.let_condition && cond_kind != ks.let_chain {
            return;
        }
        let (consequence, body) = two_fields(node, fs.consequence, fs.body);
        let body_span = consequence
            .or(body)
            .map_or_else(|| self.span_of(node), |body_node| self.span_of(body_node));
        let mut lets = Vec::new();
        if cond_kind == ks.let_condition {
            lets.push(condition);
        } else {
            for child in condition.named_children() {
                if child.kind_id() == ks.let_condition {
                    lets.push(child);
                }
            }
        }
        for let_cond in lets {
            if let (Some(pat), Some(value)) = two_fields(let_cond, fs.pattern, fs.value) {
                let cond_span = self.span_of(let_cond);
                // Bindings introduced by `if let PAT = EXPR` are visible only after `EXPR`
                // (in subsequent `let_chain` clauses and in the consequence/loop body), never
                // inside `EXPR` itself where `PAT` may shadow an outer variable (`if let Some(x) = x.f()`).
                let scope_span =
                    if cond_kind == ks.let_chain && cond_span.end_byte <= body_span.end_byte {
                        Span::new(
                            cond_span.end_line,
                            body_span.end_line,
                            cond_span.end_byte,
                            body_span.end_byte,
                        )
                    } else {
                        body_span
                    };
                if pat.kind_id() == ks.tuple_pattern
                    && let Some(tuple_expr) = extract_tuple_expr(value, self.src)
                {
                    for sub_pat in pat.named_children() {
                        let pos = tuple_pattern_position(pat, sub_pat, self.src);
                        if let Some(sub_val) = tuple_expr.named_child(pos) {
                            let sub_chain = self.chain(sub_val);
                            self.bind_pattern(sub_pat, sub_chain, scope_span, cond_span);
                        }
                    }
                    continue;
                }
                let chain = self.chain(value);
                self.bind_pattern(pat, chain, scope_span, cond_span);
            }
        }
    }

    /// Binds `match (a, b) { (x, y) => .. }` arm patterns element-wise.
    fn match_tuple_bindings(&mut self, value: AstNode<'_>, body: AstNode<'_>) {
        let ks = kinds();
        let mut elems = Vec::new();
        for_each_named_child(value, |elem| {
            elems.push(self.chain(elem));
        });
        for_each_named_child(body, |arm| {
            let Some(mut pat) = arm.child_by_field_id(field_ids().pattern) else {
                return;
            };
            if pat.kind_id() == ks.match_pattern
                && let Some(inner) = pat.named_child(0)
            {
                pat = inner;
            }
            if pat.kind_id() != ks.tuple_pattern {
                return;
            }
            let arm_span = self.span_of(arm);
            let mut elem_idx: usize = 0;
            for_each_named_child(pat, |part| {
                if let Some(chain) = elems.get(elem_idx) {
                    self.bind_pattern(part, chain.clone(), arm_span, arm_span);
                }
                elem_idx = elem_idx.saturating_add(1);
            });
        });
    }

    /// Lowers `match value { pat => ... }` arm bindings.
    fn match_bindings(&mut self, node: AstNode<'_>) {
        let fs = field_ids();
        let (Some(value), Some(body)) = two_fields(node, fs.value, fs.body) else {
            return;
        };
        let ks = kinds();
        if value.kind_id() == ks.tuple_expression {
            self.match_tuple_bindings(value, body);
            return;
        }
        let chain = self.chain(value);
        for_each_named_child(body, |arm| {
            if arm.kind_id() == ks.match_arm
                && let Some(pat) = arm.child_by_field_id(fs.pattern)
            {
                let arm_span = self.span_of(arm);
                self.bind_pattern(pat, chain.clone(), arm_span, arm_span);
            }
        });
    }

    /// Binds the element parameter of an iterator/`Option`/`Result`/`LocalKey` combinator closure.
    /// Returns `true` when `method` is a known combinator handled here.
    fn closure_params(&mut self, recv: Option<&Chain>, method: &str, args: AstNode<'_>) -> bool {
        if matches!(
            method,
            "with" | "try_with" | "with_borrow" | "with_borrow_mut"
        ) {
            return self.local_key_with_param(recv, method, args);
        }
        let Some(param_idx) = closure_param_index(method) else {
            return false;
        };
        let Some(recv_chain) = recv else {
            return true;
        };
        let ks = kinds();
        let closure = if method == "map_or_else" {
            args.named_children()
                .filter(|arg| arg.kind_id() == ks.closure_expression)
                .last()
        } else {
            args.named_children()
                .find(|arg| arg.kind_id() == ks.closure_expression)
        };
        let Some(closure_node) = closure else {
            return true;
        };
        let (Some(params), Some(body)) = (
            closure_node.child_by_field_id(field_ids().parameters),
            closure_node.child_by_field_id(field_ids().body),
        ) else {
            return true;
        };
        let closure_span = self.span_of(closure_node);
        // `fold(init, |acc, item| ..)` / `try_fold`: `acc` has the type of `init`.
        if matches!(method, "fold" | "try_fold" | "rfold" | "try_rfold")
            && let Some(acc_param) = params.named_child(0)
            && !(acc_param.kind_id() == ks.parameter
                && acc_param.child_by_field_id(field_ids().type_kw).is_some())
            && let Some(init_arg) = args.named_child(0)
            && let Some(init_chain) = self.chain(init_arg)
        {
            let acc_pat = if acc_param.kind_id() == ks.parameter {
                acc_param
                    .child_by_field_id(field_ids().pattern)
                    .unwrap_or(acc_param)
            } else {
                acc_param
            };
            self.bind_pattern(acc_pat, Some(init_chain), self.span_of(body), closure_span);
        }
        // `HashMap::retain(|k, v| ..)` / `BTreeMap::retain(|k, v| ..)`: bind key and value.
        if matches!(method, "retain" | "retain_mut") && params.named_child_count() == 2 {
            self.bind_map_retain_params(recv_chain, params, self.span_of(body), closure_span);
            return true;
        }
        // Comparators (`sort_by(|a, b| ..)`) and `reduce(|a, b| ..)` receive two elements.
        let count = if is_comparator_method(method) || method == "reduce" {
            2
        } else {
            1
        };
        for idx in param_idx..param_idx.saturating_add(count) {
            let Some(param) = params.named_child(idx) else {
                return true;
            };
            if param.kind_id() == ks.parameter
                && param.child_by_field_id(field_ids().type_kw).is_some()
            {
                continue;
            }
            let pat = if param.kind_id() == ks.parameter {
                param
                    .child_by_field_id(field_ids().pattern)
                    .unwrap_or(param)
            } else {
                param
            };
            let elem = if recv_chain.slice_adapter
                && let Some(base) = recv_chain.elem_of.as_deref()
            {
                base.clone()
            } else if pat.kind_id() == ks.tuple_pattern
                && (recv_chain.enumerated
                    || (tuple_pattern_arity(pat, self.src) == 2
                        && self.is_map_chain(recv_chain, closure_span))
                    || ((recv_chain.text.ends_with(')') || recv_chain.call_base.is_some())
                        && recv_chain.elem_of.is_none()))
            {
                recv_chain.clone()
            } else if matches!(
                method,
                "and_then" | "is_some_and" | "is_none_or" | "is_ok_and" | "map_or" | "map_or_else"
            ) {
                self.unwrap_chain(recv_chain.clone(), closure_span)
            } else {
                self.elem_chain(recv_chain.clone(), closure_span)
            };
            self.bind_pattern(pat, Some(elem), self.span_of(body), closure_span);
        }
        true
    }

    /// Binds the `(key, value)` closure parameters of `HashMap::retain(|k, v| ..)` / `BTreeMap::retain`.
    fn bind_map_retain_params(
        &mut self,
        recv_chain: &Chain,
        params: AstNode<'_>,
        body_span: Span,
        closure_span: Span,
    ) {
        let ks = kinds();
        if let Some(k_param) = params.named_child(0)
            && !(k_param.kind_id() == ks.parameter
                && k_param.child_by_field_id(field_ids().type_kw).is_some())
            && let Some(key_chain) = Self::map_key_chain(recv_chain)
        {
            let k_pat = if k_param.kind_id() == ks.parameter {
                k_param
                    .child_by_field_id(field_ids().pattern)
                    .unwrap_or(k_param)
            } else {
                k_param
            };
            self.bind_pattern(k_pat, Some(key_chain), body_span, closure_span);
        }
        if let Some(v_param) = params.named_child(1)
            && !(v_param.kind_id() == ks.parameter
                && v_param.child_by_field_id(field_ids().type_kw).is_some())
        {
            let v_pat = if v_param.kind_id() == ks.parameter {
                v_param
                    .child_by_field_id(field_ids().pattern)
                    .unwrap_or(v_param)
            } else {
                v_param
            };
            let val_chain = self.elem_chain(recv_chain.clone(), closure_span);
            self.bind_pattern(v_pat, Some(val_chain), body_span, closure_span);
        }
    }

    /// Binds `|val| ...` for `LOCAL_KEY.with(|val| ...)` / `.with_borrow(|val| ...)` /
    /// `.with_borrow_mut(|val| ...)` on a file-level `static` binding (such as a
    /// `thread_local!` `RefCell<T>`), returning `true` when handled.
    fn local_key_with_param(
        &mut self,
        recv: Option<&Chain>,
        method: &str,
        args: AstNode<'_>,
    ) -> bool {
        let Some(recv_chain) = recv else {
            return false;
        };
        if recv_chain.optional || !self.is_static_chain(recv_chain) {
            return false;
        }
        let ks = kinds();
        let Some(closure_node) = args
            .named_children()
            .find(|arg| arg.kind_id() == ks.closure_expression)
        else {
            return true;
        };
        let (Some(params), Some(body)) = (
            closure_node.child_by_field_id(field_ids().parameters),
            closure_node.child_by_field_id(field_ids().body),
        ) else {
            return true;
        };
        let Some(param) = params.named_child(0) else {
            return true;
        };
        if param.kind_id() == ks.parameter && param.child_by_field_id(field_ids().type_kw).is_some()
        {
            return true;
        }
        let pat = if param.kind_id() == ks.parameter {
            param
                .child_by_field_id(field_ids().pattern)
                .unwrap_or(param)
        } else {
            param
        };
        let closure_span = self.span_of(closure_node);
        let bound = if matches!(method, "with_borrow" | "with_borrow_mut") {
            self.elem_chain(recv_chain.clone(), closure_span)
        } else {
            recv_chain.clone()
        };
        self.bind_pattern(pat, Some(bound), self.span_of(body), closure_span);
        true
    }

    /// Binds the error parameter of a `Result` combinator closure (`map_err`, `or_else`,
    /// `inspect_err`, `is_err_and`, `unwrap_or_else`). Returns `true` when `method` is such a
    /// combinator.
    fn err_closure_params(
        &mut self,
        recv: Option<&Chain>,
        method: &str,
        args: AstNode<'_>,
    ) -> bool {
        if !is_err_combinator(method) {
            return false;
        }
        let Some(recv_chain) = recv else {
            return true;
        };
        if recv_chain.optional || recv_chain.elem_of.is_some() {
            return true;
        }
        let ks = kinds();
        let Some(closure_node) = args
            .named_children()
            .find(|arg| arg.kind_id() == ks.closure_expression)
        else {
            return true;
        };
        let (Some(params), Some(body)) = (
            closure_node.child_by_field_id(field_ids().parameters),
            closure_node.child_by_field_id(field_ids().body),
        ) else {
            return true;
        };
        let Some(param) = params.named_child(0) else {
            return true;
        };
        if param.kind_id() == ks.parameter && param.child_by_field_id(field_ids().type_kw).is_some()
        {
            return true;
        }
        let pat = if param.kind_id() == ks.parameter {
            param
                .child_by_field_id(field_ids().pattern)
                .unwrap_or(param)
        } else {
            param
        };
        let closure_span = self.span_of(closure_node);
        let err_chain = if recv_chain.text.ends_with(')') {
            Chain::value(self.call_return(&recv_chain.text, 3, closure_span))
        } else {
            let direct = format!("{}{ERR}", recv_chain.text);
            let base = if pattern_ident(pat, self.src)
                .is_some_and(|name| local_binding_name(&name) == recv_chain.text)
            {
                let temp = self.temp_name();
                self.bind(
                    temp.clone(),
                    BindingSource::FieldAccess {
                        expr: recv_chain.text.clone(),
                    },
                    self.body_span,
                    closure_span,
                );
                temp
            } else {
                recv_chain.text.clone()
            };
            if self
                .resolve_local_chain_type(&direct, closure_span, 0)
                .is_some()
            {
                Chain::value(direct)
            } else {
                Chain::value(format!("{base}.{ERR}"))
            }
        };
        self.bind_pattern(pat, Some(err_chain), self.span_of(body), closure_span);
        true
    }

    /// Binds untyped closure parameters of a 3-argument `combine(a, b, |x, y| ...)` call from
    /// the chains of its first two value arguments when `x`/`y` are untyped.
    fn combine_closure_params(&mut self, func: AstNode<'_>, args: AstNode<'_>) -> bool {
        let ks = kinds();
        let segs = path_segments(func, self.src);
        if segs.last().map(String::as_str) != Some("combine") {
            return false;
        }
        let arg_nodes: Vec<AstNode<'_>> = args
            .named_children()
            .filter(|arg| {
                let arg_kind = arg.kind_id();
                !ks.is_comment(arg_kind) && arg_kind != ks.attribute_item
            })
            .collect();
        let [first_arg, second_arg, closure] = arg_nodes.as_slice() else {
            return false;
        };
        if closure.kind_id() != ks.closure_expression {
            return false;
        }
        let (Some(params), Some(body)) = (
            closure.child_by_field_id(field_ids().parameters),
            closure.child_by_field_id(field_ids().body),
        ) else {
            return false;
        };
        let param_nodes: Vec<AstNode<'_>> = params.named_children().collect();
        let [p0, p1] = param_nodes.as_slice() else {
            return false;
        };
        let body_span = self.span_of(body);
        let closure_span = self.span_of(*closure);
        let mut bound_any = false;
        for (param, val_arg) in [(*p0, *first_arg), (*p1, *second_arg)] {
            if param.kind_id() == ks.parameter
                && param.child_by_field_id(field_ids().type_kw).is_some()
            {
                continue;
            }
            if let Some(chain) = self.chain(val_arg) {
                let pat = if param.kind_id() == ks.parameter {
                    param
                        .child_by_field_id(field_ids().pattern)
                        .unwrap_or(param)
                } else {
                    param
                };
                let unwrapped = if chain.optional {
                    Chain::value(chain.text)
                } else {
                    chain
                };
                self.bind_pattern(pat, Some(unwrapped), body_span, closure_span);
                bound_any = true;
            }
        }
        bound_any
    }

    /// Emits [`BindingSource::LambdaParam`] for untyped closure parameters passed to a
    /// method that is not a known stdlib combinator, so the core types them from the callee's
    /// `Fn`/`FnMut`/`FnOnce`/`fn` parameter signature.
    fn workspace_closure_params(&mut self, args: AstNode<'_>, call_span: Span) {
        let ks = kinds();
        let mut arg_pos: u32 = 0;
        for_each_named_child(args, |arg| {
            let arg_kind = arg.kind_id();
            if ks.is_comment(arg_kind) || arg_kind == ks.attribute_item {
                return;
            }
            let current_arg = arg_pos;
            arg_pos = arg_pos.saturating_add(1);
            let closure_opt = Self::unwrap_closure_arg(arg, self.src);
            let Some(closure) = closure_opt else {
                return;
            };
            let (Some(params), Some(body)) = (
                closure.child_by_field_id(field_ids().parameters),
                closure.child_by_field_id(field_ids().body),
            ) else {
                return;
            };
            let body_span = self.span_of(body);
            let mut param_index: u32 = 0;
            for_each_named_child(params, |param| {
                let current_param = param_index;
                param_index = param_index.saturating_add(1);
                if param.kind_id() == ks.parameter
                    && let Some(ty_node) = param.child_by_field_id(field_ids().type_kw)
                    && ty_node
                        .text(self.src)
                        .trim()
                        .trim_start_matches('&')
                        .trim_start_matches("mut")
                        .trim()
                        != "_"
                {
                    return;
                }
                let pat = if param.kind_id() == ks.parameter {
                    param
                        .child_by_field_id(field_ids().pattern)
                        .unwrap_or(param)
                } else {
                    param
                };
                if let Some(name) = pattern_ident(pat, self.src) {
                    self.bind(
                        local_binding_name(&name),
                        BindingSource::LambdaParam {
                            call: Some(call_span),
                            arg_index: current_arg,
                            param_index: current_param,
                            declared: None,
                        },
                        body_span,
                        self.span_of(param),
                    );
                }
            });
        });
    }

    /// Types the closure parameter a std function hands its closure argument
    /// (`std::thread::scope(|s| ..)` passes a `&Scope`), which no workspace signature declares.
    /// Returns `true` when it bound one.
    fn std_fn_closure_params(&mut self, func: AstNode<'_>, args: AstNode<'_>) -> bool {
        let segments = path_segments(func, self.src);
        let Some((name, parents)) = segments.split_last() else {
            return false;
        };
        if parents.is_empty() || self.low.ctx.local_fns.contains(name) {
            return false;
        }
        let expanded = self.low.ctx.expand_external(parents);
        let module: Vec<&str> = expanded
            .iter()
            .map(String::as_str)
            .skip_while(|seg| matches!(*seg, "std" | "core" | "alloc"))
            .collect();
        if !expanded.first().is_some_and(|root| is_std_root(root)) {
            return false;
        }
        let param_type = match (module.as_slice(), name.as_str()) {
            (["thread"], "scope") => "std.Scope#ext",
            _ => return false,
        };
        let Some(closure) = args
            .named_children()
            .find_map(|arg| Self::unwrap_closure_arg(arg, self.src))
        else {
            return false;
        };
        let (Some(params), Some(body)) = (
            closure.child_by_field_id(field_ids().parameters),
            closure.child_by_field_id(field_ids().body),
        ) else {
            return false;
        };
        let Some(param) = params.named_child(0) else {
            return false;
        };
        let ks = kinds();
        let pat = if param.kind_id() == ks.parameter {
            param
                .child_by_field_id(field_ids().pattern)
                .unwrap_or(param)
        } else {
            param
        };
        let Some(bound) = pattern_ident(pat, self.src) else {
            return false;
        };
        self.low.note_external_root("std");
        let body_span = self.span_of(body);
        let param_span = self.span_of(param);
        self.bind(
            local_binding_name(&bound),
            BindingSource::ExplicitType {
                type_name: param_type.to_owned(),
            },
            body_span,
            param_span,
        );
        true
    }

    /// Peels `&`, `Box::new(...)`, `Arc::new(...)`, `Rc::new(...)`, `Pin::new(...)`, and
    /// `Some(...)` wrappers around a closure argument expression.
    fn unwrap_closure_arg<'tree>(mut node: AstNode<'tree>, src: &str) -> Option<AstNode<'tree>> {
        let ks = kinds();
        let fs = field_ids();
        for _ in 0_u8..4_u8 {
            let kind = node.kind_id();
            if kind == ks.closure_expression {
                return Some(node);
            }
            if kind == ks.reference_expression {
                node = node.child_by_field_id(fs.value)?;
                continue;
            }
            if kind == ks.parenthesized_expression {
                node = node.named_child(0)?;
                continue;
            }
            if kind == ks.call_expression
                && let Some(func) = node.child_by_field_id(fs.function)
                && let Some(args) = node.child_by_field_id(fs.arguments)
            {
                let func_text = func.text(src).trim();
                if Self::is_transparent_closure_wrapper(func_text)
                    && let Some(inner) = args.named_child(0)
                {
                    node = inner;
                    continue;
                }
            }
            return None;
        }
        None
    }

    /// Returns `true` for transparent wrapper constructors around a closure argument
    /// (`Box::new`, `Arc::new`, `Rc::new`, `Pin::new`, `Some`).
    fn is_transparent_closure_wrapper(func_text: &str) -> bool {
        func_text == "Some"
            || func_text.ends_with("::Some")
            || func_text == "Box::new"
            || func_text.ends_with("::Box::new")
            || func_text == "Arc::new"
            || func_text.ends_with("::Arc::new")
            || func_text == "Rc::new"
            || func_text.ends_with("::Rc::new")
            || func_text == "Pin::new"
            || func_text.ends_with("::Pin::new")
    }

    /// Binds closure parameters with explicit types (`|input: ParseStream| ..`).
    fn closure_typed_params(&mut self, closure: AstNode<'_>) {
        let fs = field_ids();
        let (Some(params), Some(body)) = two_fields(closure, fs.parameters, fs.body) else {
            return;
        };
        let param_kind = kinds().parameter;
        let body_span = self.span_of(body);
        for_each_named_child(params, |param| {
            if param.kind_id() == param_kind {
                let (pat_opt, ty_opt) = two_fields(param, fs.pattern, fs.type_kw);
                let pat = pat_opt.unwrap_or(param);
                if let Some(ty_node) = ty_opt
                    && self.bind_typed_pattern(pat, ty_node, body_span, self.span_of(param))
                {
                    return;
                }
                let mut names = Vec::new();
                pattern_binders(pat, self.src, &mut names);
                self.shadows
                    .extend(names.into_iter().map(|name| (name, body_span)));
                return;
            }
            let pat = param.child_by_field_id(fs.pattern).unwrap_or(param);
            // An untyped parameter (`|mut string, c|`) shadows any same-named item in the
            // closure body. It is not a binding: the core may still type it from the callee.
            let mut names = Vec::new();
            pattern_binders(pat, self.src, &mut names);
            self.shadows
                .extend(names.into_iter().map(|name| (name, body_span)));
        });
    }

    // ---- calls ---------------------------------------------------------------------

    /// Lowers a `call_expression`.
    #[expect(
        clippy::too_many_lines,
        reason = "one arm per callee form: name, path, method, field value, table entry"
    )]
    fn call(&mut self, node: AstNode<'_>) {
        let fs = field_ids();
        let (Some(raw_func), args) = two_fields(node, fs.function, fs.arguments) else {
            return;
        };
        let ks = kinds();
        let (func, mut type_args) = split_generic(raw_func, self.src);
        let span = self.span_of(node);
        if let Some(list) = args {
            self.note_call_arg_conversions(func, list);
        }
        let callbacks = args.map_or_else(Vec::new, |list| self.callback_args(list));
        let first_call = self.low.hir.calls.len();
        let mut counts_args = true;
        let mut attach_scoped_arg_types = false;
        let func_kind = func.kind_id();

        if func_kind == ks.identifier {
            let name = func.text(self.src).to_owned();
            let allow_shadowed =
                self.low.ctx.local_fns.contains(&name) || self.names_callable_value(&name, span);
            if !allow_shadowed && (is_type_like(&name) || self.low.ctx.is_type_name(&name)) {
                if let Some(list) = args {
                    self.note_tuple_struct_default_fields(func, list, span);
                }
                return;
            }
            if let Some(list) = args {
                self.workspace_closure_params(list, span);
            }
            self.bare_call(&name, type_args, callbacks, span);
        } else if func_kind == ks.scoped_identifier {
            // `Type::method(recv, ..)` passes the receiver as an argument; only count args for
            // module-qualified free calls or associated HOF calls passing a closure (not `self`).
            counts_args = false;
            let last_seg = path_segments(func, self.src).pop();
            attach_scoped_arg_types = matches!(last_seg.as_deref(), Some("from" | "try_from"))
                && args.and_then(count_args) == Some(1);
            if let Some(list) = args
                && !Self::is_transparent_closure_wrapper(func.text(self.src).trim())
                && !self.std_fn_closure_params(func, list)
                && !self.combine_closure_params(func, list)
            {
                self.workspace_closure_params(list, span);
            }
            if let Some(field_temp) = self.default_field_targets.remove(&node.span().start_byte) {
                self.push_call(CallSite::new(
                    "default".to_owned(),
                    Some(field_temp),
                    type_args,
                    Some(self.callable_idx),
                    span,
                ));
                return;
            }
            self.scoped_call(func, args, type_args, callbacks, span);
            self.set_scoped_call_arg_count(args, first_call, span);
        } else if func_kind == ks.field_expression {
            let (Some(value), Some(field)) = two_fields(func, fs.value, fs.field) else {
                return;
            };
            let method = field.text(self.src).to_owned();
            let target_dst = self.conversion_targets.remove(&node.span().start_byte);
            if method == "clone"
                && let Some(pointer) = self.shared_locals.get(value.text(self.src)).copied()
            {
                self.push_call(CallSite::new(
                    method,
                    Some(pointer.to_owned()),
                    type_args,
                    Some(self.callable_idx),
                    span,
                ));
                return;
            }
            let recv = self.chain(value);
            self.note_receiver_type(value, span);
            if method == "push" {
                self.note_push_elem(recv.as_ref(), args, span);
            }
            let qualifier = if value.kind_id() == ks.self_kw
                && let Some(bound_qual) = self.blanket_self_bound_qualifier(&method, span)
            {
                bound_qual
            } else {
                self.field_call_qualifier(recv.as_ref(), value, &method, span)
            };
            if self.try_emit_conversion_method(
                value,
                recv.as_ref(),
                &qualifier,
                &method,
                &mut type_args,
                target_dst,
                span,
            ) {
                return;
            }
            if let Some(list) = args {
                let handled = self.closure_params(recv.as_ref(), &method, list)
                    || self.err_closure_params(recv.as_ref(), &method, list);
                if !handled {
                    self.workspace_closure_params(list, span);
                }
            }
            self.push_call(
                CallSite::new(
                    method,
                    Some(qualifier),
                    type_args,
                    Some(self.callable_idx),
                    span,
                )
                .with_callback_args(callbacks),
            );
        } else if func_kind == ks.parenthesized_expression
            && let Some(inner) = func.named_child(0)
            && inner.kind_id() == ks.field_expression
            && let (Some(value), Some(field)) = two_fields(inner, fs.value, fs.field)
        {
            // `(self.f)(x)`: a call of the function the field holds, which the core reports
            // as a call through a function-typed field even when the type also declares a method
            // of the same name (`is_field_call = true`).
            let method = field.text(self.src).to_owned();
            let recv = self.chain(value);
            let qualifier = self.field_call_qualifier(recv.as_ref(), value, &method, span);
            self.push_call(
                CallSite::new(
                    method,
                    Some(qualifier),
                    type_args,
                    Some(self.callable_idx),
                    span,
                )
                .with_field_call(true),
            );
        } else if func_kind == ks.index_expression
            && let Some(table) = func.named_child(0)
            && table.kind_id() == ks.identifier
            && self.is_local_value(table.text(self.src), span)
        {
            // `table[0](x)`: a call of a function held by a local.
            let name = table.text(self.src).to_owned();
            self.bare_call(&name, type_args, callbacks, span);
        } else {
            // Any other callee expression (`make()(1)`, `OPS[1](x)`, `(pick())(x)`).
            self.value_call(func, type_args, span);
        }
        let mut arg_types = if self.remap.is_none() {
            args.map(|list| self.collect_call_arg_types(list, span))
        } else {
            None
        };
        if counts_args && let Some(count) = args.and_then(count_args) {
            let attach_types = arg_types
                .take()
                .filter(|types| types.len() == usize::try_from(count).unwrap_or(usize::MAX));
            for call in self.low.hir.calls.iter_mut().skip(first_call) {
                if call.span == span && !call.qualifier_is_path {
                    call.arg_count = Some(count);
                    if let Some(types) = &attach_types {
                        call.arg_types.clone_from(types);
                    }
                }
            }
        } else if attach_scoped_arg_types && let Some(types) = arg_types.take() {
            for call in self.low.hir.calls.iter_mut().skip(first_call) {
                if call.span == span && call.arg_types.is_empty() {
                    call.arg_types.clone_from(&types);
                }
            }
        } else {
            // Other scoped calls do not attach arg_types unconditionally.
        }
    }

    /// Collects `CallSite::arg_types` entries and emits `hir::lambda_result_binding`
    /// bindings for closure/fn-ref arguments of a call at `call_span`.
    fn collect_call_arg_types(
        &mut self,
        args: AstNode<'_>,
        call_span: Span,
    ) -> Vec<Option<String>> {
        let ks = kinds();
        let mut out = Vec::new();
        for (idx, arg) in args
            .named_children()
            .filter(|child| !ks.is_comment(child.kind_id()))
            .enumerate()
        {
            let Ok(arg_index) = u32::try_from(idx) else {
                out.push(None);
                continue;
            };
            let kind = arg.kind_id();
            if kind == ks.closure_expression {
                self.emit_closure_result_binding(arg, call_span, arg_index);
                out.push(Some(hir::LAMBDA_ARG.to_owned()));
                continue;
            }
            if (kind == ks.identifier || kind == ks.scoped_identifier) && self.arg_is_fn_ref(arg) {
                let mut fn_expr = collapse_ws(arg.text(self.src));
                fn_expr.push_str("()");
                self.low.push_binding(Binding::new(
                    lambda_result_binding(call_span, arg_index),
                    BindingSource::FieldAccess { expr: fn_expr },
                    Some(self.callable_idx),
                    self.body_span,
                    self.span_of(arg),
                ));
                out.push(Some(hir::LAMBDA_ARG.to_owned()));
                continue;
            }
            out.push(self.arg_value_type_text(arg));
        }
        out
    }

    /// Whether `arg` (an `identifier` or `scoped_identifier`) names a function reference rather
    /// than a local variable or value.
    fn arg_is_fn_ref(&self, arg: AstNode<'_>) -> bool {
        let ks = kinds();
        let last = arg.text(self.src).rsplit("::").next().unwrap_or("");
        let fn_like = matches!(last, "Some" | "Ok" | "Err")
            || last.starts_with(|ch: char| ch.is_lowercase() || ch == '_');
        if !fn_like {
            return false;
        }
        if arg.kind_id() == ks.identifier {
            let name = arg.text(self.src);
            !self.pattern_names.contains(name)
                && !self.is_local_value(name, self.span_of(arg))
                && (self.low.ctx.local_fns.contains(name)
                    || self.low.ctx.is_internal_alias(name)
                    || self.is_local_fn_use(name, self.span_of(arg)))
        } else {
            true
        }
    }

    /// Emits `lambda_result_binding(call_span, arg_index)` for the returned value(s) of
    /// `closure`.
    fn emit_closure_result_binding(
        &mut self,
        closure: AstNode<'_>,
        call_span: Span,
        arg_index: u32,
    ) {
        let fs = field_ids();
        let ks = kinds();
        let binding_name = lambda_result_binding(call_span, arg_index);
        let closure_span = self.span_of(closure);
        if let Some(ret_ty) = closure.child_by_field_id(fs.return_type) {
            let lowered = self.lower_body_type(ret_ty);
            if !lowered.text.is_empty() && lowered.text != "#unknown" {
                let text = format_ty_for_arg(&lowered);
                self.low.push_binding(Binding::new(
                    binding_name,
                    BindingSource::ExplicitType { type_name: text },
                    Some(self.callable_idx),
                    self.body_span,
                    closure_span,
                ));
                return;
            }
        }
        let Some(body) = closure.child_by_field_id(fs.body) else {
            return;
        };
        let mut exprs = Vec::new();
        collect_closure_return_exprs(body, &mut exprs);
        if let Some(tail) = if body.kind_id() == ks.block {
            block_tail_expr(body, self.src)
        } else {
            Some(body)
        } {
            exprs.push(tail);
        }
        for expr in exprs {
            let source = if let Some(chain) = self.chain(expr)
                && !chain.optional
                && !chain.text.is_empty()
            {
                BindingSource::FieldAccess { expr: chain.text }
            } else {
                let ty = self.type_of(expr);
                if let Some(text) = format_rty_for_arg(&ty) {
                    BindingSource::ExplicitType { type_name: text }
                } else {
                    continue;
                }
            };
            self.low.push_binding(Binding::new(
                binding_name.clone(),
                source,
                Some(self.callable_idx),
                self.body_span,
                self.span_of(expr),
            ));
        }
    }

    /// Formats a value argument expression for [`CallSite::arg_types`].
    fn arg_value_type_text(&mut self, mut arg: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = field_ids();
        while arg.kind_id() == ks.reference_expression {
            arg = arg.child_by_field_id(fs.value)?;
        }
        let ty = self.type_of(arg);
        if let Some(text) = format_rty_for_arg(&ty) {
            return Some(text);
        }
        let chain = self.chain(arg)?;
        (!chain.text.is_empty()).then(|| format!("#expr:{}", chain.text))
    }

    /// For a blanket impl `impl<D: Bound> Target for D`, resolves `self.method()` to a temp
    /// typed as `Bound` when `method` is not declared on `Target`.
    fn blanket_self_bound_qualifier(&mut self, method: &str, span: Span) -> Option<String> {
        if !self.scope.blanket_impl
            || self.scope.self_bounds.is_empty()
            || self
                .scope
                .owner
                .as_deref()
                .and_then(|owner| self.low.ctx.owner_methods.get(owner))
                .is_some_and(|methods| methods.contains(method))
        {
            return None;
        }
        let bound = self
            .scope
            .self_bounds
            .iter()
            .find(|bound| {
                self.low
                    .ctx
                    .owner_methods
                    .get(bound.as_str())
                    .is_some_and(|methods| methods.contains(method))
            })
            .or_else(|| {
                self.scope.self_bounds.iter().find(|bound| {
                    !bound.is_empty() && !bound.contains('#') && !self.low.is_external(bound)
                })
            })
            .cloned()?;
        let temp = self.temp_name();
        self.bind(
            temp.clone(),
            BindingSource::ExplicitType { type_name: bound },
            self.body_span,
            span,
        );
        Some(temp)
    }

    /// Attaches `arg_count` to calls emitted by `scoped_call` when appropriate.
    fn set_scoped_call_arg_count(
        &mut self,
        args: Option<AstNode<'_>>,
        first_call: usize,
        span: Span,
    ) {
        let Some(list) = args else {
            return;
        };
        let Some(count) = count_args(list) else {
            return;
        };
        let closure_kind = kinds().closure_expression;
        let has_closure = list
            .named_children()
            .any(|arg| arg.kind_id() == closure_kind);
        let first_is_self = list
            .named_child(0)
            .is_some_and(|first| first.text(self.src).trim() == "self");
        let arg_types = (!first_is_self && self.remap.is_none())
            .then(|| self.collect_call_arg_types(list, span))
            .filter(|types| types.len() == usize::try_from(count).unwrap_or(usize::MAX));
        for call in self.low.hir.calls.iter_mut().skip(first_call) {
            if call.span == span && (call.qualifier.is_none() || (has_closure && !first_is_self)) {
                call.arg_count = Some(count);
                if let Some(types) = &arg_types {
                    call.arg_types.clone_from(types);
                }
            }
        }
    }

    /// Infers `v#elem` from `v.push(item)` on a local collection (`let mut v = vec![];`)
    /// that does not yet have an element binding.
    fn note_push_elem(&mut self, recv: Option<&Chain>, args: Option<AstNode<'_>>, span: Span) {
        let Some(recv_chain) = recv else {
            return;
        };
        if recv_chain.optional
            || recv_chain.text.contains('.')
            || recv_chain.text.ends_with(')')
            || self
                .resolve_local_chain_type(&format!("{}{ELEM}", recv_chain.text), span, 0)
                .is_some()
        {
            return;
        }
        let Some(arg_node) = args.and_then(|list| list.named_child(0)) else {
            return;
        };
        if arg_node.kind_id() == kinds().tuple_expression && arg_node.named_child_count() > 0 {
            let limit = arg_node.named_child_count().min(MAX_TUPLE_ELEMS);
            for idx in 0..limit {
                if let Some(elem_node) = arg_node.named_child(idx)
                    && let Some(elem_chain) = self.chain(elem_node)
                    && !elem_chain.optional
                    && elem_chain.text != recv_chain.text
                    && let Some(source) = self.push_elem_source(elem_chain.text, span)
                {
                    self.bind(
                        format!("{}{ELEM}#{idx}", recv_chain.text),
                        source,
                        after(span, self.body_span),
                        span,
                    );
                }
            }
            return;
        }
        let Some(arg_chain) = self.chain(arg_node) else {
            return;
        };
        if !arg_chain.optional
            && arg_chain.text != recv_chain.text
            && let Some(source) = self.push_elem_source(arg_chain.text, span)
        {
            self.bind(
                format!("{}{ELEM}", recv_chain.text),
                source,
                after(span, self.body_span),
                span,
            );
        }
    }

    /// Resolves the [`BindingSource`] to record for an element pushed into a local collection,
    /// lifting narrower block-scoped locals (e.g. `let item = fetch()?; vec.push(item);`) to
    /// their underlying body-scoped type/call/temp source so uses after the block stay typed.
    fn push_elem_source(&self, chain_text: String, span: Span) -> Option<BindingSource> {
        if chain_text.starts_with("#t") {
            return self
                .has_local_binding(&chain_text)
                .then_some(BindingSource::FieldAccess { expr: chain_text });
        }
        if !chain_text.contains(['.', '(', '#']) {
            if is_type_like(&chain_text) || self.low.ctx.is_type_name(&chain_text) {
                return Some(BindingSource::ExplicitType {
                    type_name: chain_text,
                });
            }
            if let Some(binding) =
                self.low
                    .find_binding_in_scope(self.callable_idx, &chain_text, span)
                && binding.scope_span.end_byte < self.body_span.end_byte
            {
                let is_liftable = matches!(
                    &binding.source,
                    BindingSource::ExplicitType { type_name: _ }
                        | BindingSource::CallReturn {
                            expr: _,
                            return_index: _,
                        }
                ) || matches!(
                    &binding.source,
                    BindingSource::FieldAccess { expr }
                        if expr.starts_with("#t") || expr.ends_with(')')
                );
                if is_liftable {
                    return Some(binding.source.clone());
                }
            }
        }
        Some(BindingSource::FieldAccess { expr: chain_text })
    }

    /// Resolves a `self.<field>` (or local bound to `self.<field>`) whose struct field type is
    /// an unbounded `Param#generic` (or bare `Param`) when the enclosing `impl` bounds `Param: Trait`
    /// or `Param: Trait<Arg>`.
    fn generic_field_bound_type(&self, chain_text: &str, span: Span) -> Option<String> {
        let resolved_expr;
        let expr = if chain_text.contains('.') {
            chain_text
        } else {
            let binding = self
                .low
                .find_binding_in_scope(self.callable_idx, chain_text, span)?;
            let BindingSource::FieldAccess { expr } = &binding.source else {
                return None;
            };
            resolved_expr = expr.clone();
            &resolved_expr
        };
        let mut parts = expr.split('.');
        let head = parts.next()?;
        let field_name = parts.next()?;
        if parts.next().is_some() {
            return None;
        }
        let owner = self.resolve_chain_head_type(head, span, 0)?;
        let base_owner = owner.split('<').next().unwrap_or(&owner);
        let decl = self.low.find_type(base_owner)?;
        let field_ty = decl
            .fields
            .iter()
            .find(|field| field.name.as_deref() == Some(field_name))?
            .type_name
            .as_str();
        let resolve_generic_param = |raw: &str| -> Option<String> {
            if let Some(param) = raw.strip_suffix("#generic") {
                if let Some(with_args) = self.scope.generic_bound_args.get(param) {
                    return Some(with_args.clone());
                }
                let bound = self.scope.generics.get(param)?.as_ref()?;
                return (!bound.is_empty() && !bound.contains('#') && !self.low.is_external(bound))
                    .then(|| bound.clone());
            }
            if decl.type_params.iter().any(|tp| tp == raw) {
                if let Some(with_args) = self.scope.generic_bound_args.get(raw) {
                    return Some(with_args.clone());
                }
                let bound = self.scope.generics.get(raw)?.as_ref()?;
                return (!bound.is_empty() && !bound.contains('#') && !self.low.is_external(bound))
                    .then(|| bound.clone());
            }
            None
        };
        if let Some(found) = resolve_generic_param(field_ty) {
            return Some(found);
        }
        // Smart-pointer field wrapping a generic type parameter (`io: Arc<T>` where `T: IoHandler`):
        // deref through `field#elem` to the parameter's trait bound.
        let field_base = field_ty
            .split('<')
            .next()
            .unwrap_or(field_ty)
            .strip_suffix("#ext")
            .unwrap_or(field_ty)
            .rsplit(['.', ':'])
            .next()
            .unwrap_or(field_ty);
        if matches!(field_base, "Arc" | "Rc" | "Box" | "Pin") {
            let inline_arg = field_ty
                .split_once('<')
                .and_then(|(_, rest)| rest.strip_suffix('>'))
                .map(str::trim);
            if let Some(arg) = inline_arg
                && let Some(found) = resolve_generic_param(arg)
            {
                return Some(found);
            }
            if let Some(elem_ty) = decl
                .fields
                .iter()
                .find(|field| field.name.as_deref() == Some(&format!("{field_name}{ELEM}")))
                .map(|field| field.type_name.as_str())
                && let Some(found) = resolve_generic_param(elem_ty)
            {
                return Some(found);
            }
        }
        None
    }

    /// Computes the receiver qualifier for a `value.method(...)` call, binding a typed temporary
    /// for non-builtin extension methods on `Option` (e.g. `self.ok().into_par_iter()`).
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches generic-field, primitive, std-guard, and optional receiver qualifiers"
    )]
    fn field_call_qualifier(
        &mut self,
        recv: Option<&Chain>,
        value: AstNode<'_>,
        method: &str,
        span: Span,
    ) -> String {
        let Some(chain) = recv else {
            if value.kind_id() == kinds().tuple_expression && value.named_child_count() > 0 {
                let temp = self.temp_name();
                self.bind(
                    temp.clone(),
                    BindingSource::ExplicitType {
                        type_name: "tuple".to_owned(),
                    },
                    self.body_span,
                    span,
                );
                return temp;
            }
            return collapse_ws(value.text(self.src));
        };
        if !chain.optional {
            if let Some(bound_ty) = self.generic_field_bound_type(&chain.text, span) {
                let temp = self.temp_name();
                self.bind(
                    temp.clone(),
                    BindingSource::ExplicitType {
                        type_name: bound_ty,
                    },
                    self.body_span,
                    span,
                );
                return temp;
            }
            if is_primitive(&chain.text) && chain.text != "str" {
                if is_primitive_inherent_method(&chain.text, method) {
                    let prim = chain.text.clone();
                    return self.primitive_qualifier(&prim, span);
                }
                let temp = self.temp_name();
                self.bind(
                    temp.clone(),
                    BindingSource::ExplicitType {
                        type_name: chain.text.clone(),
                    },
                    self.body_span,
                    span,
                );
                return temp;
            }
            if matches!(
                method,
                "with" | "try_with" | "with_borrow" | "with_borrow_mut"
            ) && self.is_static_chain(chain)
                && !self.has_local_owner_method(chain, method, span)
            {
                // RUST3-5: named as the path `std::thread::LocalKey` is.
                return self.low.module_call_callee("std::thread", "LocalKey", span);
            }
            if let Some(qual) = self.std_inherent_method_qualifier(&chain.text, method, span) {
                return qual;
            }
            if let Some(qual) = self.derived_std_trait_qualifier(&chain.text, method, span) {
                return qual;
            }
            if let Some(qual) = self.slice_iter_method_qualifier(chain, method, span) {
                return qual;
            }
            if matches!(chain.text.as_str(), "String" | "Vec" | "Box")
                && (self.is_in_repo_type(&chain.text)
                    || (chain.text == "String" && !is_std_string_method(method))
                    || (chain.text == "Vec" && !is_std_vec_method(method)))
            {
                let temp = self.temp_name();
                self.bind(
                    temp.clone(),
                    BindingSource::ExplicitType {
                        type_name: chain.text.clone(),
                    },
                    self.body_span,
                    span,
                );
                return temp;
            }
            if method == "join"
                && (chain.elem_of.is_some()
                    || chain.text.ends_with(".map()")
                    || chain.text.ends_with(".filter()")
                    || chain.text.ends_with(".flat_map()")
                    || chain.text.ends_with(".filter_map()")
                    || chain.text.ends_with(".iter()")
                    || chain.text.ends_with(".into_iter()"))
            {
                let temp = self.temp_name();
                self.bind(
                    temp.clone(),
                    BindingSource::ExplicitType {
                        type_name: "Iterator".to_owned(),
                    },
                    self.body_span,
                    span,
                );
                return temp;
            }
            if self.low.block_items.contains(&chain.text) {
                let temp = self.temp_name();
                self.bind(
                    temp.clone(),
                    BindingSource::ExplicitType {
                        type_name: chain.text.clone(),
                    },
                    self.body_span,
                    span,
                );
                return temp;
            }
            return chain.text.clone();
        }
        let opt_ty = chain.opt_type.unwrap_or("Option");
        if opt_ty == "Option" {
            if !self.is_in_repo_type("Option") && is_std_option_method(method) {
                return self.primitive_qualifier("Option", span);
            }
            if closure_param_index(method).is_none()
                && !is_result_combinator(method)
                && !is_unwrap_method(method)
                && !is_identity_method(method)
                && !matches!(method, "is_some" | "is_none" | "take")
            {
                let temp = self.temp_name();
                self.bind(
                    temp.clone(),
                    BindingSource::ExplicitType {
                        type_name: opt_ty.to_owned(),
                    },
                    self.body_span,
                    span,
                );
                return temp;
            }
        }
        if opt_ty == "Result" {
            if !self.is_in_repo_type("Result") && is_std_result_method(method) {
                return self.primitive_qualifier("Result", span);
            }
            if closure_param_index(method).is_none()
                && !is_result_combinator(method)
                && !is_unwrap_method(method)
                && !is_identity_method(method)
                && !matches!(method, "is_ok" | "is_err" | "ok" | "err")
            {
                let temp = self.temp_name();
                self.bind(
                    temp.clone(),
                    BindingSource::ExplicitType {
                        type_name: opt_ty.to_owned(),
                    },
                    self.body_span,
                    span,
                );
                return temp;
            }
        }
        opt_ty.to_owned()
    }

    /// Records whether the `let` at `node` binds an `Rc`/`Arc` pointer.
    fn note_shared_local(
        &mut self,
        pat: AstNode<'_>,
        ty_node: Option<AstNode<'_>>,
        value_node: Option<AstNode<'_>>,
    ) {
        let Some(name) = pattern_ident(pat, self.src) else {
            return;
        };
        let call_kind = kinds().call_expression;
        let head = ty_node
            .map(|ty| ty.text(self.src))
            .or_else(|| {
                value_node
                    .filter(|value| value.kind_id() == call_kind)
                    .and_then(|value| value.child_by_field_id(field_ids().function))
                    .map(|func| func.text(self.src))
            })
            .unwrap_or("");
        let (pointer, short_wrap) = if head.starts_with("Arc") || head.ends_with("Arc::new") {
            (Some("std.sync.Arc"), Some("Arc"))
        } else if head.starts_with("Rc") || head.ends_with("Rc::new") {
            (Some("std.rc.Rc"), Some("Rc"))
        } else if head.starts_with("Box") || head.ends_with("Box::new") {
            (None, Some("Box"))
        } else if head.starts_with("Pin") || head.ends_with("Pin::new") {
            (None, Some("Pin"))
        } else {
            (None, None)
        };
        if let Some(wrapper) = short_wrap {
            let bound = local_binding_name(&name);
            self.bind(
                format!("{bound}#wrapper"),
                BindingSource::ExplicitType {
                    type_name: wrapper.to_owned(),
                },
                self.body_span,
                self.span_of(pat),
            );
        }
        self.set_shared_local(name, pointer);
    }

    /// Emits a bare (unqualified) call, resolving `use` imports locally.
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches local values, nested fns, extern C, imports, and prelude fns"
    )]
    fn bare_call(
        &mut self,
        name: &str,
        type_args: Vec<String>,
        callbacks: Vec<String>,
        span: Span,
    ) {
        if self.is_local_value(name, span) {
            // `f(x)` on a parameter or local: a call of whatever the value holds. The core
            // reports it through the binding (a function it was bound to, else an
            // unresolved "call through a function-typed value" / "local value"), never
            // through a same-named function, which the local shadows.
            let bound_name = if name == "this" { "this#local" } else { name };
            if !self
                .low
                .has_non_fn_local_in_scope(self.callable_idx, bound_name, span)
            {
                // An untyped closure parameter: known to be a local, of unknown type.
                let holds = |scope: Span| {
                    scope.start_byte <= span.start_byte && span.end_byte <= scope.end_byte
                };
                let Some(scope) = self
                    .shadows
                    .iter()
                    .rev()
                    .find(|(shadow, scope)| shadow == name && holds(*scope))
                    .map(|(_, scope)| *scope)
                else {
                    return;
                };
                self.bind(
                    name.to_owned(),
                    BindingSource::ExplicitType {
                        type_name: "#unknown".to_owned(),
                    },
                    scope,
                    span,
                );
            }
            self.push_call(
                CallSite::new(
                    name.to_owned(),
                    None,
                    type_args,
                    Some(self.callable_idx),
                    span,
                )
                .with_callback_args(callbacks),
            );
            return;
        }
        if let Some(qualified) = self.scope.nested_fns.get(name).cloned() {
            // A function item declared in this (or an enclosing) function body.
            self.push_call(
                CallSite::new(qualified, None, type_args, Some(self.callable_idx), span)
                    .with_callback_args(callbacks),
            );
            return;
        }
        if let Some(qualified) = self
            .low
            .mod_fn_callee(&[], name)
            .or_else(|| self.aliased_mod_fn(name))
        {
            // A function of an inline `mod` in this file (`iadd` inside `mod small`, or
            // `use with_std::intern_static;` imported at file level).
            self.push_call(
                CallSite::new(qualified, None, type_args, Some(self.callable_idx), span)
                    .with_callback_args(callbacks),
            );
            return;
        }
        if let Some(real) = self.low.ctx.external_real_name(name).map(str::to_owned) {
            self.push_call(
                CallSite::new(
                    real,
                    Some(name.to_owned()),
                    type_args,
                    Some(self.callable_idx),
                    span,
                )
                .with_callback_args(callbacks),
            );
            return;
        }
        if let Some(c_sym) = self.resolve_extern_c_symbol(name, span)
            && !self.low.ctx.local_fns.contains(name)
        {
            self.push_call(
                CallSite::new(c_sym, None, type_args, Some(self.callable_idx), span)
                    .with_callback_args(callbacks),
            );
            return;
        }
        let real = self
            .low
            .ctx
            .internal_real_name(name)
            .unwrap_or(name)
            .to_owned();
        if real == name
            && is_prelude_fn(name)
            && !self.low.ctx.local_fns.contains(name)
            && !self.low.ctx.is_internal_alias(name)
            && !self.low.ctx.has_internal_glob
        {
            // `size_of::<T>()`, `drop(x)`: the std prelude's `core::mem` functions.
            let qualifier = self.low.external_module_qualifier("core::mem");
            self.push_call(
                CallSite::new(
                    name.to_owned(),
                    Some(qualifier),
                    type_args,
                    Some(self.callable_idx),
                    span,
                )
                .with_callback_args(callbacks),
            );
            return;
        }
        self.push_call(
            CallSite::new(real, None, type_args, Some(self.callable_idx), span)
                .with_callback_args(callbacks),
        );
    }

    /// Returns `true` when `recv` resolves to a file-level `static`/`const` binding in this file.
    fn is_static_chain(&self, recv: &Chain) -> bool {
        !recv.text.contains('.')
            && (self.local_keys.contains(&recv.text)
                || self
                    .low
                    .hir
                    .bindings
                    .iter()
                    .any(|entry| entry.enclosing_callable.is_none() && entry.name == recv.text)
                || (!recv.text.is_empty()
                    && recv.text.chars().any(|ch| ch.is_ascii_uppercase())
                    && recv
                        .text
                        .chars()
                        .all(|ch| ch.is_ascii_uppercase() || ch.is_ascii_digit() || ch == '_')))
    }

    /// Records `Default::default()` calls inside struct literal field initializers
    /// (`Foo { bar: Default::default() }`) so `default()` resolves on `Foo`'s field type `bar`.
    fn note_struct_default_fields(&mut self, node: AstNode<'_>) {
        let fs = field_ids();
        let (Some(name_node), Some(body)) = two_fields(node, fs.name, fs.body) else {
            return;
        };
        let Some(struct_ty) = self.struct_type(name_node) else {
            return;
        };
        let ks = kinds();
        let node_span = self.span_of(node);
        let mut struct_temp: Option<String> = None;
        for_each_named_child(body, |child| {
            if child.kind_id() == ks.base_field_initializer {
                if let Some(val_node) = child.named_child(0)
                    && self.is_default_default_call(val_node)
                {
                    let s_temp = struct_temp.get_or_insert_with(|| {
                        let temp = self.temp_name();
                        self.bind(
                            temp.clone(),
                            BindingSource::ExplicitType {
                                type_name: struct_ty.clone(),
                            },
                            self.body_span,
                            node_span,
                        );
                        temp
                    });
                    drop(
                        self.default_field_targets
                            .insert(val_node.span().start_byte, s_temp.clone()),
                    );
                }
                return;
            }
            if child.kind_id() != ks.field_initializer {
                return;
            }
            let (Some(field_node), Some(val_node)) = two_fields(child, fs.field, fs.value) else {
                return;
            };
            let field_name = field_node.text(self.src);
            if self.is_default_default_call(val_node) {
                let s_temp = struct_temp.get_or_insert_with(|| {
                    let temp = self.temp_name();
                    self.bind(
                        temp.clone(),
                        BindingSource::ExplicitType {
                            type_name: struct_ty.clone(),
                        },
                        self.body_span,
                        node_span,
                    );
                    temp
                });
                let f_temp = self.temp_name();
                self.bind(
                    f_temp.clone(),
                    BindingSource::FieldAccess {
                        expr: format!("{s_temp}.{field_name}"),
                    },
                    self.body_span,
                    self.span_of(val_node),
                );
                drop(
                    self.default_field_targets
                        .insert(val_node.span().start_byte, f_temp),
                );
                return;
            }
            if let Some((fty, ok_ty)) = self
                .low
                .hir
                .types
                .iter()
                .find(|decl| decl.name == struct_ty)
                .and_then(|decl| {
                    let fty = decl
                        .fields
                        .iter()
                        .find(|field| field.name.as_deref() == Some(field_name))
                        .map(|field| field.type_name.clone())?;
                    let short = fty.rsplit(['.', ':']).next().unwrap_or(&fty);
                    let ok_ty = matches!(short, "Result" | "Option")
                        .then(|| {
                            decl.fields
                                .iter()
                                .find(|field| {
                                    field.name.as_deref() == Some(&format!("{field_name}{ELEM}"))
                                })
                                .map(|field| field.type_name.clone())
                        })
                        .flatten();
                    Some((fty, ok_ty))
                })
            {
                self.note_contextual_conversion(val_node, &fty, ok_ty.as_deref());
            }
        });
    }

    /// Returns `true` when `node` is a `Default::default()` or `core::default::Default::default()`
    /// call expression.
    fn is_default_default_call(&self, node: AstNode<'_>) -> bool {
        let ks = kinds();
        if node.kind_id() != ks.call_expression {
            return false;
        }
        let Some(func) = node.child_by_field_id(field_ids().function) else {
            return false;
        };
        if func.kind_id() != ks.scoped_identifier {
            return false;
        }
        let segs = path_segments(func, self.src);
        matches!(
            segs.as_slice(),
            [trait_name, method_name] if trait_name == "Default" && method_name == "default"
        ) || matches!(
            segs.as_slice(),
            [root, mid, trait_name, method_name]
                if matches!(root.as_str(), "core" | "std")
                    && mid == "default"
                    && trait_name == "Default"
                    && method_name == "default"
        )
    }

    /// Records `Default::default()` calls inside tuple struct constructors
    /// (`Self(Default::default())`, `Wrapper(Default::default())`) so `default()` resolves on
    /// the tuple field type (`Wrapper.0`).
    fn note_tuple_struct_default_fields(
        &mut self,
        name_node: AstNode<'_>,
        args: AstNode<'_>,
        node_span: Span,
    ) {
        let Some(struct_ty) = self.struct_type(name_node) else {
            return;
        };
        let mut struct_temp: Option<String> = None;
        for (idx, arg) in args.named_children().enumerate() {
            if self.is_default_default_call(arg) {
                let s_temp = struct_temp.get_or_insert_with(|| {
                    let temp = self.temp_name();
                    self.bind(
                        temp.clone(),
                        BindingSource::ExplicitType {
                            type_name: struct_ty.clone(),
                        },
                        self.body_span,
                        node_span,
                    );
                    temp
                });
                let f_temp = self.temp_name();
                self.bind(
                    f_temp.clone(),
                    BindingSource::FieldAccess {
                        expr: format!("{s_temp}.{idx}"),
                    },
                    self.body_span,
                    self.span_of(arg),
                );
                drop(
                    self.default_field_targets
                        .insert(arg.span().start_byte, f_temp),
                );
                continue;
            }
            let idx_name = idx.to_string();
            if let Some(fty) = self
                .low
                .hir
                .types
                .iter()
                .find(|decl| decl.name == struct_ty)
                .and_then(|decl| {
                    decl.fields
                        .iter()
                        .find(|field| field.name.as_deref() == Some(idx_name.as_str()))
                        .map(|field| field.type_name.clone())
                })
            {
                self.note_contextual_conversion(arg, &fty, None);
            }
        }
    }

    /// Records a tail-expression `Default::default()` in a function with a known concrete return
    /// type (`fn zero() -> Self { Default::default() }`) so `default()` resolves on that type.
    fn note_return_default_target(&mut self, block: AstNode<'_>) {
        let Some(tail) = block_tail_expr(block, self.src) else {
            return;
        };
        if !self.is_default_default_call(tail) {
            return;
        }
        let Some(callable) = self.low.hir.callables.get(self.callable_idx) else {
            return;
        };
        if callable.name == "default" {
            return;
        }
        let Some(ret_ty) = callable.return_types.first().cloned() else {
            return;
        };
        if ret_ty.is_empty()
            || ret_ty.contains('#')
            || ret_ty.starts_with("func(")
            || is_primitive(&ret_ty)
            || self.low.is_external(&ret_ty)
        {
            return;
        }
        let r_temp = self.temp_name();
        self.bind(
            r_temp.clone(),
            BindingSource::ExplicitType { type_name: ret_ty },
            self.body_span,
            self.span_of(tail),
        );
        drop(
            self.default_field_targets
                .insert(tail.span().start_byte, r_temp),
        );
    }

    /// Returns `true` when `recv` resolves in this file to `String` or `str`.
    fn is_string_chain(&self, recv: &Chain, span: Span) -> bool {
        if is_string_type_name(&recv.text) {
            return true;
        }
        self.resolve_local_chain_type(&recv.text, span, 0)
            .is_some_and(|ty| is_string_type_name(&ty))
    }

    /// Expands a path prefix whose head is shadowed by a block-scoped `use` alias
    /// (`use crate::flags::lowargs::ContextSeparator as Separator;` -> `Separator::new()`).
    fn expand_local_use_parents(&self, parents: &[String], span: Span) -> Vec<String> {
        let Some((head, tail)) = parents.split_first() else {
            return Vec::new();
        };
        if let Some((_, target, _)) = self.local_uses.iter().rev().find(|(alias, _, scope)| {
            alias == head && scope.start_byte <= span.start_byte && span.end_byte <= scope.end_byte
        }) {
            let mut out = target.clone();
            out.extend(tail.iter().cloned());
            return out;
        }
        parents.to_vec()
    }

    /// Lowers `.collect::<Container<Elem>>()` into a typed temporary carrying `#elem`, when
    /// the turbofish names a container with a known element type (`Vec<Haystack>`).
    fn collect_turbofish_chain(&mut self, raw_func: AstNode<'_>, span: Span) -> Option<Chain> {
        let ks = kinds();
        if raw_func.kind_id() != ks.generic_function {
            return None;
        }
        let args = raw_func.child_by_field_id(field_ids().type_arguments)?;
        let mut target_ty = None;
        for_each_named_child(args, |arg| {
            let arg_kind = arg.kind_id();
            if target_ty.is_none()
                && arg_kind != ks.lifetime
                && arg_kind != ks.type_binding
                && !ks.is_literal(arg_kind)
            {
                let lowered = self.lower_body_type(arg);
                if lowered.elem.as_deref().is_some_and(|elem| {
                    !elem.text.is_empty() && elem.text != "#unknown" && elem.text != "_"
                }) && !lowered.text.is_empty()
                    && lowered.text != "#unknown"
                {
                    target_ty = Some(lowered);
                }
            }
        });
        let ty = target_ty?;
        let temp = self.temp_name();
        self.low
            .push_typed_binding(&temp, &ty, self.callable_idx, self.body_span, span);
        Some(Chain::value(temp))
    }

    /// Binds `#elem` on both `(tx, rx)` endpoints of a channel constructor with a turbofish
    /// type argument (`let (tx, rx) = mpsc::channel::<Haystack>();`).
    fn bind_channel_turbofish(
        &mut self,
        pat: AstNode<'_>,
        value: AstNode<'_>,
        scope_span: Span,
        span: Span,
    ) {
        let ks = kinds();
        if value.kind_id() != ks.call_expression {
            return;
        }
        let Some(raw_func) = value.child_by_field_id(field_ids().function) else {
            return;
        };
        if raw_func.kind_id() != ks.generic_function {
            return;
        }
        let func = strip_generic(raw_func);
        let segs = path_segments(func, self.src);
        if !segs.last().is_some_and(|last| {
            matches!(
                last.as_str(),
                "channel" | "sync_channel" | "bounded" | "unbounded"
            )
        }) {
            return;
        }
        let Some(args) = raw_func.child_by_field_id(field_ids().type_arguments) else {
            return;
        };
        let mut lowered_args = Vec::new();
        for_each_named_child(args, |arg| {
            let arg_kind = arg.kind_id();
            if arg_kind != ks.lifetime && arg_kind != ks.type_binding && !ks.is_literal(arg_kind) {
                lowered_args.push(self.lower_body_type(arg));
            }
        });
        let [elem_ty] = lowered_args.as_slice() else {
            return;
        };
        if elem_ty.text.is_empty() || elem_ty.text == "#unknown" {
            return;
        }
        for idx in 0..2 {
            if let Some(sub_pat) = pat.named_child(idx)
                && let Some(name) = pattern_ident(sub_pat, self.src)
            {
                let bound_name = local_binding_name(&name);
                self.bind(
                    format!("{bound_name}{ELEM}"),
                    BindingSource::ExplicitType {
                        type_name: elem_ty.text.clone(),
                    },
                    scope_span,
                    span,
                );
            }
        }
    }

    /// Returns `true` when `recv` is untyped locally, an external/stdlib container type, or
    /// carries a synthetic `#elem` binding (so `.get()` / `.get_mut()` yields `Option<#elem>`
    /// rather than calling a workspace method such as `Captures::get`).
    fn is_container_or_external_chain(&self, recv: &Chain, span: Span) -> bool {
        if self
            .resolve_local_chain_type(&format!("{}{ELEM}", recv.text), span, 0)
            .is_some()
        {
            return true;
        }
        let Some(ty) = self.resolve_local_chain_type(&recv.text, span, 0) else {
            return true;
        };
        let base = ty
            .split('<')
            .next()
            .unwrap_or(&ty)
            .strip_suffix("#ext")
            .unwrap_or(&ty)
            .rsplit('.')
            .next()
            .unwrap_or(&ty);
        (self.low.is_external(&ty) && ty.contains('<'))
            || ty.contains('#')
            || is_std_non_trait_type(base)
            || is_map_type(base)
            || matches!(base, "slice" | "slice_u8" | "str" | "Option")
    }

    /// Returns `true` when `recv` is untyped locally, an `Option`, or an external/synthetic type
    /// (so `.take()` can be treated as an `Option`/iterator adapter rather than a workspace method).
    fn is_option_or_external_chain(&self, recv: &Chain, span: Span) -> bool {
        let Some(ty) = self.resolve_local_chain_type(&recv.text, span, 0) else {
            return true;
        };
        let base = ty
            .split('<')
            .next()
            .unwrap_or(&ty)
            .strip_suffix("#ext")
            .unwrap_or(&ty)
            .rsplit('.')
            .next()
            .unwrap_or(&ty);
        base == "Option" || self.low.is_external(&ty) || ty.contains('#')
    }

    /// Resolves a bare `use inline_mod::func;` alias to its qualified inline-module function name
    /// (`with_std.intern_static`), when `name` aliases a function of a local inline `mod`.
    fn aliased_mod_fn(&self, name: &str) -> Option<String> {
        let expanded = self.low.ctx.alias(name)?;
        let (real, parents) = expanded.split_last()?;
        if parents.is_empty() {
            return None;
        }
        self.low.mod_fn_callee(parents, real)
    }

    /// Returns `true` when `recv` resolves in this file to a std map (`HashMap`, `BTreeMap`,
    /// `IndexMap`) or an iterator over one.
    fn is_map_chain(&self, recv: &Chain, span: Span) -> bool {
        if recv.optional {
            return false;
        }
        let target = recv.elem_of.as_deref().unwrap_or(recv);
        if target.text.ends_with(')') {
            return false;
        }
        self.resolve_local_chain_type(&target.text, span, 0)
            .is_some_and(|ty| {
                let head = ty.split('<').next().unwrap_or(&ty);
                let base = head
                    .strip_suffix("#ext")
                    .unwrap_or(head)
                    .rsplit('.')
                    .next()
                    .unwrap_or(head);
                is_map_type(base)
                    || (base.ends_with("Map")
                        && (self
                            .resolve_local_chain_type(&format!("{}{KEY}", target.text), span, 0)
                            .is_some()
                            || self.low.has_callable_binding(
                                self.callable_idx,
                                &format!("{}{KEY}", target.text),
                            )))
            })
    }

    /// Returns the key chain (`map#key`) for a map chain or an iterator over one.
    fn map_key_chain(recv: &Chain) -> Option<Chain> {
        let target = recv.elem_of.as_deref().unwrap_or(recv);
        if target.optional || target.text.ends_with(')') {
            return None;
        }
        Some(Chain::value(format!("{}{KEY}", target.text)))
    }

    /// Returns `true` when `recv` resolves in this file to `core::ptr::NonNull<T>`.
    fn is_nonnull_chain(&self, recv: &Chain, span: Span) -> bool {
        !recv.optional
            && !self.is_in_repo_type("NonNull")
            && self
                .resolve_local_chain_type(&recv.text, span, 0)
                .is_some_and(|ty| {
                    let base = ty
                        .split('<')
                        .next()
                        .unwrap_or(&ty)
                        .strip_suffix("#ext")
                        .unwrap_or(&ty)
                        .rsplit('.')
                        .next()
                        .unwrap_or(&ty);
                    base == "NonNull"
                })
    }

    /// Builds a synthetic optional 2-tuple temp for `slice.split_first()` / `slice.split_last()`
    /// where `#0` is the element (`#elem`) and `#1` is the remaining slice (preserving `#elem`).
    fn split_slice_chain(&mut self, recv: Chain, span: Span) -> Chain {
        let temp = self.temp_name();
        let recv_text = recv.text.clone();
        let elem = self.elem_chain(recv, span);
        self.bind(
            format!("{temp}#0"),
            BindingSource::FieldAccess {
                expr: elem.text.clone(),
            },
            self.body_span,
            span,
        );
        self.bind(
            format!("{temp}#1"),
            BindingSource::FieldAccess { expr: recv_text },
            self.body_span,
            span,
        );
        self.bind(
            format!("{temp}#1{ELEM}"),
            BindingSource::FieldAccess { expr: elem.text },
            self.body_span,
            span,
        );
        Chain::optional(temp)
    }

    /// Builds a synthetic 2-tuple temp for `slice.split_at(mid)` / `slice.split_at_mut(mid)`
    /// where both `#0` and `#1` are slices preserving `recv`'s type and `#elem`.
    fn split_at_slice_chain(&mut self, recv: Chain, span: Span) -> Chain {
        let temp = self.temp_name();
        let recv_text = recv.text.clone();
        let elem = self.elem_chain(recv, span);
        for slot in ["#0", "#1"] {
            self.bind(
                format!("{temp}{slot}"),
                BindingSource::FieldAccess {
                    expr: recv_text.clone(),
                },
                self.body_span,
                span,
            );
            self.bind(
                format!("{temp}{slot}{ELEM}"),
                BindingSource::FieldAccess {
                    expr: elem.text.clone(),
                },
                self.body_span,
                span,
            );
        }
        Chain::value(temp)
    }

    /// Returns `true` when `recv` resolves in this file to a raw pointer (`*const T` / `*mut T`).
    fn is_pointer_chain(&self, recv: &Chain, span: Span) -> bool {
        !recv.optional
            && self
                .resolve_local_chain_type(&recv.text, span, 0)
                .as_deref()
                == Some("pointer")
    }

    /// Returns `true` when `name` has already been bound in the current callable.
    fn has_local_binding(&self, name: &str) -> bool {
        self.low.hir.bindings.iter().rev().any(|binding| {
            binding.name == name && binding.enclosing_callable == Some(self.callable_idx)
        })
    }

    /// Returns `true` when `recv` is a generic type imported from another workspace file
    /// (`use cell::Cell; c: Cell<Node>`): its `get`/`pop` are its own methods, typed by their
    /// declared results, not container element accesses.
    fn is_imported_workspace_generic(&self, recv: &Chain, span: Span) -> bool {
        if recv.optional {
            return false;
        }
        let Some(ty) = self.resolve_local_chain_type(&recv.text, span, 0) else {
            return false;
        };
        let Some((base, _)) = ty.split_once('<') else {
            return false;
        };
        !self.low.ctx.local_types.contains(base)
            && self.low.ctx.is_internal_alias(base)
            && !self.low.is_external(base)
    }

    /// Returns `true` when `name` is declared locally or imported from the workspace in this file.
    fn is_in_repo_type(&self, name: &str) -> bool {
        self.low.ctx.local_types.contains(name) || self.low.ctx.is_internal_alias(name)
    }

    /// Peels transparent std smart-pointer constructors (`Box::new`, `Arc::new`, `NonNull::new`, etc.).
    fn std_wrapper_ctor_chain(
        &mut self,
        parents: &[String],
        name: &str,
        node: AstNode<'_>,
    ) -> Option<Chain> {
        let wrap = parents.last().map(String::as_str)?;
        if self.low.ctx.local_types.contains(wrap) {
            return None;
        }
        if matches!(wrap, "Rc" | "Arc") && matches!(name, "get_mut" | "try_unwrap" | "into_inner") {
            return self
                .first_arg_chain(node)
                .map(|inner| Chain::optional(inner.text));
        }
        if matches!(wrap, "Rc" | "Arc") && matches!(name, "make_mut" | "downgrade") {
            return self.first_arg_chain(node);
        }
        if self.is_in_repo_type(wrap) {
            return None;
        }
        if wrap == "NonNull" && name == "new_unchecked" {
            let span = self.span_of(node);
            return self.first_arg_chain(node).map(|inner| {
                if self.is_pointer_chain(&inner, span) {
                    self.elem_chain(inner, span)
                } else {
                    inner
                }
            });
        }
        if wrap == "mem" && matches!(name, "take" | "replace") {
            return self.first_arg_chain(node);
        }
        if (matches!(wrap, "Box" | "Rc" | "Arc" | "Pin" | "ManuallyDrop")
            && matches!(name, "new" | "new_unchecked"))
            || (matches!(wrap, "Rc" | "Arc") && name == "clone")
            || (matches!(wrap, "Pin" | "ManuallyDrop")
                && matches!(name, "into_inner" | "into_inner_unchecked"))
        {
            return self.first_arg_chain(node);
        }
        if matches!(wrap, "RefCell" | "Cell" | "Mutex" | "RwLock" | "UnsafeCell")
            && name == "new"
            && let Some(inner) = self.first_arg_chain(node)
        {
            let span = self.span_of(node);
            let temp = self.temp_name();
            self.bind(
                temp.clone(),
                BindingSource::ExplicitType {
                    type_name: wrap.to_owned(),
                },
                self.body_span,
                span,
            );
            self.bind(
                format!("{temp}{ELEM}"),
                BindingSource::FieldAccess { expr: inner.text },
                self.body_span,
                span,
            );
            return Some(Chain::value(temp));
        }
        if wrap == "NonNull" && name == "new" {
            return self
                .first_arg_chain(node)
                .map(|inner| Chain::optional(inner.text));
        }
        None
    }

    /// Binds a typed temporary when an in-repo `String`/`Vec`/`Box` shadows a stdlib qualifier.
    fn bind_in_repo_shadowed(&mut self, qual: String, span: Span) -> String {
        if matches!(qual.as_str(), "String" | "Vec" | "Box") && self.is_in_repo_type(&qual) {
            let temp = self.temp_name();
            self.bind(
                temp.clone(),
                BindingSource::ExplicitType { type_name: qual },
                self.body_span,
                span,
            );
            temp
        } else {
            qual
        }
    }

    /// Records the call of the value the expression `func` yields (`make()(1)`,
    /// `OPS[1](x)`): a call with no name, which the core reports as written.
    fn value_call(&mut self, func: AstNode<'_>, type_args: Vec<String>, span: Span) {
        // A closure written and called in place (`(|| { .. })()`) is the code around it:
        // its body is walked where it stands, and the call names nothing else.
        let mut written = func;
        while written.kind_id() == kinds().parenthesized_expression
            && let Some(inner) = written.named_child(0)
        {
            written = inner;
        }
        if written.kind_id() == kinds().closure_expression {
            return;
        }
        let qualifier = self
            .chain(func)
            .filter(|chain| !chain.optional)
            .and_then(|chain| {
                (!chain.text.contains('#')
                    || self
                        .low
                        .has_callable_binding(self.callable_idx, &chain.text)
                    || self
                        .resolve_local_chain_type(&chain.text, span, 0)
                        .is_some())
                .then_some(chain.text)
            })
            .unwrap_or_else(|| collapse_ws(func.text(self.src)));
        self.push_call(CallSite::new(
            "__call__".to_owned(),
            Some(qualifier),
            type_args,
            Some(self.callable_idx),
            span,
        ));
    }

    /// The qualifier of an inherent method call on a value of the primitive type `prim`:
    /// the path `core.<prim>`, or a local of that type where a variable named `core` is in
    /// scope and would be read as the head of the path.
    fn primitive_qualifier(&mut self, prim: &str, span: Span) -> String {
        if self
            .low
            .has_non_fn_local_in_scope(self.callable_idx, "core", span)
        {
            let temp = self.temp_name();
            let type_name = if prim == "Iterator" {
                self.low
                    .external_type_text(&["core".to_owned()], "Iterator")
            } else {
                prim.to_owned()
            };
            self.bind(
                temp.clone(),
                BindingSource::ExplicitType { type_name },
                self.body_span,
                span,
            );
            return temp;
        }
        self.low.note_external_root("core");
        format!("core.{prim}")
    }

    /// Guards inherent stdlib methods on primitives, `Option`, `Result`, and `NonNull` so they
    /// never dispatch to foreign-type trait impls in the workspace.
    fn std_inherent_method_qualifier(
        &mut self,
        chain_text: &str,
        method: &str,
        span: Span,
    ) -> Option<String> {
        let resolved_ty = self.resolve_local_chain_type(chain_text, span, 0)?;
        if is_primitive(&resolved_ty) {
            if resolved_ty == "str"
                && is_std_string_method(method)
                && !self
                    .low
                    .ctx
                    .owner_methods
                    .get("str")
                    .is_some_and(|methods| methods.contains(method))
            {
                return Some(self.primitive_qualifier("str", span));
            }
            if resolved_ty != "str" && is_primitive_inherent_method(&resolved_ty, method) {
                return Some(self.primitive_qualifier(&resolved_ty, span));
            }
        }
        let slice_ty = resolved_ty
            .strip_prefix("Box<")
            .and_then(|inner| inner.strip_suffix('>'))
            .unwrap_or(&resolved_ty);
        if matches!(slice_ty, "slice" | "slice_u8")
            && matches!(
                method,
                "len"
                    | "is_empty"
                    | "first"
                    | "last"
                    | "first_mut"
                    | "last_mut"
                    | "get"
                    | "get_mut"
                    | "split_at"
                    | "split_at_mut"
                    | "as_ptr"
                    | "as_mut_ptr"
                    | "iter"
                    | "iter_mut"
            )
            && !self
                .low
                .ctx
                .owner_methods
                .get(slice_ty)
                .is_some_and(|methods| methods.contains(method))
        {
            return Some(self.primitive_qualifier("slice", span));
        }
        let base_ty = resolved_ty
            .split('<')
            .next()
            .unwrap_or(&resolved_ty)
            .strip_suffix("#ext")
            .unwrap_or(&resolved_ty)
            .rsplit('.')
            .next()
            .unwrap_or(&resolved_ty);
        if base_ty == "Option" && !self.is_in_repo_type("Option") && is_std_option_method(method) {
            return Some(self.primitive_qualifier("Option", span));
        }
        if base_ty == "Result" && !self.is_in_repo_type("Result") && is_std_result_method(method) {
            return Some(self.primitive_qualifier("Result", span));
        }
        if base_ty == "NonNull" && !self.is_in_repo_type("NonNull") && is_std_nonnull_method(method)
        {
            self.low.note_external_root("core");
            return Some("core.NonNull".to_owned());
        }
        None
    }

    /// Returns `true` when `recv`'s local type declares `method` in this file.
    fn has_local_owner_method(&self, recv: &Chain, method: &str, span: Span) -> bool {
        if recv.optional {
            return false;
        }
        let Some(ty) = self.resolve_local_chain_type(&recv.text, span, 0) else {
            return false;
        };
        let base = ty.split('<').next().unwrap_or(&ty);
        self.low
            .ctx
            .owner_methods
            .get(base)
            .is_some_and(|methods| methods.contains(method))
    }

    /// Returns `true` when `recv`'s local type declares `method` in this file returning a
    /// different type than `recv` itself (e.g. `impl Foo { fn as_ref(&self) -> Bar }`).
    fn has_non_identity_method(&self, recv: &Chain, method: &str, span: Span) -> bool {
        if recv.optional {
            return false;
        }
        let Some(ty) = self.resolve_local_chain_type(&recv.text, span, 0) else {
            return false;
        };
        let base = ty.split('<').next().unwrap_or(&ty);
        if base.is_empty()
            || base.contains('#')
            || self.low.is_external(base)
            || is_primitive(base)
            || is_std_non_trait_type(base)
        {
            return false;
        }
        self.low
            .find_callable(Some(base), method)
            .and_then(|callable| callable.return_types.first())
            .is_some_and(|ret| {
                let ret_base = ret.split('<').next().unwrap_or(ret);
                !ret_base.is_empty() && ret_base != base && ret_base != "Self"
            })
    }

    /// Returns `true` when `method` is declared in this file with a `-> Self` return type on
    /// `recv`'s local type or one of its implemented traits.
    fn is_self_return_method(&self, recv: &Chain, method: &str, span: Span) -> bool {
        if recv.optional || self.low.ctx.self_return_methods.is_empty() {
            return false;
        }
        let Some(ty) = self.resolve_local_chain_type(&recv.text, span, 0) else {
            return false;
        };
        let base = ty.split('<').next().unwrap_or(&ty);
        if self
            .low
            .ctx
            .self_return_methods
            .get(base)
            .is_some_and(|methods| methods.contains(method))
        {
            return true;
        }
        self.low
            .ctx
            .impl_traits_by_owner
            .get(base)
            .is_some_and(|traits| {
                traits.iter().any(|tr| {
                    self.low
                        .ctx
                        .self_return_methods
                        .get(tr)
                        .is_some_and(|methods| methods.contains(method))
                })
            })
    }

    /// Returns `true` when `base` is a local workspace type without a `#elem` companion that
    /// declares its own iterator-returning `adapter_method` (`iter`, `iter_mut`, `values`, etc.).
    fn is_custom_iter_method(&self, base: &Chain, adapter_method: &str, span: Span) -> bool {
        if base.optional {
            return false;
        }
        let direct_elem = format!("{}{ELEM}", base.text);
        if self
            .low
            .has_callable_binding(self.callable_idx, &direct_elem)
            || self
                .resolve_local_chain_type(&direct_elem, span, 0)
                .is_some()
        {
            return false;
        }
        let Some(ty) = self.resolve_local_chain_type(&base.text, span, 0) else {
            return false;
        };
        let base_ty = ty.split('<').next().unwrap_or(&ty);
        if base_ty.is_empty()
            || base_ty.contains('#')
            || self.low.is_external(base_ty)
            || is_primitive(base_ty)
            || is_std_non_trait_type(base_ty)
            || is_map_type(base_ty)
            || matches!(base_ty, "slice" | "slice_u8" | "pointer")
        {
            return false;
        }
        self.low
            .ctx
            .owner_methods
            .get(base_ty)
            .is_some_and(|methods| methods.contains(adapter_method))
    }

    /// Returns `true` when `"Ok"`, `"Err"`, or `"Some"` is shadowed by an explicit non-stdlib
    /// import in this file or enclosing block (e.g. `use custom_error::Ok;`).
    fn is_shadowed_prelude_ctor(&self, name: &str, span: Span) -> bool {
        if !matches!(name, "Ok" | "Err" | "Some") || self.low.ctx.local_types.contains(name) {
            return false;
        }
        if self.low.ctx.is_internal_alias(name) {
            return true;
        }
        if self.local_uses.iter().any(|(alias, segs, scope)| {
            alias == name
                && scope.start_byte <= span.start_byte
                && span.end_byte <= scope.end_byte
                && !segs.first().is_some_and(|root| is_std_root(root))
        }) {
            return true;
        }
        self.low
            .ctx
            .external
            .get(name)
            .and_then(|segs| segs.first())
            .is_some_and(|root| !is_std_root(root))
    }

    /// Guards derived std trait methods (`Clone`, `Hash`, `PartialOrd`, `Ord`, `PartialEq`,
    /// `Debug`) on types that derive the trait without an explicit impl, preventing `Deref`
    /// supertypes from hijacking `wrapper.clone()` / `wrapper.hash()` / `wrapper.partial_cmp()`.
    fn derived_std_trait_qualifier(
        &mut self,
        chain_text: &str,
        method: &str,
        span: Span,
    ) -> Option<String> {
        if self.low.ctx.derived_std_traits.is_empty() {
            return None;
        }
        let trait_name = match method {
            "clone" => "Clone",
            "hash" => "Hash",
            "partial_cmp" => "PartialOrd",
            "cmp" => "Ord",
            "eq" | "ne" => "PartialEq",
            "fmt" => "Debug",
            _ => return None,
        };
        let resolved = self.resolve_local_chain_type(chain_text, span, 0)?;
        let base_ty = resolved.split('<').next().unwrap_or(&resolved);
        let derives_trait = self
            .low
            .ctx
            .derived_std_traits
            .get(base_ty)
            .is_some_and(|traits| traits.contains(trait_name));
        let has_explicit_method = self
            .low
            .ctx
            .owner_methods
            .get(base_ty)
            .is_some_and(|methods| methods.contains(method));
        if derives_trait && !has_explicit_method {
            self.low.note_external_root("core");
            return Some(format!("core.{trait_name}"));
        }
        None
    }

    /// Guards std `Iterator` combinators (`.map()`, `.filter()`, etc.) called on an iterator
    /// adapter (`.iter()`, `.iter_mut()`, `.into_iter()`, ...) over a slice or std `Vec` so
    /// slice-extension traits (`[T]::map`) never hijack `slice.iter().map(...)`.
    fn slice_iter_method_qualifier(
        &mut self,
        chain: &Chain,
        method: &str,
        span: Span,
    ) -> Option<String> {
        if !is_std_iterator_method(method) {
            return None;
        }
        let base = chain.elem_of.as_deref()?;
        let last_call = chain
            .text
            .strip_suffix("()")
            .and_then(|head| head.rsplit('.').next())?;
        if !matches!(
            last_call,
            "iter"
                | "iter_mut"
                | "into_iter"
                | "cloned"
                | "copied"
                | "filter"
                | "rev"
                | "skip"
                | "take"
                | "peekable"
                | "enumerate"
                | "values"
                | "values_mut"
                | "into_values"
                | "drain"
        ) {
            return None;
        }
        let base_ty = self.resolve_local_chain_type(&base.text, span, 0)?;
        let base_clean = base_ty
            .split('<')
            .next()
            .unwrap_or(&base_ty)
            .strip_suffix("#ext")
            .unwrap_or(&base_ty)
            .rsplit('.')
            .next()
            .unwrap_or(&base_ty);
        if matches!(base_clean, "slice" | "slice_u8")
            || (base_clean == "Vec" && !self.is_in_repo_type("Vec"))
        {
            return Some(self.primitive_qualifier("Iterator", span));
        }
        None
    }

    /// Lowers the concrete type of a UFCS `<Type as Trait>::method` path to its qualifier when
    /// `Type` is `Self` or a concrete workspace type (not a generic type parameter or primitive).
    fn ufcs_concrete_qualifier(&mut self, ty_node: AstNode<'_>, span: Span) -> Option<String> {
        let ks = kinds();
        let mut inner = ty_node;
        while inner.kind_id() == ks.reference_type {
            inner = inner.child_by_field_id(field_ids().type_kw)?;
        }
        if inner.text(self.src).trim() == "Self" {
            return Some(self.self_type_root());
        }
        let lowered = self.lower_body_type(inner);
        let text = lowered.text;
        let base = text.split('<').next().unwrap_or(&text);
        if base.is_empty()
            || base.contains('#')
            || self.low.is_external(base)
            || is_primitive(base)
            || is_std_non_trait_type(base)
            || self.scope.generics.contains_key(base)
        {
            return None;
        }
        Some(self.bind_in_repo_shadowed(base.to_owned(), span))
    }

    /// Returns the primitive type of a std `core::sync::atomic::Atomic*` receiver
    /// (`AtomicUsize` -> `"usize"`, etc.).
    fn atomic_primitive_type(&self, recv: &Chain, span: Span) -> Option<&'static str> {
        let ty = self.resolve_local_chain_type(&recv.text, span, 0)?;
        let base = ty
            .split('<')
            .next()
            .unwrap_or(&ty)
            .strip_suffix("#ext")
            .unwrap_or(&ty)
            .rsplit('.')
            .next()
            .unwrap_or(&ty);
        match base {
            "AtomicUsize" => Some("usize"),
            "AtomicIsize" => Some("isize"),
            "AtomicU64" => Some("u64"),
            "AtomicI64" => Some("i64"),
            "AtomicU32" => Some("u32"),
            "AtomicI32" => Some("i32"),
            "AtomicU16" => Some("u16"),
            "AtomicI16" => Some("i16"),
            "AtomicU8" => Some("u8"),
            "AtomicI8" => Some("i8"),
            "AtomicBool" => Some("bool"),
            _ => None,
        }
    }

    /// Returns `true` when `recv` resolves in this file to `core::cell::Cell`, whose
    /// `.get()` / `.replace()` return `#elem` directly.
    fn is_copy_cell_chain(&self, recv: &Chain, span: Span) -> bool {
        !recv.optional
            && self
                .resolve_local_chain_type(&recv.text, span, 0)
                .is_some_and(|ty| {
                    let base = ty
                        .split('<')
                        .next()
                        .unwrap_or(&ty)
                        .strip_suffix("#ext")
                        .unwrap_or(&ty)
                        .rsplit('.')
                        .next()
                        .unwrap_or(&ty);
                    matches!(base, "Cell" | "UnsafeCell" | "SyncUnsafeCell")
                })
    }

    /// Returns `true` when `recv` resolves in this file to a std interior-mutability cell
    /// (`RefCell`, `Cell`, `UnsafeCell`, `Mutex`, `RwLock`, `OnceLock`, `OnceCell`, `LazyLock`).
    fn is_cell_chain(&self, recv: &Chain, span: Span) -> bool {
        if recv.optional {
            return false;
        }
        if self.external_self().as_deref() == Some(recv.text.as_str())
            && is_cell_type(&recv.text)
            && self.scope.self_elem.is_some()
        {
            return true;
        }
        self.resolve_local_chain_type(&recv.text, span, 0)
            .is_some_and(|ty| {
                is_cell_type(&ty)
                    || self
                        .low
                        .hir
                        .types
                        .iter()
                        .find(|decl| decl.kind == TypeKind::Alias && decl.name == ty)
                        .and_then(|decl| decl.alias_target.as_deref())
                        .is_some_and(is_cell_type)
            })
    }

    /// Returns `true` when `recv` resolves in this file to a std lock (`std::sync::Mutex`,
    /// `std::sync::RwLock`) whose `.lock()` / `.read()` / `.write()` returns `LockResult<Guard<T>>`.
    fn is_lock_result_chain(&self, recv: &Chain, span: Span) -> bool {
        if recv.optional {
            return false;
        }
        if self.external_self().as_deref() == Some(recv.text.as_str())
            && is_lock_result_type(&recv.text)
            && self.scope.self_elem.is_some()
        {
            return true;
        }
        self.resolve_local_chain_type(&recv.text, span, 0)
            .is_some_and(|ty| is_lock_result_type(&ty) && !self.is_internal_lock_type(&ty))
    }

    /// Returns `true` when `type_name` is a crate-internal or locally declared `Mutex`/`RwLock`
    /// (rather than `std::sync::Mutex`/`RwLock`).
    fn is_internal_lock_type(&self, type_name: &str) -> bool {
        let stripped = strip_smart_pointer_text(type_name);
        let head = stripped.split('<').next().unwrap_or(stripped);
        if head.ends_with("#ext") || head.contains('.') {
            return false;
        }
        matches!(head, "Mutex" | "RwLock")
            && (self.low.ctx.is_internal_alias(head) || self.low.ctx.local_types.contains(head))
    }

    /// Returns `true` when `recv` resolves locally to `AtomicPtr<T>` (std or re-exported).
    fn is_atomic_ptr_chain(&self, recv: &Chain, span: Span) -> bool {
        self.resolve_local_chain_type(&recv.text, span, 0)
            .is_some_and(|ty| {
                let head = ty.split('<').next().unwrap_or(&ty);
                let base = head
                    .strip_suffix("#ext")
                    .unwrap_or(head)
                    .rsplit('.')
                    .next()
                    .unwrap_or(head);
                base == "AtomicPtr"
            })
    }

    /// Returns `true` when `recv` is explicitly bound as a `Pin<...>` wrapper (e.g.
    /// `self: Pin<&mut Self>`), so `.as_mut()` / `.as_ref()` is `Pin::as_mut` / `Pin::as_ref`.
    fn is_pin_chain(&self, recv: &Chain, span: Span) -> bool {
        if recv.text == "self" && self.scope.has_pin_self {
            return true;
        }
        self.low
            .find_binding_in_scope(self.callable_idx, &recv.text, span)
            .is_some_and(|binding| {
                matches!(
                    &binding.source,
                    BindingSource::ExplicitType { type_name } if type_name.starts_with("Pin<")
                )
            })
    }

    /// Returns `true` when `recv` resolves in this file to a lock/shared-mut wrapper whose
    /// `.read()` / `.write()` / `.lock()` returns a guard directly over `#elem`.
    fn is_direct_lock_chain(&self, recv: &Chain, span: Span) -> bool {
        !recv.optional
            && self
                .resolve_local_chain_type(&recv.text, span, 0)
                .is_some_and(|ty| is_direct_lock_type(&ty))
    }

    /// Returns `true` when `recv` resolves in this file to a non-stdlib generic wrapper type
    /// (such as `Gc<T>`) with a known `#elem` type argument.
    fn is_wrapper_chain(&self, recv: &Chain, span: Span) -> bool {
        if recv.optional || recv.text.ends_with(')') {
            return false;
        }
        let Some(ty) = self.resolve_local_chain_type(&recv.text, span, 0) else {
            return false;
        };
        let base = ty.rsplit('.').next().unwrap_or(&ty);
        if ty.is_empty() || ty.contains('#') || is_cell_type(&ty) || is_non_wrapper_container(base)
        {
            return false;
        }
        self.resolve_local_chain_type(&format!("{}{ELEM}", recv.text), span, 0)
            .is_some_and(|elem| !elem.is_empty() && elem != "#unknown")
    }

    /// Returns `true` when `recv` is a non-reference generic wrapper value whose `*recv`
    /// dereferences to its `#elem` type argument.
    fn is_deref_wrapper_chain(&self, recv: &Chain, span: Span) -> bool {
        !self.ref_locals.contains(&recv.text) && self.is_wrapper_chain(recv, span)
    }

    /// Resolves a dotted chain (`self.wtr`, `self.standard.wtr`, `scope_ptr`) to its lowered
    /// type string using only bindings, fields, and callables already lowered in this file.
    fn resolve_local_chain_type(&self, chain: &str, span: Span, depth: u8) -> Option<String> {
        if depth > 4 {
            return None;
        }
        if chain.contains('#')
            && let Some(binding) = self
                .low
                .find_binding_in_scope(self.callable_idx, chain, span)
        {
            match &binding.source {
                BindingSource::ExplicitType { type_name } => {
                    return Some(strip_smart_pointer_text(type_name).to_owned());
                }
                BindingSource::FieldAccess { expr } => {
                    return self.resolve_local_chain_type(expr, span, depth.saturating_add(1));
                }
                BindingSource::CallReturn {
                    expr,
                    return_index: 0,
                } => return self.resolve_local_chain_type(expr, span, depth.saturating_add(1)),
                BindingSource::CallReturn {
                    expr: _,
                    return_index: _,
                }
                | BindingSource::CollectionElem { collection: _ }
                | BindingSource::CollectionKey { collection: _ }
                | BindingSource::Alias { target: _ }
                | BindingSource::Merged { targets: _ }
                | BindingSource::FunctionValue { target: _ }
                | BindingSource::OrFallback {
                    declared: _,
                    fallback: _,
                }
                | BindingSource::LambdaParam {
                    call: _,
                    arg_index: _,
                    param_index: _,
                    declared: _,
                } => {}
            }
        }
        let mut parts = chain.split('.');
        let head = parts.next()?;
        let mut current = self.resolve_chain_head_type(head, span, depth)?;
        for seg in parts {
            let stripped = strip_smart_pointer_text(&current);
            let base_type = stripped.split('<').next().unwrap_or(stripped);
            if let Some(method) = seg.strip_suffix("()") {
                if !self.low.ctx.pointer_fns.is_empty()
                    && self
                        .low
                        .ctx
                        .pointer_fns
                        .contains(&(Some(base_type.to_owned()), method.to_owned()))
                {
                    "pointer".clone_into(&mut current);
                } else if !self.low.ctx.cell_return_fns.is_empty()
                    && let Some(cell) = self
                        .low
                        .ctx
                        .cell_return_fns
                        .get(&(Some(base_type.to_owned()), method.to_owned()))
                {
                    cell.clone_into(&mut current);
                } else if let Some(callable) = self.low.find_callable(Some(base_type), method) {
                    current = callable.return_types.first().cloned()?;
                } else {
                    // A std method whose result the library fixes (`s.trim()` is a `str`).
                    let unmarked = base_type.strip_suffix("#ext").unwrap_or(base_type);
                    let short = unmarked.rsplit(['.', ':']).next().unwrap_or(unmarked);
                    if self.is_in_repo_type(short) {
                        return None;
                    }
                    current = match std_returns::external_member_return(true, short, method, 0)? {
                        "Self" => short.to_owned(),
                        "Option" | "Result" | "LockResult" | "Iterator" | "tuple" => return None,
                        ret => ret.to_owned(),
                    };
                }
            } else {
                let raw_field_ty = self
                    .low
                    .find_type(base_type)
                    .and_then(|decl| {
                        decl.fields
                            .iter()
                            .find(|field| field.name.as_deref() == Some(seg))
                    })
                    .map(|field| field.type_name.clone())?;
                current = raw_field_ty
                    .strip_suffix("#generic")
                    .and_then(|param| self.scope.generics.get(param).and_then(Option::as_ref))
                    .cloned()
                    .unwrap_or(raw_field_ty);
            }
        }
        Some(strip_smart_pointer_text(&current).to_owned())
    }

    /// Resolves the first segment of a dotted chain (`self`, `foo()`, a local binding, or a
    /// type name) to its lowered type string.
    fn resolve_chain_head_type(&self, head: &str, span: Span, depth: u8) -> Option<String> {
        if head == "self" || head == "Self" {
            return self
                .scope
                .self_text
                .clone()
                .or_else(|| self.scope.owner.clone());
        }
        if let Some(callee) = head.strip_suffix("()") {
            if !self.low.ctx.pointer_fns.is_empty()
                && self
                    .low
                    .ctx
                    .pointer_fns
                    .contains(&(None, callee.to_owned()))
            {
                return Some("pointer".to_owned());
            }
            if !self.low.ctx.cell_return_fns.is_empty()
                && let Some(cell) = self.low.ctx.cell_return_fns.get(&(None, callee.to_owned()))
            {
                return Some(cell.clone());
            }
            let callable = self.low.find_callable(None, callee)?;
            return callable.return_types.first().cloned();
        }
        if let Some(binding) = self
            .low
            .find_binding_in_scope(self.callable_idx, head, span)
        {
            return match &binding.source {
                BindingSource::ExplicitType { type_name } => Some(type_name.clone()),
                BindingSource::FieldAccess { expr } => {
                    self.resolve_local_chain_type(expr, span, depth.saturating_add(1))
                }
                BindingSource::CallReturn {
                    expr,
                    return_index: 0,
                } => self.resolve_local_chain_type(expr, span, depth.saturating_add(1)),
                BindingSource::CallReturn {
                    expr: _,
                    return_index: _,
                }
                | BindingSource::CollectionElem { collection: _ }
                | BindingSource::CollectionKey { collection: _ }
                | BindingSource::Alias { target: _ }
                | BindingSource::Merged { targets: _ }
                | BindingSource::FunctionValue { target: _ }
                | BindingSource::OrFallback {
                    declared: _,
                    fallback: _,
                }
                | BindingSource::LambdaParam {
                    call: _,
                    arg_index: _,
                    param_index: _,
                    declared: _,
                } => None,
            };
        }
        if self.low.ctx.local_types.contains(head) || self.low.ctx.owner_methods.contains_key(head)
        {
            return Some(head.to_owned());
        }
        // A std value the chain names by its type (`str` for a literal, `Path` for
        // `Path::new(p)`).
        ((is_primitive(head) && head != "pointer")
            || matches!(head, "String" | "Path" | "PathBuf" | "OsStr" | "OsString"))
        .then(|| head.to_owned())
    }

    /// Whether a called type-like `name` is a value rather than a type: a shadowed prelude
    /// constructor, or a name spelled as a constant (`HOOK()`), a `static`/`const` fn pointer.
    fn names_callable_value(&self, name: &str, span: Span) -> bool {
        self.is_shadowed_prelude_ctor(name, span)
            || (is_constant_name(name) && !self.low.ctx.local_types.contains(name))
            // `const F: fn(i32) -> i32 = add;`: a one-letter constant this file declares.
            || self.low.decls.is_fn_const(name)
    }

    /// The call target a fn item named as a value (`a::helper`, `local_helper`,
    /// `Self::helper`) is called by, spelled as the call `value()` would be (`self__a.helper`
    /// for `qualifier.callee`): what a local bound to it runs when called. `None` for any
    /// other value (a local, a type, a constant, a field).
    fn fn_item_value_target(&mut self, value: AstNode<'_>) -> Option<String> {
        let site = self.fn_item_site(value)?;
        Some(match site.qualifier {
            Some(qualifier) => format!("{qualifier}.{}", site.callee),
            None => site.callee,
        })
    }

    /// The call site a call of the fn item `value` names would be: see
    /// [`Self::fn_item_value_target`].
    fn fn_item_site(&mut self, value: AstNode<'_>) -> Option<CallSite> {
        let ks = kinds();
        let span = self.span_of(value);
        let kind = value.kind_id();
        let before = self.low.hir.calls.len();
        if kind == ks.identifier {
            let name = value.text(self.src).to_owned();
            if is_type_like(&name) || is_constant_name(&name) || self.is_local_value(&name, span) {
                return None;
            }
            let names_fn = self.scope.nested_fns.contains_key(&name)
                || self.low.ctx.local_fns.contains(&name)
                || self.low.ctx.is_internal_alias(&name)
                || self.low.mod_fn_callee(&[], &name).is_some();
            if !names_fn {
                return None;
            }
            self.bare_call(&name, Vec::new(), Vec::new(), span);
        } else if kind == ks.scoped_identifier {
            let segments = path_segments(value, self.src);
            let last = segments.last()?;
            if segments.len() < 2 || is_type_like(last) || is_constant_name(last) {
                return None;
            }
            self.scoped_call(value, None, Vec::new(), Vec::new(), span);
        } else {
            return None;
        }
        let recorded = if self.low.hir.calls.len() == before.saturating_add(1) {
            self.low.hir.calls.pop()
        } else {
            None
        };
        self.low.hir.calls.truncate(before);
        recorded.filter(|site| !site.macro_invocation && !site.function_reference)
    }

    /// Records the functions a table (`[add, sub]`) or a struct field's initial value
    /// (`Handler { run: add }`) holds.
    fn note_held_fn_references(&mut self, node: AstNode<'_>) {
        if node.kind_id() == kinds().array_expression {
            let elems: Vec<AstNode<'_>> = node.named_children().collect();
            for elem in elems {
                self.note_fn_reference(elem);
            }
        } else if let Some(value) = node.child_by_field_id(field_ids().value) {
            self.note_fn_reference(value);
        } else {
            // A shorthand field (`Handler { run }`) names a local, not a function.
        }
    }

    /// Records the fn item the value expression `value` names (an array element, a struct
    /// field's initial value) as a reference to it: named here, called elsewhere.
    pub(crate) fn note_fn_reference(&mut self, value: AstNode<'_>) {
        if let Some(site) = self.fn_item_site(value) {
            self.push_call(site.with_function_reference(true));
        }
    }

    /// Returns `true` when `name` is a non-function local (parameter or `let`) at `span`.
    fn is_local_value(&self, name: &str, span: Span) -> bool {
        let holds =
            |scope: Span| scope.start_byte <= span.start_byte && span.end_byte <= scope.end_byte;
        if self
            .shadows
            .iter()
            .any(|(shadow, scope)| shadow == name && holds(*scope))
        {
            return true;
        }
        let bound_name = if name == "this" { "this#local" } else { name };
        self.low
            .has_non_fn_local_in_scope(self.callable_idx, bound_name, span)
    }

    /// Like [`Self::type_path_qualifier`], but uses a `::`-free alias so receiver chains
    /// (`crate__assets_metadata__AssetsMetadata.new().save()`) are not split on `::`.
    fn type_chain_qualifier(&mut self, parents: &[String], ty: String, span: Span) -> String {
        match parents.split_last() {
            Some((_, module)) if !module.is_empty() => {
                self.low.mod_fn_callee(module, &ty).unwrap_or_else(|| {
                    self.low
                        .ctx
                        .module_path_spec(module, self.low.in_inline_mod)
                        .map_or_else(
                            || ty.clone(),
                            |spec| self.low.module_chain_callee(&spec, &ty, span),
                        )
                })
            }
            _ => ty,
        }
    }

    /// The qualifier of a call through the type path `parents` whose type is `ty`:
    /// `proto::h1::dispatch::Server::new(..)` names the `Server` of that module (an import
    /// of it, as for type paths), not any `Server` of the crate.
    fn type_path_qualifier(&mut self, parents: &[String], ty: String, span: Span) -> String {
        match parents.split_last() {
            Some((_, module)) if !module.is_empty() => {
                self.low.mod_fn_callee(module, &ty).unwrap_or_else(|| {
                    self.low
                        .ctx
                        .module_path_spec(module, self.low.in_inline_mod)
                        .map_or_else(
                            || ty.clone(),
                            |spec| self.low.module_call_callee(&spec, &ty, span),
                        )
                })
            }
            _ => ty,
        }
    }

    /// The qualifier of a call through a qualified trait associated type
    /// (`<F as Parser<I>>::Error::from_error_kind(..)`): the `where`-clause bound on
    /// `<F as Parser<I>>::Error` if any, else `Parser.Error#assoc` (which resolves through
    /// `Parser`'s `#assoc.Error` bound). `None` for std traits or non-qualified paths.
    fn qualified_assoc_qualifier(&self, func: AstNode<'_>, parents: &[String]) -> Option<String> {
        let ks = kinds();
        let path = func.child_by_field_id(field_ids().path)?;
        let path_kind = path.kind_id();
        if path_kind != ks.scoped_type_identifier && path_kind != ks.scoped_identifier {
            return None;
        }
        let base = path.child_by_field_id(field_ids().path)?;
        if base.kind_id() != ks.bracketed_type {
            return None;
        }
        let assoc = path.child_by_field_id(field_ids().name)?.text(self.src);
        if !is_type_like(assoc) {
            return None;
        }
        let trait_name = parents.iter().rev().nth(1)?;
        if !is_type_like(trait_name) {
            return None;
        }
        let is_std = prelude_module(trait_name).is_some()
            || self
                .low
                .ctx
                .external
                .get(trait_name)
                .and_then(|segs| segs.first())
                .is_some_and(|root| is_std_root(root))
            || parents.first().is_some_and(|root| is_std_root(root));
        if is_std {
            return None;
        }
        if let Some(bound) = self
            .scope
            .assoc_bounds
            .get(&(trait_name.clone(), assoc.to_owned()))
        {
            return Some(bound.clone());
        }
        let real_trait = self
            .low
            .ctx
            .internal_real_name(trait_name)
            .unwrap_or(trait_name);
        Some(format!("{real_trait}.{assoc}#assoc"))
    }

    /// The qualifier of a call through an associated type of a type parameter
    /// (`OM::Output::bind(..)` with `OM: OutputMode`): the `where`-clause bound on
    /// `OM::Output` if any, else `OutputMode.Output#assoc`, the associated type of the
    /// parameter's one in-repo bound, which the trait types with a `#assoc.Output` field.
    /// With no such bound, or several, it stays `OM.Output#assoc` (the spelling of the type
    /// `OM::Output`). `None` unless `parents` is `param::Assoc`.
    fn assoc_path_qualifier(&self, parents: &[String]) -> Option<String> {
        let [param, assoc] = parents else {
            return None;
        };
        if !is_type_like(assoc) {
            return None;
        }
        if let Some(bound) = self.scope.assoc_bounds.get(&(param.clone(), assoc.clone())) {
            return Some(bound.clone());
        }
        let chosen = self.scope.generics.get(param)?;
        let owner = match chosen {
            Some(bound)
                if !self.scope.bounds.contains_key(param) && !bound.contains(['#', '<', ' ']) =>
            {
                bound.as_str()
            }
            _ => param.as_str(),
        };
        Some(format!("{owner}.{assoc}#assoc"))
    }

    /// Returns `true` when `recv` resolves to a known workspace type (not stdlib, primitive,
    /// external, or `#`-tagged), so an external-trait UFCS call like
    /// `ser::SerializeSeq::serialize_element(self, val)` can be rewritten to a receiver call.
    fn is_workspace_receiver(&self, recv: &Chain, span: Span) -> bool {
        if recv.optional {
            return false;
        }
        if recv.text == "self" {
            return self.external_self().is_none() && self.scope.self_text.is_some();
        }
        let Some(ty) = self.resolve_local_chain_type(&recv.text, span, 0) else {
            return false;
        };
        let base = ty.split('<').next().unwrap_or(&ty);
        !base.is_empty()
            && !base.contains('#')
            && !self.low.is_external(base)
            && prelude_module(base).is_none()
            && !is_primitive(base)
    }

    /// Emits a call on a multi-bound generic type parameter (`E::from_external_error`) via a
    /// synthetic temporary carrying all of the parameter's bounds. Returns `true` if emitted.
    fn try_multi_bound_static_call(
        &mut self,
        ty: &str,
        name: &str,
        type_args: &[String],
        callbacks: &[String],
        span: Span,
    ) -> bool {
        let Some(all_bounds) = self.scope.bounds.get(ty).cloned() else {
            return false;
        };
        let Some(Some(chosen)) = self.scope.generics.get(ty).cloned() else {
            return false;
        };
        if chosen.contains('#') {
            return false;
        }
        let temp = self.temp_name();
        self.low.push_binding(
            Binding::new(
                temp.clone(),
                BindingSource::ExplicitType { type_name: chosen },
                Some(self.callable_idx),
                self.body_span,
                span,
            )
            .with_bounds(all_bounds),
        );
        self.push_call(
            CallSite::new(
                name.to_owned(),
                Some(temp),
                type_args.to_vec(),
                Some(self.callable_idx),
                span,
            )
            .with_callback_args(callbacks.to_vec()),
        );
        true
    }

    /// Rewrites an external-trait UFCS call (`ser::SerializeSeq::serialize_element(self, val)`)
    /// whose first argument is a known workspace receiver into a receiver method call. Returns
    /// `true` if rewritten. Never rewrites constructors (`::new`, `::new_*`) or std wrapper types.
    fn try_external_ufcs_call(
        &mut self,
        parents: &[String],
        name: &str,
        args: Option<AstNode<'_>>,
        type_args: &[String],
        callbacks: &[String],
        span: Span,
    ) -> bool {
        let Some(last) = parents.last() else {
            return false;
        };
        if !is_type_like(last)
            || is_std_non_trait_type(last)
            || self.low.ctx.impl_traits_by_owner.contains_key(last)
            || name == "new"
            || name.starts_with("new_")
            || matches!(
                name,
                "from_raw"
                    | "into_raw"
                    | "into_inner"
                    | "into_inner_unchecked"
                    | "drop"
                    | "default"
                    | "with_capacity"
            )
        {
            return false;
        }
        let Some(arg_list) = args else {
            return false;
        };
        let Some(first_arg) = arg_list.named_child(0) else {
            return false;
        };
        let Some(recv) = self.chain(first_arg) else {
            return false;
        };
        let is_fmt_ufcs = matches!(last.as_str(), "Display" | "Debug") && name == "fmt";
        let allow_fmt = is_fmt_ufcs
            && !recv.optional
            && !is_primitive(&recv.text)
            && !is_std_non_trait_type(&recv.text);
        if !self.is_workspace_receiver(&recv, span) && !allow_fmt {
            return false;
        }
        let mut call = CallSite::new(
            name.to_owned(),
            Some(recv.text),
            type_args.to_vec(),
            Some(self.callable_idx),
            span,
        )
        .with_callback_args(callbacks.to_vec())
        // The path names the trait: only its impl runs, never a same-named method of
        // another trait the receiver implements (`fmt::Display::fmt` on a `Debug` type).
        .with_via_trait(Some(last.clone()));
        call.arg_count = count_args(arg_list).and_then(|count| count.checked_sub(1));
        self.push_call(call);
        true
    }

    /// Rewrites an external-trait associated function call (`de::Error::invalid_type(..)`)
    /// whose inferred `Self` type comes from the enclosing `impl`'s matching associated type
    /// (`type Error = Error;`) or the enclosing function's concrete workspace return/error type.
    fn try_external_return_trait_call(
        &mut self,
        root: &str,
        parents: &[String],
        name: &str,
        type_args: &[String],
        callbacks: &[String],
        span: Span,
    ) -> bool {
        if is_std_root(root)
            || is_primitive(root)
            || name == "new"
            || name.starts_with("new_")
            || matches!(
                name,
                "default"
                    | "from"
                    | "into"
                    | "clone"
                    | "drop"
                    | "fmt"
                    | "eq"
                    | "ne"
                    | "cmp"
                    | "partial_cmp"
                    | "hash"
                    | "len"
                    | "is_empty"
                    | "get"
                    | "set"
                    | "push"
                    | "pop"
                    | "iter"
                    | "next"
                    | "read"
                    | "write"
                    | "open"
                    | "close"
                    | "build"
                    | "parse"
                    | "run"
            )
        {
            return false;
        }
        let Some(last) = parents.last() else {
            return false;
        };
        if !is_type_like(last) || is_std_non_trait_type(last) {
            return false;
        }
        let is_concrete_workspace_ty = |ty: &str| -> bool {
            !ty.is_empty()
                && !ty.contains(['#', '<', '(', ' '])
                && !self.low.is_external(ty)
                && !is_primitive(ty)
                && !is_std_non_trait_type(ty)
                && (self.low.ctx.local_types.contains(ty) || self.low.ctx.is_internal_alias(ty))
        };
        let target_ty = self
            .scope
            .assoc_bounds
            .get(&("Self".to_owned(), last.clone()))
            .filter(|ty| is_concrete_workspace_ty(ty))
            .cloned()
            .or_else(|| {
                if !last.ends_with("Error") {
                    return None;
                }
                let callable = self.low.hir.callables.get(self.callable_idx)?;
                callable
                    .return_types
                    .get(3)
                    .filter(|ty| is_concrete_workspace_ty(ty))
                    .or_else(|| {
                        callable
                            .return_types
                            .first()
                            .filter(|ty| ty.ends_with("Error") && is_concrete_workspace_ty(ty))
                    })
                    .cloned()
            });
        let Some(qualifier) = target_ty else {
            return false;
        };
        self.push_call(
            CallSite::new(
                name.to_owned(),
                Some(qualifier),
                type_args.to_vec(),
                Some(self.callable_idx),
                span,
            )
            .with_path_qualifier(true)
            .with_callback_args(callbacks.to_vec()),
        );
        true
    }

    /// Emits a path call (`Type::new`, `Self::helper`, `module::func`, `syn::parse2`).
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches slice/UFCS, assoc paths, and internal/external path roots"
    )]
    fn scoped_call(
        &mut self,
        func: AstNode<'_>,
        args: Option<AstNode<'_>>,
        type_args: Vec<String>,
        callbacks: Vec<String>,
        span: Span,
    ) {
        let segments = path_segments(func, self.src);
        let Some((name, raw_parents)) = segments.split_last() else {
            return;
        };
        let expanded_parents = self.expand_local_use_parents(raw_parents, span);
        let parents = expanded_parents.as_slice();
        if self.remap.is_some()
            && parents.first().map(String::as_str) == Some("crate")
            && parents.get(1).map(String::as_str) == Some("__private")
        {
            return;
        }
        let is_module_prelude_fn = matches!(name.as_str(), "Ok" | "Err" | "Some")
            && !parents.is_empty()
            && parents.iter().all(|seg| !is_type_like(seg))
            && !parents.first().is_some_and(|root| is_std_root(root));
        if is_type_like(name) && !is_module_prelude_fn {
            return;
        }
        if self.try_slice_ufcs_call(func, name, args, &type_args, &callbacks, span) {
            return;
        }
        let mut via_trait = None;
        let qualifier = if let Some(qual) = self.qualified_assoc_qualifier(func, parents) {
            qual
        } else if let Some((ty_node, trait_node)) = ufcs_type_and_trait(func)
            && let Some(qual) = self.ufcs_concrete_qualifier(ty_node, span)
        {
            // `<Page as Render>::render(p)` runs `Render`'s impl for `Page`, never an
            // inherent `Page::render`.
            via_trait = ufcs_trait_name(trait_node, self.src);
            qual
        } else if let [only_parent] = raw_parents
            && let Some(qualified) = self.block_type_at(only_parent, span)
        {
            qualified
        } else {
            match self.low.resolve_root(parents) {
                PathRoot::Internal(Some(ty)) => {
                    if let Some(assoc) = self.assoc_path_qualifier(parents) {
                        assoc
                    } else if self
                        .try_multi_bound_static_call(&ty, name, &type_args, &callbacks, span)
                    {
                        return;
                    } else {
                        match self.scope.generics.get(&ty) {
                            Some(Some(bound)) if !bound.contains('#') => bound.clone(),
                            Some(_) | None => self.type_path_qualifier(parents, ty, span),
                        }
                    }
                }
                PathRoot::Internal(None) => {
                    self.internal_mod_scoped_call(parents, name, type_args, callbacks, span);
                    return;
                }
                PathRoot::SelfType => self.self_type_root(),
                PathRoot::External(root) => {
                    if let Some(qual) = self.try_primitive_scoped_call(
                        &root, parents, name, &type_args, &callbacks, span,
                    ) {
                        if qual.is_empty() {
                            return;
                        }
                        qual
                    } else if self
                        .try_std_ext_scoped_call(parents, name, &type_args, &callbacks, span)
                        || self.try_ext_impl_trait_scoped_call(
                            parents, name, &type_args, &callbacks, span,
                        )
                        || self.try_external_ufcs_call(
                            parents, name, args, &type_args, &callbacks, span,
                        )
                        || self.try_external_return_trait_call(
                            &root, parents, name, &type_args, &callbacks, span,
                        )
                    {
                        return;
                    } else {
                        self.external_scoped_qualifier(root, parents, span)
                    }
                }
                PathRoot::Unknown => func
                    .child_by_field_id(field_ids().path)
                    .map_or_else(String::new, |path| collapse_ws(path.text(self.src))),
            }
        };
        if qualifier.is_empty() {
            return;
        }
        let mut is_path = true;
        let final_qualifier = if matches!(qualifier.as_str(), "String" | "Vec" | "Box")
            && self.is_in_repo_type(&qualifier)
        {
            let temp = self.temp_name();
            self.bind(
                temp.clone(),
                BindingSource::ExplicitType {
                    type_name: qualifier,
                },
                self.body_span,
                span,
            );
            is_path = false;
            temp
        } else {
            qualifier
        };
        self.push_call(
            CallSite::new(
                name.clone(),
                Some(final_qualifier),
                type_args,
                Some(self.callable_idx),
                span,
            )
            .with_path_qualifier(is_path)
            .with_callback_args(callbacks)
            .with_via_trait(via_trait),
        );
    }

    /// Emits a crate-internal module-qualified free-function call (`flags::generate_man_page()`,
    /// `super::take()`, `scalar::iadd()`).
    fn internal_mod_scoped_call(
        &mut self,
        parents: &[String],
        name: &str,
        type_args: Vec<String>,
        callbacks: Vec<String>,
        span: Span,
    ) {
        if let Some(qualified) = self.low.mod_fn_callee(parents, name) {
            self.push_call(
                CallSite::new(qualified, None, type_args, Some(self.callable_idx), span)
                    .with_callback_args(callbacks),
            );
            return;
        }
        if let Some(c_sym) = self.low.ctx.extern_c_symbol_in_mod_path(parents, name) {
            self.push_call(
                CallSite::new(
                    c_sym.to_owned(),
                    None,
                    type_args,
                    Some(self.callable_idx),
                    span,
                )
                .with_callback_args(callbacks),
            );
            return;
        }
        // RUST-1: `super::helper()` / `self::helper()` inside an inline module that stays in
        // this file names an unqualified item of the module it lands in, never the current
        // module's same-named (qualified) one that a bare call would pick.
        let supers = parents.iter().filter(|seg| *seg == "super").count();
        if !parents.is_empty()
            && parents
                .iter()
                .all(|seg| matches!(seg.as_str(), "self" | "super"))
            && supers > 0
            && supers <= self.low.mod_path.len()
        {
            self.push_call(
                CallSite::new(
                    name.to_owned(),
                    None,
                    type_args,
                    Some(self.callable_idx),
                    span,
                )
                .with_callback_args(callbacks),
            );
            return;
        }
        if let Some(module) = self
            .low
            .ctx
            .module_path_spec(parents, self.low.in_inline_mod)
        {
            let qualifier = self.low.external_module_qualifier(&module);
            self.push_call(
                CallSite::new(
                    name.to_owned(),
                    Some(qualifier),
                    type_args,
                    Some(self.callable_idx),
                    span,
                )
                .with_path_qualifier(true)
                .with_callback_args(callbacks),
            );
            return;
        }
        self.bare_call(name, type_args, callbacks, span);
    }

    /// Handles a primitive path call (`u64::error_halfscale()`): inside `impl Trait for u64`
    /// returns `Self`, otherwise emits a call through a `u64`-typed temporary so extension
    /// trait methods on primitives resolve before falling back to `core::primitive`. Returns
    /// `Some(String::new())` when already emitted, `Some(qual)` to emit with `qual`, or `None`.
    fn try_primitive_scoped_call(
        &mut self,
        root: &str,
        parents: &[String],
        name: &str,
        type_args: &[String],
        callbacks: &[String],
        span: Span,
    ) -> Option<String> {
        let is_inherent_delegate = self
            .low
            .hir
            .callables
            .get(self.callable_idx)
            .is_some_and(|callable| callable.name == name);
        if !is_primitive(root) || parents.len() != 1 || is_inherent_delegate {
            return None;
        }
        if self.scope.owner.as_deref() == Some(root) {
            return Some(self.self_type_root());
        }
        let temp = self.temp_name();
        self.bind(
            temp.clone(),
            BindingSource::ExplicitType {
                type_name: root.to_owned(),
            },
            self.body_span,
            span,
        );
        self.push_call(
            CallSite::new(
                name.to_owned(),
                Some(temp),
                type_args.to_vec(),
                Some(self.callable_idx),
                span,
            )
            .with_callback_args(callbacks.to_vec()),
        );
        Some(String::new())
    }

    /// Emits a call to an in-file extension-trait method on a stdlib type (`Vec::from_par_iter`)
    /// through a typed temporary so `impl Trait for Vec<T>` resolves instead of `ext::alloc`.
    fn try_std_ext_scoped_call(
        &mut self,
        parents: &[String],
        name: &str,
        type_args: &[String],
        callbacks: &[String],
        span: Span,
    ) -> bool {
        let [ty_name] = parents else {
            return false;
        };
        if !is_std_non_trait_type(ty_name)
            || !self
                .low
                .ctx
                .owner_methods
                .get(ty_name)
                .is_some_and(|methods| methods.contains(name))
        {
            return false;
        }
        let temp = self.temp_name();
        self.bind(
            temp.clone(),
            BindingSource::ExplicitType {
                type_name: ty_name.clone(),
            },
            self.body_span,
            span,
        );
        self.push_call(
            CallSite::new(
                name.to_owned(),
                Some(temp),
                type_args.to_vec(),
                Some(self.callable_idx),
                span,
            )
            .with_callback_args(callbacks.to_vec()),
        );
        true
    }

    /// Emits a scoped call on an external concrete type (`ReadDir::as_ref(val)`) that has an
    /// in-file `impl WorkspaceTrait for ReadDir` by qualifying through that workspace trait,
    /// allowing blanket supertraits (`Custom -> CustomType -> AsRefValue`) to resolve.
    fn try_ext_impl_trait_scoped_call(
        &mut self,
        parents: &[String],
        name: &str,
        type_args: &[String],
        callbacks: &[String],
        span: Span,
    ) -> bool {
        let Some(ty_name) = parents.last() else {
            return false;
        };
        if is_primitive(ty_name)
            || name == "new"
            || name.starts_with("new_")
            || name.starts_with("from_")
            || matches!(
                name,
                "default"
                    | "from"
                    | "open"
                    | "create"
                    | "bind"
                    | "connect"
                    | "with_capacity"
                    | "read_dir"
                    | "metadata"
            )
        {
            return false;
        }
        let Some(traits) = self.low.ctx.impl_traits_by_owner.get(ty_name) else {
            return false;
        };
        let Some(trait_name) = traits
            .iter()
            .find(|tr| {
                (self.low.ctx.local_types.contains(tr.as_str())
                    && self
                        .low
                        .ctx
                        .owner_methods
                        .get(tr.as_str())
                        .is_none_or(|methods| methods.contains(name)))
                    || self.low.ctx.is_internal_alias(tr)
            })
            .cloned()
        else {
            return false;
        };
        self.push_call(
            CallSite::new(
                name.to_owned(),
                Some(trait_name),
                type_args.to_vec(),
                Some(self.callable_idx),
                span,
            )
            .with_path_qualifier(true)
            .with_callback_args(callbacks.to_vec()),
        );
        true
    }

    /// Emits a UFCS call on a slice/array type (`<&[T]>::into_par_iter(self)`) via a typed
    /// temporary so extension-method resolution matches `impl Trait for &[T]`.
    fn try_slice_ufcs_call(
        &mut self,
        func: AstNode<'_>,
        name: &str,
        args: Option<AstNode<'_>>,
        type_args: &[String],
        callbacks: &[String],
        span: Span,
    ) -> bool {
        let Some(slice_ty) = slice_ufcs_type(func, self.src) else {
            return false;
        };
        let temp = self.temp_name();
        self.bind(
            temp.clone(),
            BindingSource::ExplicitType {
                type_name: slice_ty.to_owned(),
            },
            self.body_span,
            span,
        );
        let mut call = CallSite::new(
            name.to_owned(),
            Some(temp),
            type_args.to_vec(),
            Some(self.callable_idx),
            span,
        )
        .with_callback_args(callbacks.to_vec());
        call.arg_count = args
            .and_then(count_args)
            .and_then(|count| count.checked_sub(1));
        self.push_call(call);
        true
    }

    /// Computes the qualifier for an external path call (`std::mem::take`, `app::assets::build`,
    /// `tool::cli::CommandReaderBuilder::new`).
    fn external_scoped_qualifier(
        &mut self,
        root: String,
        parents: &[String],
        span: Span,
    ) -> String {
        self.low.note_external_root(&root);
        if is_std_root(&root) {
            // `std::sync::OnceLock::new()`, `std::fs::read_to_string(..)`: the module (and
            // type) the path names, so its boundary is `ext::std::sync.OnceLock.new` rather
            // than the crate root's `ext::std.new`, which every such call would share.
            if let [_, module @ .., last] = parents
                && !module.is_empty()
                && module.iter().all(|seg| !is_type_like(seg))
            {
                let module_path = format!("{root}::{}", module.join("::"));
                return if is_type_like(last) {
                    self.low.module_call_callee(&module_path, last, span)
                } else {
                    self.low
                        .external_module_qualifier(&format!("{module_path}::{last}"))
                };
            }
            if let [_, last] = parents
                && !is_type_like(last)
            {
                return self
                    .low
                    .external_module_qualifier(&format!("{root}::{last}"));
            }
            return root;
        }
        let expanded = self.low.ctx.expand_external(parents);
        // `use std::fs; fs::read(..)`: the imported std module, spelled in full so the
        // boundary is `ext::std::fs.read`.
        if parents.len() == 1
            && expanded.len() >= 2
            && expanded.first().is_some_and(|head| is_std_root(head))
            && expanded.iter().all(|seg| !is_type_like(seg))
        {
            return self.low.external_module_qualifier(&expanded.join("::"));
        }
        // RUST3-5: `use std::fs; fs::File::open(..)`: a type of the imported std module,
        // named as the fully spelled path is (`ext::std::fs.File.open`).
        if parents.len() >= 2
            && expanded.first().is_some_and(|head| is_std_root(head))
            && let Some((ty, module)) = expanded.split_last()
            && is_type_like(ty)
            && module.len() >= 2
            && module.iter().all(|seg| !is_type_like(seg))
        {
            return self.low.module_call_callee(&module.join("::"), ty, span);
        }
        if expanded.len() >= 2 && !expanded.first().is_some_and(|first| is_std_root(first)) {
            if expanded.iter().all(|seg| !is_type_like(seg)) {
                return self.low.external_module_qualifier(&expanded.join("::"));
            }
            if parents.len() >= 2
                && let Some((ty, module)) = expanded.split_last()
                && is_type_like(ty)
                && !module.is_empty()
                && module.iter().all(|seg| !is_type_like(seg))
            {
                return self.low.module_call_callee(&module.join("::"), ty, span);
            }
        }
        parents.join("::")
    }

    /// Whether `name` at `span` is bound by a block-local `use` to a non-type workspace fn.
    fn is_local_fn_use(&self, name: &str, span: Span) -> bool {
        self.local_uses
            .iter()
            .rev()
            .find(|(alias, _, scope)| {
                alias == name
                    && scope.start_byte <= span.start_byte
                    && span.end_byte <= scope.end_byte
            })
            .is_some_and(|(_, segs, _)| {
                segs.last().is_some_and(|last| !is_type_like(last))
                    && !segs.first().is_some_and(|root| is_std_root(root))
            })
    }

    /// Collects function-reference arguments (`map(helper)`, `map(Self::helper)`).
    fn callback_args(&mut self, args: AstNode<'_>) -> Vec<String> {
        let ks = kinds();
        let out = Vec::new();
        for_each_named_child(args, |arg| {
            let arg_kind = arg.kind_id();
            if arg_kind == ks.identifier {
                let name = arg.text(self.src);
                let span = self.span_of(arg);
                let real = self.low.ctx.internal_real_name(name).unwrap_or(name);
                let is_fn_ref = !self.pattern_names.contains(name)
                    && !self.is_local_value(name, span)
                    && (self.low.ctx.local_fns.contains(name)
                        || self.low.ctx.local_fns.contains(real)
                        || (self.low.ctx.is_internal_alias(name) && !is_type_like(real))
                        || self.is_local_fn_use(name, span));
                if is_fn_ref {
                    // Emit a `function_reference` call site at `arg`'s span so both local and
                    // imported bare callbacks resolve through imports and feed `call_signature`.
                    let before = self.low.hir.calls.len();
                    self.bare_call(name, Vec::new(), Vec::new(), span);
                    self.mark_fn_references(before);
                }
            } else if arg_kind == ks.scoped_identifier {
                let segments = path_segments(arg, self.src);
                if let Some((last, parents)) = segments.split_last()
                    && !is_type_like(last)
                {
                    let before = self.low.hir.calls.len();
                    self.scoped_call(arg, None, Vec::new(), Vec::new(), self.span_of(arg));
                    // A workspace function is named here and called by the callee; a
                    // library one stays the boundary it is.
                    if matches!(
                        self.low.ctx.resolve_path(parents),
                        PathRoot::Internal(_) | PathRoot::SelfType
                    ) {
                        self.mark_fn_references(before);
                    }
                }
            } else {
                // Other argument expressions are not function references.
            }
        });
        out
    }

    /// Marks the call sites recorded since `before` as references to the functions they
    /// name (`map(helper)`), not calls of them.
    fn mark_fn_references(&mut self, before: usize) {
        for site in self.low.hir.calls.iter_mut().skip(before) {
            if !site.macro_invocation {
                site.function_reference = true;
            }
        }
    }

    /// Parses a function-local `thread_local! { static KEY: Ty = expr; }` block so `KEY` is
    /// typed in the enclosing function body and `KEY.with(|v| ...)` binds `v` to `&Ty`.
    fn walk_thread_local_macro(&mut self, tokens: AstNode<'_>, macro_span: Span) {
        if self
            .low
            .hir
            .callables
            .get(self.callable_idx)
            .is_some_and(|callable| callable.is_initializer)
        {
            // Module-level `thread_local!` statics are already emitted by `macro_static_item`.
            return;
        }
        let Some(synthetic) = infer::wrap_thread_local_mod(tokens.text(self.src)) else {
            return;
        };
        let ks = kinds();
        let fs = field_ids();
        let body_span = self.body_span;
        let callable_idx = self.callable_idx;
        if parse_with(&synthetic, |parsed| {
            let root = AstNode::new(parsed.root_node());
            if root.has_error() {
                return;
            }
            let Some(mod_body) = find_kind(root, ks.declaration_list) else {
                return;
            };
            for_each_named_child(mod_body, |child| {
                if child.kind_id() == ks.static_item
                    && let (Some(name_node), Some(ty_node)) = two_fields(child, fs.name, fs.type_kw)
                {
                    let key_name = name_node.text(&synthetic).to_owned();
                    let ty_text = ty_node.text(&synthetic).trim();
                    let ty =
                        lower_synthetic_type_text(&self.low.ctx, &self.low.block_scopes, ty_text);
                    self.low.push_typed_binding(
                        &key_name,
                        &ty,
                        callable_idx,
                        body_span,
                        macro_span,
                    );
                    let _: bool = self.local_keys.insert(key_name);
                }
            });
        })
        .is_ok()
        {}
    }

    /// Lowers a macro invocation into a `name!` call site.
    fn macro_call(&mut self, node: AstNode<'_>) {
        let macro_fid = field_ids().macro_kw;
        let token_tree_kind = kinds().token_tree;
        let mut mac_opt = None;
        let mut tokens_opt = None;
        let mut cursor = node.walk();
        if cursor.goto_first_child() {
            loop {
                let raw = cursor.node();
                if mac_opt.is_none() && cursor.field_id().map_or(0, NonZeroU16::get) == macro_fid {
                    mac_opt = Some(AstNode::new(raw));
                } else if tokens_opt.is_none() && raw.is_named() && raw.kind_id() == token_tree_kind
                {
                    tokens_opt = Some(AstNode::new(raw));
                } else {
                    // Punctuation or other child.
                }
                if mac_opt.is_some() && tokens_opt.is_some() {
                    break;
                }
                if !cursor.goto_next_sibling() {
                    break;
                }
            }
        }
        let Some(mac) = mac_opt else {
            return;
        };
        let segments = path_segments(mac, self.src);
        let Some((name, parents)) = segments.split_last() else {
            return;
        };
        let span = self.span_of(node);
        if let Some(tokens) = tokens_opt {
            if name == "thread_local" {
                self.walk_thread_local_macro(tokens, span);
            }
            self.macro_args(tokens, name);
        }
        if parents.is_empty() {
            self.bare_macro_call(name, span);
            return;
        }
        let expanded_parents = self.expand_local_use_parents(parents, span);
        let resolved_parents = expanded_parents.as_slice();
        if self.remap.is_some()
            && resolved_parents.first().map(String::as_str) == Some("crate")
            && resolved_parents.get(1).map(String::as_str) == Some("__private")
        {
            return;
        }
        if let PathRoot::External(root) = self.low.resolve_root(resolved_parents) {
            let full = self.low.ctx.expand_external(resolved_parents);
            let qual_root = full
                .first()
                .filter(|head| is_std_root(head))
                .cloned()
                .unwrap_or(root);
            self.low.note_external_root(&qual_root);
            self.push_call(
                CallSite::new(
                    format!("{name}!"),
                    Some(qual_root),
                    Vec::new(),
                    Some(self.callable_idx),
                    span,
                )
                .with_macro_invocation(true),
            );
        } else {
            self.internal_path_macro_call(resolved_parents, name, node);
        }
    }

    /// Lowers a bare (unqualified) macro invocation, preserving local/imported macro namespace
    /// separation and normalizing imported std macros (`use std::env; env!`).
    fn bare_macro_call(&mut self, name: &str, span: Span) {
        if self.low.macros.contains(name) || self.low.ctx.local_macros.contains(name) {
            self.push_call(
                CallSite::new(
                    name.to_owned(),
                    None,
                    Vec::new(),
                    Some(self.callable_idx),
                    span,
                )
                .with_macro_invocation(true),
            );
            return;
        }
        let local_use_target = self
            .local_uses
            .iter()
            .rev()
            .find(|(alias, _, scope)| {
                alias == name
                    && scope.start_byte <= span.start_byte
                    && span.end_byte <= scope.end_byte
            })
            .map(|(_, segs, _)| segs);
        let std_macro = local_use_target
            .or_else(|| self.low.ctx.external.get(name))
            .and_then(|expanded| {
                let root = expanded.first().filter(|head| is_std_root(head))?;
                let real = expanded.last().map_or(name, String::as_str);
                Some((root.clone(), real.to_owned()))
            });
        if let Some((root, real)) = std_macro {
            self.low.note_external_root(&root);
            self.push_call(
                CallSite::new(
                    format!("{real}!"),
                    Some(root),
                    Vec::new(),
                    Some(self.callable_idx),
                    span,
                )
                .with_macro_invocation(true),
            );
            return;
        }
        self.push_call(
            CallSite::new(
                name.to_owned(),
                None,
                Vec::new(),
                Some(self.callable_idx),
                span,
            )
            .with_macro_invocation(true),
        );
    }

    /// RUST-13: `crate::exported!()` names a `#[macro_export]` macro of this crate, which
    /// lives at the crate root whatever file declares it; the core binds a path-scoped macro
    /// invocation to a `macro_rules!` callable of the crate's module tree. Other internal
    /// module paths name no macro the core can bind.
    fn internal_path_macro_call(&mut self, parents: &[String], name: &str, node: AstNode<'_>) {
        if parents
            .first()
            .is_some_and(|root| matches!(root.as_str(), "crate" | "$crate" | "self" | "super"))
        {
            self.push_call(
                CallSite::new(
                    name.to_owned(),
                    None,
                    Vec::new(),
                    Some(self.callable_idx),
                    self.span_of(node),
                )
                .with_path_qualifier(true)
                .with_macro_invocation(true),
            );
        }
    }
}

/// Std wrapper and concrete types whose associated functions (`ManuallyDrop::new(buf)`,
/// `Pin::new(self)`, `Box::new(val)`) are never trait UFCS method calls on their first argument.
pub(crate) fn is_std_non_trait_type(name: &str) -> bool {
    matches!(
        name,
        "ManuallyDrop"
            | "Box"
            | "Arc"
            | "Rc"
            | "Pin"
            | "Cell"
            | "RefCell"
            | "Mutex"
            | "RwLock"
            | "UnsafeCell"
            | "OnceCell"
            | "OnceLock"
            | "LazyLock"
            | "MaybeUninit"
            | "NonNull"
            | "Weak"
            | "Cow"
            | "Option"
            | "Result"
            | "Vec"
            | "String"
            | "Path"
            | "PathBuf"
            | "Duration"
            | "Instant"
            | "SystemTime"
            | "Range"
            | "RangeInclusive"
            | "RangeFrom"
            | "RangeTo"
    )
}

/// Rewrites the leading closure parameter segment of `expr` using body-scoped temp mappings.
fn rewrite_param_prefix(mut expr: String, rewrites: &[(String, String)]) -> String {
    for (pname, p_temp) in rewrites {
        if expr == *pname {
            p_temp.clone_into(&mut expr);
            break;
        }
        if let Some(tail) = expr
            .strip_prefix(pname.as_str())
            .filter(|rest| rest.starts_with('.'))
        {
            expr = format!("{p_temp}{tail}");
            break;
        }
    }
    expr
}

/// Collects all bound identifier names inside a pattern subtree (`|(a, b)|`, `|x|`).
fn collect_pattern_idents(node: AstNode<'_>, src: &str, out: &mut Vec<String>) {
    let ks = kinds();
    let kind = node.kind_id();
    if kind == ks.identifier {
        let text = node.text(src);
        if text != "_" && !is_type_like(text) {
            out.push(text.to_owned());
        }
        return;
    }
    if kind == ks.parameter {
        if let Some(pat) = node.child_by_field_id(field_ids().pattern) {
            collect_pattern_idents(pat, src, out);
        }
        return;
    }
    for child in node.named_children() {
        collect_pattern_idents(child, src, out);
    }
}

/// Peels outer Rust smart-pointer wrapper names (`Arc<T>`, `Rc<T>`, `Box<T>`, `Pin<T>`)
/// from a lowered type string so local checks (`is_cell_type`, `is_lock_result_type`, etc.)
/// see the inner type.
fn strip_smart_pointer_text(mut type_name: &str) -> &str {
    while let Some(open) = type_name.find('<')
        && type_name.ends_with('>')
        && matches!(type_name.get(..open), Some("Arc" | "Rc" | "Box" | "Pin"))
        && let Some(inner) =
            type_name.get(open.saturating_add(1)..type_name.len().saturating_sub(1))
    {
        type_name = inner;
    }
    type_name
}

/// Whether a lowered type string names a std interior-mutability cell whose
/// `.borrow()` / `.borrow_mut()` / `.into_inner()` / `.get_mut()` / `.get_or_init()` yields `#elem`.
fn is_cell_type(type_name: &str) -> bool {
    let stripped = strip_smart_pointer_text(type_name);
    let base = stripped
        .split('<')
        .next()
        .unwrap_or(stripped)
        .strip_suffix("#ext")
        .unwrap_or(stripped)
        .rsplit('.')
        .next()
        .unwrap_or(stripped);
    matches!(
        base,
        "RefCell"
            | "Cell"
            | "UnsafeCell"
            | "Mutex"
            | "RwLock"
            | "OnceLock"
            | "OnceCell"
            | "LazyLock"
    )
}

/// Whether a lowered type string names a std lock (`std::sync::Mutex`, `std::sync::RwLock`)
/// whose `.lock()` / `.read()` / `.write()` returns `LockResult<Guard<T>>`.
fn is_lock_result_type(type_name: &str) -> bool {
    let stripped = strip_smart_pointer_text(type_name);
    let head = stripped.split('<').next().unwrap_or(stripped);
    let is_std = head.ends_with("#ext") || !head.contains('.');
    let base = head
        .strip_suffix("#ext")
        .unwrap_or(head)
        .rsplit('.')
        .next()
        .unwrap_or(head);
    is_std && matches!(base, "Mutex" | "RwLock")
}

/// Whether a lowered type string names a lock/shared-mut wrapper whose `.read()` / `.write()` /
/// `.lock()` returns a guard directly over `#elem` (without `LockResult`).
fn is_direct_lock_type(type_name: &str) -> bool {
    let stripped = strip_smart_pointer_text(type_name);
    let head = stripped.split('<').next().unwrap_or(stripped);
    let base = head
        .strip_suffix("#ext")
        .unwrap_or(head)
        .rsplit('.')
        .next()
        .unwrap_or(head);
    if matches!(base, "Mutex" | "RwLock") {
        return !head.ends_with("#ext") && head.contains('.');
    }
    matches!(
        base,
        "SharedMut" | "StandardSharedMut" | "GcMut" | "MutContainer"
    )
}

/// Whether a lowered type name is a container or fallible whose `*x` / `.as_ref()` does not
/// unwrap to its element type (`Option::as_ref` yields `Option<&T>`, `Vec::deref` yields `[T]`).
fn is_non_wrapper_container(type_name: &str) -> bool {
    let base = type_name.split('<').next().unwrap_or(type_name);
    matches!(
        base,
        "Option"
            | "Result"
            | "Vec"
            | "VecDeque"
            | "LinkedList"
            | "BinaryHeap"
            | "HashMap"
            | "BTreeMap"
            | "HashSet"
            | "BTreeSet"
            | "IndexMap"
            | "IndexSet"
            | "String"
            | "str"
            | "slice"
            | "slice_u8"
            | "pointer"
            | "PathBuf"
            | "Path"
            | "OsString"
            | "OsStr"
            | "CString"
            | "CStr"
    ) || base.ends_with("Vec")
        || base.ends_with("Map")
        || base.ends_with("Set")
        || base.ends_with("List")
        || base.ends_with("Deque")
        || base.ends_with("Slice")
        || base.ends_with("Queue")
        || base.ends_with("Buf")
        || base.ends_with("Buffer")
}

/// The number of arguments in a call's `arguments` list.
fn count_args(args: AstNode<'_>) -> Option<u32> {
    let ks = kinds();
    let count = args
        .named_children()
        .filter(|child| {
            let kind = child.kind_id();
            !ks.is_comment(kind) && kind != ks.attribute_item
        })
        .count();
    u32::try_from(count).ok()
}

/// Returns the first node of `target_kind` in a pre-order walk of `root` using a single `TreeCursor`.
/// Returns the first descendant (or self) whose `kind_id` matches `target_kind`.
pub(crate) fn find_kind(root: AstNode<'_>, target_kind: u16) -> Option<AstNode<'_>> {
    let mut cursor = root.walk();
    loop {
        let raw = cursor.node();
        if raw.kind_id() == target_kind {
            return Some(AstNode::new(raw));
        }
        if raw.is_named() && cursor.goto_first_child() {
            continue;
        }
        while !cursor.goto_next_sibling() {
            if !cursor.goto_parent() {
                return None;
            }
        }
    }
}

/// Strips surrounding parentheses from a callee expression (`(vtable.f)` -> `vtable.f`).
fn peel_parens(node: AstNode<'_>) -> AstNode<'_> {
    let paren_kind = kinds().parenthesized_expression;
    let mut current = node;
    while current.kind_id() == paren_kind
        && let Some(inner) = current.named_child(0)
    {
        current = inner;
    }
    current
}

/// Returns the function node under a turbofish (`f::<T>` -> `f`).
fn strip_generic(node: AstNode<'_>) -> AstNode<'_> {
    if node.kind_id() == kinds().generic_function
        && let Some(inner) = node.child_by_field_id(field_ids().function)
    {
        return inner;
    }
    node
}

/// Splits a call target under a turbofish (`f::<T>`) into `(f, type_args)` in one cursor pass.
fn split_generic<'tree>(node: AstNode<'tree>, src: &str) -> (AstNode<'tree>, Vec<String>) {
    if node.kind_id() == kinds().generic_function {
        let fs = field_ids();
        let (inner, targs) = two_fields(node, fs.function, fs.type_arguments);
        let mut out = Vec::new();
        if let Some(args) = targs {
            for_each_named_child(args, |arg| {
                out.push(arg.text(src).to_owned());
            });
        }
        return (inner.unwrap_or(node), out);
    }
    (node, Vec::new())
}

/// Returns the tail expression of a `block` node, if it is not a statement/item/comment.
/// If `func` is a slice/array UFCS path (`<&[T]>::into_par_iter`, `<&mut [T]>::into_par_iter`,
/// `<[u8]>::len`), returns its normalized owner name (`"slice"`, `"slice_u8"`, or `"array"`).
/// Strips Rust lifetime arguments (`<'v>`, `'a, `) from a generic type argument string
/// (`ListGen<ListData<'v>>` -> `ListGen<ListData>`).
fn strip_rust_lifetimes(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let bytes = raw.as_bytes();
    let mut idx = 0;
    while let Some(&byte) = bytes.get(idx) {
        if byte == b'\'' {
            idx = idx.saturating_add(1);
            while bytes
                .get(idx)
                .is_some_and(|&ch| ch.is_ascii_alphanumeric() || ch == b'_')
            {
                idx = idx.saturating_add(1);
            }
            while bytes.get(idx).is_some_and(|&ch| ch == b' ' || ch == b',') {
                idx = idx.saturating_add(1);
            }
            continue;
        }
        if let Some(ch) = raw.get(idx..).and_then(|rest| rest.chars().next()) {
            out.push(ch);
            idx = idx.saturating_add(ch.len_utf8());
        } else {
            break;
        }
    }
    let cleaned = out.replace("<>", "").replace(", >", ">").replace(",>", ">");
    cleaned.trim().to_owned()
}

/// Extracts `(Type, Trait)` from a UFCS `<Type as Trait>::method` path node.
fn ufcs_type_and_trait(func: AstNode<'_>) -> Option<(AstNode<'_>, AstNode<'_>)> {
    let ks = kinds();
    let path = func.child_by_field_id(field_ids().path)?;
    if path.kind_id() != ks.bracketed_type {
        return None;
    }
    let qual = path.named_child(0)?;
    if qual.kind_id() != ks.qualified_type {
        return None;
    }
    let ty_node = qual.child_by_field_id(field_ids().type_kw)?;
    let trait_node = qual.child_by_field_id(field_ids().alias)?;
    Some((ty_node, trait_node))
}

/// The operator trait method an overloadable Rust operator calls (`+` -> `add`, `+=` ->
/// `add_assign`, `==` -> `eq`, `<` -> `lt`, `[]` -> `index`, unary `-` -> `neg`).
fn operator_method(op: &str, unary: bool) -> Option<&'static str> {
    Some(match (op, unary) {
        ("-", true) => "neg",
        ("!", true) => "not",
        ("+", false) => "add",
        ("-", false) => "sub",
        ("*", false) => "mul",
        ("/", false) => "div",
        ("%", false) => "rem",
        ("&", false) => "bitand",
        ("|", false) => "bitor",
        ("^", false) => "bitxor",
        ("<<", false) => "shl",
        (">>", false) => "shr",
        ("+=", false) => "add_assign",
        ("-=", false) => "sub_assign",
        ("*=", false) => "mul_assign",
        ("/=", false) => "div_assign",
        ("%=", false) => "rem_assign",
        ("&=", false) => "bitand_assign",
        ("|=", false) => "bitor_assign",
        ("^=", false) => "bitxor_assign",
        ("<<=", false) => "shl_assign",
        (">>=", false) => "shr_assign",
        ("==", false) => "eq",
        ("!=", false) => "ne",
        ("<", false) => "lt",
        ("<=", false) => "le",
        (">", false) => "gt",
        (">=", false) => "ge",
        ("[]", false) => "index",
        _ => return None,
    })
}

/// Whether `text` names a std type whose operators are std's own (`String + &str`,
/// `vec[i]`, `map[&k]`), so no workspace operator impl can run.
fn is_std_operand_type(text: &str) -> bool {
    let head = text.split(['<', '#']).next().unwrap_or(text);
    let base = head.rsplit(['.', ':']).next().unwrap_or(head);
    matches!(
        base,
        "str"
            | "String"
            | "Vec"
            | "VecDeque"
            | "HashMap"
            | "BTreeMap"
            | "HashSet"
            | "BTreeSet"
            | "FxHashMap"
            | "FxHashSet"
            | "slice"
            | "slice_u8"
            | "bool"
            | "Option"
            | "Result"
            | "Duration"
            | "Instant"
            | "Path"
            | "PathBuf"
            | "OsStr"
            | "OsString"
            | "tuple"
    )
}

/// The trait name a UFCS path names (`Render` in `<Page as Render>`, `Display` in
/// `<T as fmt::Display>`, `From` in `<T as From<u8>>`), without path or generic arguments.
fn ufcs_trait_name(trait_node: AstNode<'_>, src: &str) -> Option<String> {
    let text = trait_node.text(src);
    let base = text.split('<').next().unwrap_or(text);
    let name = base.rsplit("::").next().unwrap_or(base).trim();
    (!name.is_empty()).then(|| name.to_owned())
}

/// Returns `true` for standard `core::iter::Iterator` combinators and consumers.
fn is_std_iterator_method(name: &str) -> bool {
    matches!(
        name,
        "map"
            | "filter"
            | "filter_map"
            | "flat_map"
            | "flatten"
            | "fold"
            | "try_fold"
            | "for_each"
            | "try_for_each"
            | "collect"
            | "any"
            | "all"
            | "find"
            | "find_map"
            | "position"
            | "rposition"
            | "count"
            | "sum"
            | "product"
            | "zip"
            | "chain"
            | "enumerate"
            | "take"
            | "take_while"
            | "skip"
            | "skip_while"
            | "rev"
            | "cloned"
            | "copied"
            | "next"
            | "next_back"
            | "nth"
            | "last"
            | "max"
            | "min"
            | "max_by"
            | "min_by"
            | "max_by_key"
            | "min_by_key"
            | "partition"
            | "peekable"
            | "fuse"
            | "inspect"
            | "by_ref"
            | "step_by"
            | "cycle"
    )
}

/// Returns the normalized slice/array type of a UFCS call (`<[T]>::method`, `<[u8]>::method`).
fn slice_ufcs_type(func: AstNode<'_>, src: &str) -> Option<&'static str> {
    let ks = kinds();
    let path = func.child_by_field_id(field_ids().path)?;
    if path.kind_id() != ks.bracketed_type {
        return None;
    }
    let mut inner = path.named_child(0)?;
    while inner.kind_id() == ks.reference_type {
        inner = inner.child_by_field_id(field_ids().type_kw)?;
    }
    if inner.kind_id() != ks.array_type {
        return None;
    }
    if inner.child_by_field_id(field_ids().length).is_some() {
        return Some("array");
    }
    if inner
        .child_by_field_id(field_ids().element)
        .is_some_and(|elem| elem.text(src).trim() == "u8")
    {
        return Some("slice_u8");
    }
    Some("slice")
}

/// Returns the tail expression of a block, unwrapping non-semicolon `expression_statement`s
/// (such as trailing `if`/`match` expressions) and skipping trailing comments.
fn block_tail_expr<'tree>(block: AstNode<'tree>, src: &str) -> Option<AstNode<'tree>> {
    let ks = kinds();
    for idx in (0..block.named_child_count()).rev() {
        let Some(tail) = block.named_child(idx) else {
            continue;
        };
        let tail_kind = tail.kind_id();
        if ks.is_comment(tail_kind) {
            continue;
        }
        if tail_kind == ks.expression_statement {
            if tail.text(src).trim_end().ends_with(';') {
                return None;
            }
            return tail.named_child(0);
        }
        if ks.is_statement_or_item(tail_kind) {
            return None;
        }
        return Some(tail);
    }
    None
}

/// Returns `true` when `ty` lowers to `str` or `String` (including `alloc.String#ext`).
fn is_string_type_name(ty: &str) -> bool {
    let base = ty
        .split('<')
        .next()
        .unwrap_or(ty)
        .strip_suffix("#ext")
        .unwrap_or(ty)
        .rsplit('.')
        .next()
        .unwrap_or(ty);
    matches!(base, "str" | "String")
}

/// 0-based tuple element position of `child` inside `tuple_pattern` `pat`, accounting for
/// unnamed `_` wildcard elements that `named_children()` omits.
fn tuple_pattern_position(pat: AstNode<'_>, child: AstNode<'_>, src: &str) -> usize {
    let pat_text = pat.text(src);
    let pat_start = pat.span().start_byte;
    let Some(open) = pat_text.find('(') else {
        return 0;
    };
    let Some(rel) = child
        .span()
        .start_byte
        .checked_sub(pat_start)
        .and_then(|off| usize::try_from(off).ok())
    else {
        return 0;
    };
    let Some(prefix) = pat_text.get(open.saturating_add(1)..rel) else {
        return 0;
    };
    split_top_level(prefix, ',').len().saturating_sub(1)
}

/// Number of top-level elements in `tuple_pattern` `pat`, including `_` wildcards.
fn tuple_pattern_arity(pat: AstNode<'_>, src: &str) -> usize {
    let text = pat.text(src).trim();
    let Some(inner) = text
        .strip_prefix('(')
        .and_then(|rest| rest.strip_suffix(')'))
    else {
        return pat.named_child_count();
    };
    let trimmed = inner.trim().trim_end_matches(',').trim();
    if trimmed.is_empty() {
        return 0;
    }
    split_top_level(trimmed, ',').len()
}

/// Extracts a `tuple_expression` directly from `value` or from a branch of an `if_expression`
/// (`if cond { (a, b) } else { ... }`) or `match_expression`.
fn extract_tuple_expr<'tree>(value: AstNode<'tree>, src: &str) -> Option<AstNode<'tree>> {
    let ks = kinds();
    let kind = value.kind_id();
    if kind == ks.tuple_expression {
        return Some(value);
    }
    if kind == ks.block {
        let tail = block_tail_expr(value, src)?;
        return extract_tuple_expr(tail, src);
    }
    if kind == ks.if_expression {
        if let Some(cons) = value.child_by_field_id(field_ids().consequence)
            && let Some(found) = extract_tuple_expr(cons, src)
        {
            return Some(found);
        }
        let alt = value
            .child_by_field_id(field_ids().alternative)
            .and_then(|alt_node| alt_node.named_child(0))?;
        return extract_tuple_expr(alt, src);
    }
    if kind == ks.match_expression
        && let Some(body) = value.child_by_field_id(field_ids().body)
    {
        for arm in body.named_children() {
            if arm.kind_id() == ks.match_arm
                && let Some(arm_val) = arm.child_by_field_id(field_ids().value)
                && let Some(found) = extract_tuple_expr(arm_val, src)
            {
                return Some(found);
            }
        }
    }
    None
}

/// Collapses runs of whitespace in expression text.
fn collapse_ws(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// Returns the part of `scope` after `stmt` (a `let` binds only for later code).
const fn after(end: Span, scope: Span) -> Span {
    Span::new(end.end_line, scope.end_line, end.end_byte, scope.end_byte)
}

/// Wraps `recv` in an element-preserving adapter chain (`v.iter()`, `v.enumerate()`).
fn elem_adapter_chain(recv: Chain, method: &str, enumerated: bool) -> Chain {
    if recv.optional {
        return recv;
    }
    let was_enumerated = recv.enumerated;
    let text = format!("{}.{method}()", recv.text);
    let base = match recv.elem_of {
        Some(base) => base,
        None => Box::new(recv),
    };
    Chain {
        text,
        optional: false,
        opt_type: None,
        call_base: None,
        elem_of: Some(base),
        enumerated: enumerated || was_enumerated,
        slice_adapter: false,
    }
}

/// Whether `name` is a std `Result`/`Option` combinator whose return value is not the unwrapped
/// inner payload.
fn is_result_combinator(name: &str) -> bool {
    matches!(
        name,
        "is_ok"
            | "is_err"
            | "is_ok_and"
            | "is_err_and"
            | "ok"
            | "err"
            | "as_ref"
            | "as_mut"
            | "as_deref"
            | "as_deref_mut"
            | "map"
            | "map_or"
            | "map_or_else"
            | "map_err"
            | "inspect"
            | "inspect_err"
            | "and"
            | "and_then"
            | "or"
            | "or_else"
            | "iter"
            | "iter_mut"
            | "into_iter"
            | "copied"
            | "cloned"
            | "transpose"
            | "flatten"
    )
}

/// Std macros that do not unwrap a fallible call expression like `?`.
fn is_non_unwrapping_macro(name: &str) -> bool {
    matches!(
        name,
        "vec"
            | "assert"
            | "debug_assert"
            | "assert_eq"
            | "assert_ne"
            | "debug_assert_eq"
            | "debug_assert_ne"
            | "panic"
            | "todo"
            | "unimplemented"
            | "unreachable"
            | "println"
            | "print"
            | "eprintln"
            | "eprint"
            | "write"
            | "writeln"
            | "cfg"
            | "stringify"
            | "concat"
            | "env"
            | "option_env"
            | "include"
            | "include_str"
            | "include_bytes"
            | "compile_error"
            | "matches"
            | "format_args"
            | "dbg"
    )
}

/// Single-pass pre-scan summary of a macro token-tree slice.
#[derive(Debug, Clone, Copy)]
struct MacroSliceScan {
    /// `true` if the slice contains any syntax character outside string literals and comments
    /// that could produce a call, macro invocation, binding, block, closure, or key-value entry
    /// (`(`, `!`, `{`, `=`, `|`, or a single `:` not part of `::`).
    has_trigger: bool,
    /// `true` if the slice contains `#` or `$` outside string literals (matches macro metavars
    /// and repetition sigils).
    has_sigil: bool,
    /// `true` if the slice contains a top-level `;` (depth 0 outside strings and comments),
    /// meaning `fn __m() { __m(args); }` cannot parse as an expression argument list.
    has_top_level_semi: bool,
}

/// Scans `text` in a single byte pass to determine whether re-parsing is needed, whether it
/// contains unquoted `#`/`$` sigils, and whether it contains a top-level `;`.
fn scan_macro_slice(text: &str) -> MacroSliceScan {
    let bytes = text.as_bytes();
    let len = bytes.len();
    let mut pos: usize = 0;
    let mut depth: u32 = 0;
    let mut has_trigger = false;
    let mut has_sigil = false;
    let mut has_top_level_semi = false;
    while pos < len {
        let Some(&cur) = bytes.get(pos) else {
            break;
        };
        if cur == b'"' {
            pos = skip_quoted_string(bytes, pos.saturating_add(1));
        } else if cur == b'\'' {
            // Skip char literals containing `"` (`'"'` or `'\"'`) so they do not enter string mode.
            if bytes.get(pos..pos.saturating_add(3)) == Some(b"'\"'") {
                pos = pos.saturating_add(3);
            } else if bytes.get(pos..pos.saturating_add(4)) == Some(b"'\\\"'") {
                pos = pos.saturating_add(4);
            } else {
                pos = pos.saturating_add(1);
            }
        } else if cur == b'r'
            && pos
                .checked_sub(1)
                .and_then(|prev| bytes.get(prev))
                .is_none_or(|prev| {
                    !(prev.is_ascii_alphanumeric() || *prev == b'_')
                        || *prev == b'b'
                        || *prev == b'c'
                })
            && let Some(after_raw) = skip_raw_string(bytes, pos.saturating_add(1))
        {
            pos = after_raw;
        } else if cur == b'/' && bytes.get(pos.saturating_add(1)) == Some(&b'/') {
            pos = pos.saturating_add(2);
            while let Some(&comment_byte) = bytes.get(pos) {
                pos = pos.saturating_add(1);
                if matches!(comment_byte, b'#' | b'$') {
                    has_sigil = true;
                } else if comment_byte == b'\n' {
                    break;
                } else {
                    // Ordinary comment byte.
                }
            }
        } else if cur == b'/' && bytes.get(pos.saturating_add(1)) == Some(&b'*') {
            pos = skip_block_comment(bytes, pos.saturating_add(2), &mut has_sigil);
        } else {
            match cur {
                b'#' | b'$' => has_sigil = true,
                b'(' | b'{' => {
                    has_trigger = true;
                    depth = depth.saturating_add(1);
                }
                b'[' => depth = depth.saturating_add(1),
                b')' | b']' | b'}' => depth = depth.saturating_sub(1),
                b'!' | b'=' | b'|' => has_trigger = true,
                b':' => {
                    let prev_colon =
                        pos.checked_sub(1).and_then(|idx| bytes.get(idx)) == Some(&b':');
                    let next_colon = bytes.get(pos.saturating_add(1)) == Some(&b':');
                    if !prev_colon && !next_colon {
                        has_trigger = true;
                    }
                }
                b';' if depth == 0 => has_top_level_semi = true,
                _ => {}
            }
            pos = pos.saturating_add(1);
        }
    }
    MacroSliceScan {
        has_trigger,
        has_sigil,
        has_top_level_semi,
    }
}

/// Advances past the closing `*/` of a (possibly nested) Rust block comment, recording any
/// `#` or `$` bytes encountered so `has_sigil` matches unquoted sigil scanning.
fn skip_block_comment(bytes: &[u8], start: usize, has_sigil: &mut bool) -> usize {
    let len = bytes.len();
    let mut pos = start;
    let mut nesting: u32 = 1;
    while pos < len && nesting > 0 {
        let Some(&cur) = bytes.get(pos) else {
            break;
        };
        if cur == b'/' && bytes.get(pos.saturating_add(1)) == Some(&b'*') {
            nesting = nesting.saturating_add(1);
            pos = pos.saturating_add(2);
        } else if cur == b'*' && bytes.get(pos.saturating_add(1)) == Some(&b'/') {
            nesting = nesting.saturating_sub(1);
            pos = pos.saturating_add(2);
        } else {
            if matches!(cur, b'#' | b'$') {
                *has_sigil = true;
            }
            pos = pos.saturating_add(1);
        }
    }
    pos
}

/// Advances past the closing `"` of a normal Rust string literal starting after its opening `"`.
fn skip_quoted_string(bytes: &[u8], start: usize) -> usize {
    let len = bytes.len();
    let mut pos = start;
    let mut escaped = false;
    while pos < len {
        let Some(&cur) = bytes.get(pos) else {
            break;
        };
        pos = pos.saturating_add(1);
        if escaped {
            escaped = false;
        } else if cur == b'\\' {
            escaped = true;
        } else if cur == b'"' {
            return pos;
        } else {
            // Ordinary byte inside string literal.
        }
    }
    len
}

/// If `bytes[start..]` starts a raw string (`###"..."###`), returns the index just past its
/// closing delimiter; otherwise `None`.
fn skip_raw_string(bytes: &[u8], start: usize) -> Option<usize> {
    let len = bytes.len();
    let mut pos = start;
    let mut hashes: usize = 0;
    while bytes.get(pos) == Some(&b'#') {
        hashes = hashes.saturating_add(1);
        pos = pos.saturating_add(1);
    }
    if bytes.get(pos) != Some(&b'"') {
        return None;
    }
    pos = pos.saturating_add(1);
    while pos < len {
        if bytes.get(pos) == Some(&b'"') {
            let mut matched: usize = 0;
            let mut check = pos.saturating_add(1);
            while matched < hashes && bytes.get(check) == Some(&b'#') {
                matched = matched.saturating_add(1);
                check = check.saturating_add(1);
            }
            if matched == hashes {
                return Some(check);
            }
        }
        pos = pos.saturating_add(1);
    }
    Some(len)
}

/// Slice methods yielding sub-slices (`&[T]` / `&mut [T]`) over the receiver's elements.
fn is_slice_adapter_method(name: &str) -> bool {
    matches!(
        name,
        "windows"
            | "chunks"
            | "chunks_exact"
            | "rchunks"
            | "rchunks_exact"
            | "chunks_mut"
            | "chunks_exact_mut"
            | "rchunks_mut"
            | "rchunks_exact_mut"
    )
}

/// Unambiguous std primitive/path predicate methods whose return type is always `bool`.
fn is_bool_predicate_method(name: &str) -> bool {
    matches!(
        name,
        "is_some"
            | "is_none"
            | "is_ok"
            | "is_err"
            | "is_nan"
            | "is_finite"
            | "is_infinite"
            | "is_normal"
            | "is_subnormal"
            | "is_sign_positive"
            | "is_sign_negative"
            | "is_positive"
            | "is_negative"
            | "is_power_of_two"
            | "is_ascii"
            | "is_alphabetic"
            | "is_alphanumeric"
            | "is_numeric"
            | "is_whitespace"
            | "is_uppercase"
            | "is_lowercase"
            | "is_control"
            | "is_dir"
            | "is_file"
            | "is_symlink"
            | "exists"
            | "is_absolute"
            | "is_relative"
    )
}

/// Standard `core` inherent methods on primitive types that always shadow trait methods.
fn is_primitive_inherent_method(prim: &str, method: &str) -> bool {
    match prim {
        "f32" | "f64" => matches!(
            method,
            "to_bits"
                | "from_bits"
                | "is_sign_positive"
                | "is_sign_negative"
                | "is_nan"
                | "is_infinite"
                | "is_finite"
                | "is_normal"
                | "is_subnormal"
                | "abs"
                | "floor"
                | "ceil"
                | "round"
                | "trunc"
                | "fract"
                | "sqrt"
                | "powi"
                | "powf"
                | "ln"
                | "log2"
                | "log10"
                | "exp"
                | "min"
                | "max"
                | "clamp"
                | "to_be_bytes"
                | "to_le_bytes"
                | "to_ne_bytes"
                | "copysign"
                | "mul_add"
                | "recip"
        ),
        "bool" => matches!(method, "then" | "then_some"),
        "char" => {
            method.starts_with("is_ascii")
                || method.starts_with("to_ascii")
                || matches!(
                    method,
                    "len_utf8"
                        | "len_utf16"
                        | "encode_utf8"
                        | "encode_utf16"
                        | "is_alphabetic"
                        | "is_alphanumeric"
                        | "is_numeric"
                        | "is_whitespace"
                        | "is_uppercase"
                        | "is_lowercase"
                        | "is_control"
                        | "to_digit"
                )
        }
        _ => {
            method.starts_with("checked_")
                || method.starts_with("wrapping_")
                || method.starts_with("saturating_")
                || method.starts_with("overflowing_")
                || method.starts_with("is_ascii")
                || method.starts_with("to_ascii")
                || matches!(
                    method,
                    "is_positive"
                        | "is_negative"
                        | "is_power_of_two"
                        | "abs"
                        | "leading_zeros"
                        | "trailing_zeros"
                        | "count_ones"
                        | "count_zeros"
                        | "swap_bytes"
                        | "reverse_bits"
                        | "rotate_left"
                        | "rotate_right"
                        | "to_be_bytes"
                        | "to_le_bytes"
                        | "to_ne_bytes"
                        | "to_be"
                        | "to_le"
                        | "pow"
                        | "ilog2"
                        | "ilog10"
                        | "div_euclid"
                        | "rem_euclid"
                )
        }
    }
}

/// Replaces every whole-token occurrence of metavariable `var` (e.g. `"$x"`) in `template`
/// with `replacement`, avoiding prefix matches like `"$x"` inside `"$xy"`.
fn replace_metavar(template: &str, var: &str, replacement: &str) -> String {
    let mut out = String::with_capacity(template.len().saturating_add(replacement.len()));
    let mut rest = template;
    while let Some(pos) = rest.find(var) {
        let after_pos = pos.saturating_add(var.len());
        let next_is_ident = rest
            .as_bytes()
            .get(after_pos)
            .is_some_and(|byte| byte.is_ascii_alphanumeric() || *byte == b'_');
        if next_is_ident {
            if let Some(head) = rest.get(..after_pos) {
                out.push_str(head);
            }
        } else {
            if let Some(head) = rest.get(..pos) {
                out.push_str(head);
            }
            out.push_str(replacement);
        }
        rest = rest.get(after_pos..).unwrap_or_default();
    }
    out.push_str(rest);
    out
}

/// Standard `Vec` inherent methods that should not be rebound through a `Vec` temp.
fn is_std_vec_method(method: &str) -> bool {
    matches!(
        method,
        "len"
            | "is_empty"
            | "push"
            | "pop"
            | "clear"
            | "truncate"
            | "extend"
            | "iter"
            | "iter_mut"
            | "into_iter"
            | "as_slice"
            | "as_mut_slice"
            | "first"
            | "last"
            | "get"
            | "get_mut"
            | "contains"
            | "retain"
            | "drain"
            | "sort"
            | "sort_by"
            | "sort_by_key"
            | "dedup"
            | "reverse"
            | "clone"
            | "into_boxed_slice"
    )
}

/// Inherent stdlib `Option` methods that always shadow foreign-type trait impls on `Option<T>`.
fn is_std_option_method(method: &str) -> bool {
    matches!(
        method,
        "is_some"
            | "is_some_and"
            | "is_none"
            | "is_none_or"
            | "as_ref"
            | "as_mut"
            | "as_pin_ref"
            | "as_pin_mut"
            | "as_slice"
            | "as_mut_slice"
            | "expect"
            | "unwrap"
            | "unwrap_or"
            | "unwrap_or_else"
            | "unwrap_or_default"
            | "unwrap_unchecked"
            | "map"
            | "inspect"
            | "map_or"
            | "map_or_else"
            | "map_or_default"
            | "ok_or"
            | "ok_or_else"
            | "as_deref"
            | "as_deref_mut"
            | "iter"
            | "iter_mut"
            | "and"
            | "and_then"
            | "filter"
            | "or"
            | "or_else"
            | "xor"
            | "insert"
            | "get_or_insert"
            | "get_or_insert_default"
            | "get_or_insert_with"
            | "take"
            | "take_if"
            | "replace"
            | "zip"
            | "zip_with"
            | "unzip"
            | "copied"
            | "cloned"
            | "transpose"
            | "flatten"
    )
}

/// Inherent stdlib `Result` methods that always shadow foreign-type trait impls on `Result<T, E>`.
fn is_std_result_method(method: &str) -> bool {
    matches!(
        method,
        "is_ok"
            | "is_ok_and"
            | "is_err"
            | "is_err_and"
            | "ok"
            | "err"
            | "as_ref"
            | "as_mut"
            | "map"
            | "map_or"
            | "map_or_else"
            | "map_err"
            | "inspect"
            | "inspect_err"
            | "as_deref"
            | "as_deref_mut"
            | "iter"
            | "iter_mut"
            | "expect"
            | "unwrap"
            | "unwrap_or_default"
            | "expect_err"
            | "unwrap_err"
            | "and"
            | "and_then"
            | "or"
            | "or_else"
            | "unwrap_or"
            | "unwrap_or_else"
            | "unwrap_unchecked"
            | "unwrap_err_unchecked"
            | "copied"
            | "cloned"
            | "transpose"
            | "flatten"
    )
}

/// Inherent stdlib `NonNull` methods that always shadow foreign-type trait impls on `NonNull<T>`.
fn is_std_nonnull_method(method: &str) -> bool {
    matches!(
        method,
        "as_ptr"
            | "as_ref"
            | "as_mut"
            | "cast"
            | "addr"
            | "with_addr"
            | "map_addr"
            | "is_aligned"
            | "is_aligned_to"
            | "align_offset"
            | "offset"
            | "byte_offset"
            | "add"
            | "byte_add"
            | "sub"
            | "byte_sub"
            | "offset_from"
            | "byte_offset_from"
            | "read"
            | "read_volatile"
            | "read_unaligned"
            | "copy_to"
            | "copy_to_nonoverlapping"
            | "copy_from"
            | "copy_from_nonoverlapping"
            | "replace"
            | "swap"
            | "write"
            | "write_bytes"
            | "write_volatile"
            | "write_unaligned"
            | "drop_in_place"
            | "len"
            | "is_empty"
            | "as_non_null_ptr"
            | "as_mut_ptr"
            | "slice_from_raw_parts"
    )
}

/// Standard `String` / `str` inherent methods that should not be rebound through a `String` temp.
fn is_std_string_method(method: &str) -> bool {
    matches!(
        method,
        "len"
            | "is_empty"
            | "as_str"
            | "as_bytes"
            | "chars"
            | "bytes"
            | "push"
            | "push_str"
            | "pop"
            | "clear"
            | "truncate"
            | "starts_with"
            | "ends_with"
            | "contains"
            | "trim"
            | "trim_start"
            | "trim_end"
            | "split"
            | "lines"
            | "replace"
            | "into_bytes"
            | "clone"
            | "to_string"
            | "to_owned"
            | "parse"
    )
}

/// Splits `text` on top-level occurrences of `sep` (outside brackets and string literals),
/// returning `(byte_offset, slice)` pairs.
fn split_top_level(text: &str, sep: char) -> Vec<(usize, &str)> {
    let mut out = Vec::new();
    let mut start: usize = 0;
    let mut depth: u32 = 0;
    let mut in_string = false;
    let mut escaped = false;
    for (byte_idx, ch) in text.char_indices() {
        if in_string {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_string = false;
            } else {
                // Ordinary character inside string literal.
            }
            continue;
        }
        match ch {
            '"' => in_string = true,
            '(' | '[' | '{' => depth = depth.saturating_add(1),
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            found if found == sep && depth == 0 => {
                if let Some(segment) = text.get(start..byte_idx) {
                    out.push((start, segment));
                }
                start = byte_idx.saturating_add(ch.len_utf8());
            }
            _ => {}
        }
    }
    if let Some(tail) = text.get(start..) {
        out.push((start, tail));
    }
    out
}

/// Returns the byte offset of the first top-level `=>` outside brackets and string literals.
fn find_top_level_arrow(text: &str) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut depth: u32 = 0;
    let mut in_string = false;
    let mut escaped = false;
    for (byte_idx, ch) in text.char_indices() {
        if in_string {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_string = false;
            } else {
                // Ordinary character inside string literal.
            }
            continue;
        }
        match ch {
            '"' => in_string = true,
            '(' | '[' | '{' => depth = depth.saturating_add(1),
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            '=' if depth == 0 && bytes.get(byte_idx.saturating_add(1)) == Some(&b'>') => {
                return Some(byte_idx);
            }
            _ => {}
        }
    }
    None
}

/// Byte offset of the first top-level single `:` (not `::`) outside strings and nested delimiters.
fn find_top_level_colon(text: &str) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut depth: u32 = 0;
    let mut in_string = false;
    let mut escaped = false;
    for (byte_idx, ch) in text.char_indices() {
        if in_string {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_string = false;
            } else {
                // Ordinary character inside string literal.
            }
            continue;
        }
        match ch {
            '"' => in_string = true,
            '(' | '[' | '{' => depth = depth.saturating_add(1),
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            ':' if depth == 0 => {
                let prev_colon =
                    byte_idx.checked_sub(1).and_then(|idx| bytes.get(idx)) == Some(&b':');
                let next_colon = bytes.get(byte_idx.saturating_add(1)) == Some(&b':');
                if !prev_colon && !next_colon {
                    return Some(byte_idx);
                }
            }
            _ => {}
        }
    }
    None
}

/// The variant of a match-arm pattern `Path::Variant(name)` whose single payload is the
/// identifier `name`.
fn single_payload_variant(pat: AstNode<'_>, name: &str, src: &str) -> Option<String> {
    let ks = kinds();
    let inner = if pat.kind_id() == ks.match_pattern {
        pat.named_child(0)?
    } else {
        pat
    };
    if inner.kind_id() != ks.tuple_struct_pattern
        || pat.child_by_field_id(field_ids().condition).is_some()
    {
        return None;
    }
    let type_node = inner.child_by_field_id(field_ids().type_kw)?;
    let type_start = type_node.start_byte();
    let payload: Vec<AstNode<'_>> = inner
        .named_children()
        .filter(|child| child.start_byte() != type_start)
        .collect();
    match payload.as_slice() {
        [only] if only.kind_id() == ks.identifier && only.text(src) == name => {
            path_segments(type_node, src).last().cloned()
        }
        _ => None,
    }
}

/// Whether `block` directly declares any `struct`, `enum`, `union`, `type`, or `trait` item.
fn has_block_type_decls(block: AstNode<'_>) -> bool {
    let ks = kinds();
    block.named_children().any(|child| {
        let kind = child.kind_id();
        kind == ks.struct_item
            || kind == ks.enum_item
            || kind == ks.union_item
            || kind == ks.type_item
            || kind == ks.trait_item
    })
}

/// Lowers a type expression written inside a re-parsed macro or `thread_local!` item
/// (e.g. `RefCell<Option<Memo>>`) into a [`Ty`] with recursive `#elem` tracking.
pub(crate) fn lower_synthetic_type_text(
    ctx: &FileCtx,
    block_scopes: &[(Span, BTreeMap<String, String>)],
    raw: &str,
) -> Ty {
    let trimmed = raw
        .trim()
        .trim_start_matches('&')
        .trim_start_matches("mut ")
        .trim();
    let (head, arg_str) =
        trimmed
            .find('<')
            .filter(|_| trimmed.ends_with('>'))
            .map_or((trimmed, None), |open| {
                (
                    trimmed.get(..open).unwrap_or(trimmed).trim(),
                    trimmed.get(open.saturating_add(1)..trimmed.len().saturating_sub(1)),
                )
            });
    let base = head.rsplit("::").next().unwrap_or(head).trim();
    let real = block_scopes
        .iter()
        .rev()
        .find_map(|(_, map)| map.get(base).cloned())
        .unwrap_or_else(|| ctx.internal_real_name(base).unwrap_or(base).to_owned());
    let elem = arg_str.and_then(|args| {
        let first = split_top_level(args, ',')
            .into_iter()
            .map(|(_, seg)| seg.trim())
            .find(|seg| !seg.is_empty() && !seg.starts_with('\''))?;
        let inner = lower_synthetic_type_text(ctx, block_scopes, first);
        (!inner.text.is_empty()).then(|| Box::new(inner))
    });
    Ty {
        text: real,
        elem,
        map_key: None,
        tuple_elems: Vec::new(),
        err: None,
        refs: Vec::new(),
        bounds: Vec::new(),
    }
}

/// Collects explicit `return expr;` values inside `node` without descending into nested
/// closures or function items.
fn collect_closure_return_exprs<'tree>(node: AstNode<'tree>, out: &mut Vec<AstNode<'tree>>) {
    let ks = kinds();
    let kind = node.kind_id();
    if kind == infer::return_expression_kind() {
        if let Some(expr) = node.named_child(0) {
            out.push(expr);
        }
        return;
    }
    if kind == ks.closure_expression || kind == ks.function_item {
        return;
    }
    for child in node.named_children() {
        collect_closure_return_exprs(child, out);
    }
}

/// Formats a lowered [`Ty`] for [`CallSite::arg_types`] / `lambda_result_binding`.
fn format_ty_for_arg(ty: &Ty) -> String {
    if let Some(elem) = ty.elem.as_deref()
        && !elem.text.is_empty()
        && elem.text != "#unknown"
        && !ty.text.contains('<')
    {
        if let Some(key) = ty.map_key.as_deref()
            && !key.text.is_empty()
            && key.text != "#unknown"
        {
            return format!(
                "{}<{}, {}>",
                ty.text,
                format_ty_for_arg(key),
                format_ty_for_arg(elem)
            );
        }
        return format!("{}<{}>", ty.text, format_ty_for_arg(elem));
    }
    ty.text.clone()
}

/// Formats an inferred [`std_sigs::RTy`] for [`CallSite::arg_types`] / `lambda_result_binding`.
fn format_rty_for_arg(ty: &std_sigs::RTy) -> Option<String> {
    match ty {
        std_sigs::RTy::Ws(ws) => {
            if ws.ty.text.is_empty() || ws.ty.text.starts_with('%') || ws.ty.text == "#unknown" {
                return None;
            }
            if ws.args.is_empty() {
                Some(ws.ty.text.clone())
            } else {
                let args: Vec<String> = ws
                    .args
                    .iter()
                    .map(|arg| format_rty_for_arg(arg).unwrap_or_else(|| "?".to_owned()))
                    .collect();
                Some(format!("{}<{}>", ws.ty.text, args.join(", ")))
            }
        }
        std_sigs::RTy::Std(head, args) => {
            if args.is_empty() {
                Some((*head).to_owned())
            } else {
                let rendered: Vec<String> = args
                    .iter()
                    .map(|arg| format_rty_for_arg(arg).unwrap_or_else(|| "?".to_owned()))
                    .collect();
                Some(format!("{head}<{}>", rendered.join(", ")))
            }
        }
        std_sigs::RTy::Tuple(elems) => {
            let rendered: Vec<String> = elems
                .iter()
                .map(|elem| format_rty_for_arg(elem).unwrap_or_else(|| "?".to_owned()))
                .collect();
            Some(format!("({})", rendered.join(", ")))
        }
        std_sigs::RTy::Unknown
        | std_sigs::RTy::Never
        | std_sigs::RTy::Unit
        | std_sigs::RTy::Func(_)
        | std_sigs::RTy::Later(_) => None,
    }
}
