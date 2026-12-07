//! Local type inference for function bodies.
//!
//! The chain model in [`super`] names a receiver by a dotted text the core resolver walks; it
//! keeps one element type per value and guesses from method names. This module computes the
//! full generic type of an expression instead ([`RTy`]): from declared types of locals,
//! parameters and same-file declarations, through the generic-aware std signatures of
//! [`crate::std_sigs`], and in both directions (a closure parameter is typed by the method
//! the closure is passed to, the method's result by what the closure returns).
//!
//! When the type of a receiver is fully known, it is bound to a synthetic local declared
//! with that type, which the core resolves like any declared local. Anything unknown (a
//! type declared in another file, a method the tables do not list) yields
//! [`RTy::Unknown`] and the receiver stays with the chain model.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::sync::Arc;
#[cfg(test)]
use core::cell::Cell;
use core::mem;
use std::sync::OnceLock;

#[cfg(test)]
use uhdiff_hir::hir::File as HirFile;
use uhdiff_hir::hir::{Binding, BindingSource, receiver_type_binding, signature_binding};
#[cfg(test)]
use uhdiff_hir::parse::treesitter::ParseError;
use uhdiff_hir::parse::treesitter::Span;

use super::{BodyWalker, Chain, block_tail_expr, find_kind};
use crate::ast::{AstNode, field_ids, kinds, parse_with};
use crate::context::{PathRoot, path_segments};
use crate::defer::{self, Arg, FnRef, Invoke, Op};
#[cfg(test)]
use crate::extract::file as extract_file;
use crate::extract::{Lowerer, Scope, Ty, is_std_root};
use crate::language;
use crate::std_sigs::{self, Ask, RTy, WsTy};

/// Identity of a syntax node within its tree: start byte, end byte and kind.
type NodeKey = (u32, u32, u16);

/// The key of `node`.
fn key(node: AstNode<'_>) -> NodeKey {
    (node.start_byte(), node.end_byte(), node.kind_id())
}

/// Node kinds only the inference needs.
#[derive(Debug)]
struct ExtraKinds {
    /// `return_expression`.
    return_expression: u16,
    /// `break_expression`.
    break_expression: u16,
    /// `continue_expression`.
    continue_expression: u16,
    /// `async_block`.
    async_block: u16,
    /// `const_block`.
    const_block: u16,
    /// `ordered_field_declaration_list`.
    ordered_fields: u16,
    /// `field_declaration_list`.
    named_fields: u16,
    /// `shorthand_field_identifier`.
    shorthand_field: u16,
    /// `unit_expression`.
    unit_expression: u16,
    /// `source_file`.
    source_file: u16,
}

/// Extra node kinds cached once for expression inference.
fn extra() -> &'static ExtraKinds {
    static EXTRA: OnceLock<ExtraKinds> = OnceLock::new();
    EXTRA.get_or_init(|| {
        let lang = language();
        let id = |name: &str| lang.id_for_node_kind(name, true);
        ExtraKinds {
            return_expression: id("return_expression"),
            break_expression: id("break_expression"),
            continue_expression: id("continue_expression"),
            async_block: id("async_block"),
            const_block: id("const_block"),
            ordered_fields: id("ordered_field_declaration_list"),
            named_fields: id("field_declaration_list"),
            shorthand_field: id("shorthand_field_identifier"),
            unit_expression: id("unit_expression"),
            source_file: id("source_file"),
        }
    })
}

/// Returns the tree-sitter node kind ID for `return_expression`.
pub(super) fn return_expression_kind() -> u16 {
    extra().return_expression
}

/// Types of the file-level declarations of one file, as their signatures spell them.
#[derive(Debug, Default)]
pub(crate) struct Decls {
    /// Names of the structs and enums declared at file level.
    types: BTreeSet<String>,
    /// Field types by `(type, field name or tuple index)`.
    fields: BTreeMap<(String, String), RTy>,
    /// Payload types of tuple-like enum variants by `(enum, variant)`.
    variants: BTreeMap<(String, String), Vec<RTy>>,
    /// Return types of methods by `(type, method)`; `None` when declared more than once.
    methods: BTreeMap<(String, String), Option<RTy>>,
    /// Return types of free functions; `None` when declared more than once.
    fns: BTreeMap<String, Option<RTy>>,
    /// Types of constants and statics.
    consts: BTreeMap<String, RTy>,
}

#[cfg(test)]
thread_local! {
    /// Set while [`chain_model_file`] lowers a file.
    static CHAIN_MODEL_ONLY: Cell<bool> = const { Cell::new(false) };
}

/// Lowers `source` with expression typing off, so that every receiver is named by the
/// chain model alone: what a file gets wherever a type is declared in another file. The
/// unit tests of that model pin its output with this.
#[cfg(test)]
pub(crate) fn chain_model_file(source: &str) -> Result<HirFile, ParseError> {
    CHAIN_MODEL_ONLY.set(true);
    let lowered = extract_file(source);
    CHAIN_MODEL_ONLY.set(false);
    lowered
}

impl Decls {
    /// Whether `name` is a constant or static of function-pointer type.
    pub(crate) fn is_fn_const(&self, name: &str) -> bool {
        matches!(self.consts.get(name), Some(RTy::Func(_)))
    }
}

/// Names a signature may mention that mean nothing outside its item.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Hidden<'names> {
    /// Generic parameters of the item and of its `impl`.
    params: &'names [String],
    /// What `Self` stands for, when known.
    self_ty: Option<&'names RTy>,
    /// In a signature stated for other files: the type parameters of the declaration it
    /// belongs to, by position. Each is written as the leaf [`defer::param_leaf`], which a
    /// use replaces with the type argument at that position. `None` for a type this file
    /// keeps to itself, where a hidden name leaves the whole type unknown.
    indexed: Option<&'names [String]>,
    /// Callable-level generic type parameters by position, written as [`defer::fn_param_leaf`]
    /// (`%F<k>`).
    fn_indexed: Option<&'names [String]>,
}

/// The leaf a signature writes for type parameter `position` of its declaration.
fn param_leaf(position: usize) -> RTy {
    RTy::Ws(Box::new(WsTy {
        ty: Ty {
            text: defer::param_leaf(position),
            ..Ty::default()
        },
        local: None,
        view: RTy::Unknown,
        scope: None,
        args: Vec::new(),
    }))
}

/// The leaf a signature writes for callable-level type parameter `position` (`%F<k>`).
fn fn_param_leaf(position: usize) -> RTy {
    RTy::Ws(Box::new(WsTy {
        ty: Ty {
            text: defer::fn_param_leaf(position),
            ..Ty::default()
        },
        local: None,
        view: RTy::Unknown,
        scope: None,
        args: Vec::new(),
    }))
}

/// Wraps the inner tokens of a `thread_local! { ... }` / `thread_local!( ... )` invocation
/// in a synthetic `mod __tl { ... }` source string so `pub`, doc comments, attributes,
/// multiple `static` entries, and `= const { ... };` initializers parse as Rust items.
pub(crate) fn wrap_thread_local_mod(raw: &str) -> Option<String> {
    let trimmed = raw.trim();
    let inner = [('{', '}'), ('(', ')'), ('[', ']')]
        .into_iter()
        .find_map(|(open, close)| trimmed.strip_prefix(open)?.strip_suffix(close))
        .unwrap_or(trimmed);
    if inner.trim().is_empty() {
        return None;
    }
    Some(format!("mod __tl {{\n{inner}\n}}"))
}

/// Whether `text` uses one of `names` (or `Self`) as an identifier.
fn mentions(text: &str, names: &[String]) -> bool {
    text.split(|ch: char| !(ch.is_alphanumeric() || ch == '_'))
        .any(|word| word == "Self" || names.iter().any(|name| name == word))
}

/// The generic type parameter names an item declares.
fn type_param_names(item: AstNode<'_>, src: &str) -> Vec<String> {
    let ks = kinds();
    let mut out = Vec::new();
    if let Some(params) = item.child_by_field_id(field_ids().type_parameters) {
        for param in params.named_children() {
            if param.kind_id() == ks.lifetime {
                continue;
            }
            let name = param
                .child_by_field_id(field_ids().name)
                .or_else(|| param.child_by_field_id(field_ids().left))
                .or_else(|| param.named_child(0))
                .unwrap_or(param);
            out.push(name.text(src).to_owned());
        }
    }
    out
}

#[expect(
    clippy::multiple_inherent_impl,
    reason = "the type inference of a file lives in its own module"
)]
impl Lowerer<'_> {
    /// The canonical name of the std type the path `parents::name` names in this file, when
    /// it is one whose methods [`std_sigs`] models.
    fn std_head(&self, parents: &[String], name: &str) -> Option<&'static str> {
        if parents.is_empty() {
            if self.ctx.local_types.contains(name) || self.ctx.is_internal_alias(name) {
                return None;
            }
            if let Some(full) = self.ctx.external.get(name) {
                if !full.first().is_some_and(|root| is_std_root(root)) {
                    return None;
                }
                return std_sigs::canonical(full.last()?);
            }
            return matches!(name, "Vec" | "Option" | "Result" | "String" | "Box")
                .then(|| std_sigs::canonical(name))
                .flatten();
        }
        match self.ctx.resolve_path(parents) {
            PathRoot::External(_) => self
                .ctx
                .expand_external(parents)
                .first()
                .is_some_and(|root| is_std_root(root))
                .then(|| std_sigs::canonical(name))
                .flatten(),
            PathRoot::Internal(_) | PathRoot::SelfType | PathRoot::Unknown => None,
        }
    }

    /// The type a type expression spells. `hidden` names what the expression may mention
    /// that is meaningless where the type is used (a signature of another item).
    pub(crate) fn rty_type(
        &mut self,
        node: AstNode<'_>,
        scope: &Scope,
        hidden: Option<Hidden<'_>>,
    ) -> RTy {
        let ks = kinds();
        let fs = field_ids();
        let kind = node.kind_id();
        if kind == ks.reference_type {
            node.child_by_field_id(fs.type_kw)
                .map_or(RTy::Unknown, |inner| self.rty_type(inner, scope, hidden))
        } else if kind == ks.pointer_type {
            let pointee = node
                .child_by_field_id(fs.type_kw)
                .map_or(RTy::Unknown, |inner| self.rty_type(inner, scope, hidden));
            RTy::std("pointer", vec![pointee])
        } else if kind == ks.tuple_type {
            let count = node.named_child_count();
            let text = node.text(self.src);
            if count == 0 {
                RTy::Unit
            } else if count == 1 && !text.trim_end_matches(')').trim_end().ends_with(',') {
                node.named_child(0)
                    .map_or(RTy::Unknown, |inner| self.rty_type(inner, scope, hidden))
            } else {
                RTy::Tuple(
                    node.named_children()
                        .map(|child| self.rty_type(child, scope, hidden))
                        .collect(),
                )
            }
        } else if kind == ks.array_type {
            RTy::slice(
                node.child_by_field_id(fs.element)
                    .map_or(RTy::Unknown, |inner| self.rty_type(inner, scope, hidden)),
            )
        } else if kind == ks.primitive_type {
            std_sigs::primitive(node.text(self.src)).map_or(RTy::Unknown, RTy::prim)
        } else if kind == ks.function_type {
            RTy::Func(Box::new(
                node.child_by_field_id(fs.return_type)
                    .map_or(RTy::Unit, |ret| self.rty_type(ret, scope, hidden)),
            ))
        } else if kind == ks.abstract_type || kind == ks.dynamic_type || kind == ks.bounded_type {
            self.rty_trait(node, scope, hidden)
        } else if kind == ks.type_identifier
            || kind == ks.scoped_type_identifier
            || kind == ks.generic_type
            || kind == ks.identifier
            || kind == ks.scoped_identifier
        {
            self.rty_named(node, scope, hidden)
        } else {
            match node.text(self.src) {
                "()" => RTy::Unit,
                "!" => RTy::Never,
                _ => RTy::Unknown,
            }
        }
    }

    /// The type of an `impl Trait` / `dyn Trait` / `A + B` expression: an iterator by its
    /// `Item`, a callable by its return type, else the bound as the type lowering sees it.
    fn rty_trait(&mut self, node: AstNode<'_>, scope: &Scope, hidden: Option<Hidden<'_>>) -> RTy {
        let ks = kinds();
        let fs = field_ids();
        let mut bounds = Vec::new();
        let inner = node.child_by_field_id(fs.trait_kw).or_else(|| {
            (node.kind_id() != ks.bounded_type)
                .then(|| node.named_child(0))
                .flatten()
        });
        match inner {
            Some(bound) if bound.kind_id() == ks.bounded_type => {
                bounds.extend(bound.named_children());
            }
            Some(bound) => bounds.push(bound),
            None => bounds.extend(node.named_children()),
        }
        for bound in bounds {
            let bound_kind = bound.kind_id();
            if bound_kind == ks.function_type {
                return self.rty_type(bound, scope, hidden);
            }
            if bound_kind != ks.generic_type {
                continue;
            }
            let segs = path_segments(bound, self.src);
            let is_future = segs
                .last()
                .is_some_and(|name| matches!(name.as_str(), "Future" | "IntoFuture"));
            if is_future {
                let output = bound
                    .child_by_field_id(fs.type_arguments)
                    .into_iter()
                    .flat_map(AstNode::named_children)
                    .find(|arg| {
                        arg.kind_id() == ks.type_binding
                            && arg
                                .child_by_field_id(fs.name)
                                .is_some_and(|name| name.text(self.src) == "Output")
                    })
                    .and_then(|binding| binding.child_by_field_id(fs.type_kw));
                if let Some(output_node) = output {
                    return RTy::std("Future", vec![self.rty_type(output_node, scope, hidden)]);
                }
            }
            let is_iterator = segs.last().is_some_and(|name| {
                matches!(
                    name.as_str(),
                    "Iterator" | "IntoIterator" | "DoubleEndedIterator" | "ExactSizeIterator"
                )
            });
            if !is_iterator {
                continue;
            }
            let item = bound
                .child_by_field_id(fs.type_arguments)
                .into_iter()
                .flat_map(AstNode::named_children)
                .find(|arg| {
                    arg.kind_id() == ks.type_binding
                        && arg
                            .child_by_field_id(fs.name)
                            .is_some_and(|name| name.text(self.src) == "Item")
                })
                .and_then(|binding| binding.child_by_field_id(fs.type_kw));
            if let Some(item_node) = item {
                return RTy::iter(self.rty_type(item_node, scope, hidden));
            }
        }
        self.ws_leaf(node, scope, hidden, None, Vec::new())
    }

    /// The type a (possibly generic, possibly path-qualified) type name spells.
    fn rty_named(&mut self, node: AstNode<'_>, scope: &Scope, hidden: Option<Hidden<'_>>) -> RTy {
        let ks = kinds();
        let segments = path_segments(node, self.src);
        let Some((name, parents)) = segments.split_last() else {
            return RTy::Unknown;
        };
        let mut args = Vec::new();
        if node.kind_id() == ks.generic_type
            && let Some(list) = node.child_by_field_id(field_ids().type_arguments)
        {
            for arg in list.named_children() {
                let arg_kind = arg.kind_id();
                if ks.is_literal(arg_kind) {
                    // A const argument: no type, but a position of its own.
                    args.push(RTy::Unknown);
                } else if arg_kind != ks.lifetime && arg_kind != ks.type_binding {
                    args.push(self.rty_type(arg, scope, hidden));
                } else {
                    // Lifetimes and associated-type bindings are no type arguments.
                }
            }
        }
        if parents.is_empty() {
            if name == "Self" {
                return hidden.map_or_else(
                    || self.ws_leaf(node, scope, None, scope.owner.as_deref(), args),
                    |names| names.self_ty.cloned().unwrap_or_default(),
                );
            }
            if let Some(position) =
                hidden.and_then(|names| names.fn_indexed?.iter().position(|param| param == name))
            {
                return fn_param_leaf(position);
            }
            if let Some(position) =
                hidden.and_then(|names| names.indexed?.iter().position(|param| param == name))
            {
                return param_leaf(position);
            }
            if hidden.is_some_and(|names| names.params.contains(name)) {
                return RTy::Unknown;
            }
            if let Some(qualified) = self.resolve_block_type(name).map(str::to_owned) {
                return RTy::Ws(Box::new(WsTy {
                    ty: Ty {
                        text: qualified.clone(),
                        ..Ty::default()
                    },
                    local: Some(qualified),
                    view: RTy::Unknown,
                    scope: None,
                    args,
                }));
            }
            if scope.generics.contains_key(name) {
                return self.ws_leaf(node, scope, hidden, None, args);
            }
        }
        if let Some(head) = self.std_head(parents, name) {
            return match (head, args.len()) {
                ("Result", 1) => RTy::res(args.pop().unwrap_or_default(), RTy::Unknown),
                ("Result", 0) => {
                    if parents.last().is_some_and(|module| module == "fmt") {
                        RTy::res(RTy::Unit, RTy::Unknown)
                    } else {
                        RTy::Unknown
                    }
                }
                _ => RTy::std(head, args),
            };
        }
        // `anyhow::Result<T>`, `io::Result<T>`, a crate's own `Result<T>`: by universal
        // convention an alias of `core::result::Result<T, TheError>`.
        if name == "Result" && args.len() == 1 {
            return RTy::res(args.pop().unwrap_or_default(), RTy::Unknown);
        }
        let local = parents.is_empty().then_some(name.as_str());
        self.ws_leaf(node, scope, hidden, local, args)
    }

    /// A non-std type as the type lowering sees it; unknown when it mentions a hidden name.
    fn ws_leaf(
        &mut self,
        node: AstNode<'_>,
        scope: &Scope,
        hidden: Option<Hidden<'_>>,
        name: Option<&str>,
        args: Vec<RTy>,
    ) -> RTy {
        let ty = if hidden.is_some_and(|names| mentions(node.text(self.src), names.params)) {
            // `Wrapper<T>` in a signature: the type the head names, whatever `T` is (the
            // arguments are typed one by one in `args`).
            let stated =
                hidden.is_some_and(|names| names.indexed.is_some() || names.fn_indexed.is_some());
            let head = (stated && node.kind_id() == kinds().generic_type)
                .then(|| node.child_by_field_id(field_ids().type_kw))
                .flatten()
                .filter(|head| {
                    !hidden.is_some_and(|names| mentions(head.text(self.src), names.params))
                });
            match head {
                Some(named) => self.lower_type(named, scope),
                None => return RTy::Unknown,
            }
        } else {
            self.lower_type(node, scope)
        };
        if ty.text.is_empty() || ty.text.contains("#unknown") || ty.text == "_" {
            return RTy::Unknown;
        }
        let local = name
            .filter(|declared| !self.in_inline_mod && self.decls.types.contains(*declared))
            .map(str::to_owned);
        // The hasher is the only difference from the std collection: same methods.
        let view = match name {
            Some("FxHashMap") => RTy::std("HashMap", args.clone()),
            Some("FxHashSet") => RTy::std("HashSet", args.clone()),
            _ => RTy::Unknown,
        };
        RTy::Ws(Box::new(WsTy {
            ty,
            local,
            view,
            scope: None,
            args,
        }))
    }

    /// The lowered type a synthetic local of type `ty` is declared with, in the conventions
    /// of [`Lowerer::lower_type`]; `None` when `ty` has no such spelling.
    pub(crate) fn rty_to_ty(&mut self, ty: &RTy) -> Option<Ty> {
        match ty {
            RTy::Ws(ws) => Some(ws.ty.clone()),
            RTy::Tuple(elems) => {
                let mut tuple_elems = Vec::new();
                for elem in elems {
                    tuple_elems.push(self.rty_to_ty(elem)?);
                }
                Some(Ty {
                    text: "tuple#builtin".to_owned(),
                    tuple_elems,
                    ..Ty::default()
                })
            }
            RTy::Std(head, args) => self.std_to_ty(head, args),
            RTy::Unknown | RTy::Never | RTy::Unit | RTy::Func(_) | RTy::Later(_) => None,
        }
    }

    /// [`Self::rty_to_ty`] of the std type `head<args>`.
    fn std_to_ty(&mut self, head: &'static str, args: &[RTy]) -> Option<Ty> {
        let first = args.first().and_then(|arg| self.rty_to_ty(arg));
        let second = args.get(1).and_then(|arg| self.rty_to_ty(arg));
        let boxed = |inner: Option<Ty>| inner.map(Box::new);
        Some(match head {
            "Future" => return None,
            // Seen through to what they deref to, whose methods are the ones called on them
            // (`Cow`'s own few are named in `inferred_chain`).
            "Cow" | "Ref" | "RefMut" | "MutexGuard" | "RwLockReadGuard" | "RwLockWriteGuard"
            | "LazyLock" => return first,
            "Box" | "Rc" | "Arc" | "Pin" => {
                let mut inner = first?;
                if !inner.text.starts_with("func(") && !inner.text.contains(['<', '#']) {
                    inner.text = format!("{head}<{}>", inner.text);
                }
                inner
            }
            "Vec" | "Option" => Ty {
                text: head.to_owned(),
                elem: boxed(first),
                ..Ty::default()
            },
            "Result" => Ty {
                text: head.to_owned(),
                elem: boxed(first),
                // An error of unknown type is still not the `Result` itself.
                err: Some(second.map_or_else(|| "#unknown".to_owned(), |err| err.text)),
                ..Ty::default()
            },
            "slice" => Ty {
                text: "slice".to_owned(),
                elem: boxed(first),
                ..Ty::default()
            },
            "pointer" => {
                self.note_external_root("pointer");
                Ty {
                    text: "pointer".to_owned(),
                    elem: boxed(first),
                    ..Ty::default()
                }
            }
            "String" => Ty {
                text: head.to_owned(),
                ..Ty::default()
            },
            "Iterator" | "Peekable" => Ty {
                text: self.external_type_text(&["core".to_owned()], head),
                elem: boxed(first),
                ..Ty::default()
            },
            "HashMap" | "BTreeMap" => Ty {
                text: self.external_type_text(&["std".to_owned()], head),
                elem: boxed(second),
                map_key: boxed(first),
                ..Ty::default()
            },
            "Entry" | "OccupiedEntry" | "VacantEntry" => Ty {
                text: self.external_type_text(&["std".to_owned()], head),
                elem: boxed(second),
                ..Ty::default()
            },
            _ if std_sigs::primitive(head).is_some() => {
                self.note_external_root(head);
                Ty {
                    text: head.to_owned(),
                    ..Ty::default()
                }
            }
            _ => Ty {
                text: self.external_type_text(&["std".to_owned()], head),
                elem: boxed(first),
                ..Ty::default()
            },
        })
    }

    /// Records the types the file-level declarations under `root` spell: struct fields,
    /// enum variant payloads, function and method return types, constants and statics.
    pub(crate) fn collect_decls(&mut self, root: AstNode<'_>) {
        let ks = kinds();
        let fs = field_ids();
        for item in root.named_children() {
            let kind = item.kind_id();
            if (kind == ks.struct_item || kind == ks.enum_item)
                && let Some(name) = item.child_by_field_id(fs.name)
            {
                let _: bool = self.decls.types.insert(name.text(self.src).to_owned());
            }
        }
        let scope = Scope::default();
        for item in root.named_children() {
            let kind = item.kind_id();
            if kind == ks.struct_item {
                self.collect_struct(item, &scope);
            } else if kind == ks.enum_item {
                self.collect_enum(item, &scope);
            } else if kind == ks.impl_item {
                self.collect_impl(item, &scope);
            } else if kind == ks.function_item {
                if let Some((name, ret)) = self.fn_return(item, &scope, &[], None) {
                    let slot = self.decls.fns.entry(name).or_insert(None);
                    *slot = ret;
                }
            } else if (kind == ks.const_item || kind == ks.static_item)
                && let Some(name) = item.child_by_field_id(fs.name)
                && let Some(ty_node) = item.child_by_field_id(fs.type_kw)
            {
                let mut ty = self.rty_type(ty_node, &scope, None);
                if kind == ks.static_item {
                    let span = item.span();
                    let in_tl = self.thread_local_spans.iter().any(|&(start, end)| {
                        usize::try_from(span.start_byte).is_ok_and(|sb| sb >= start)
                            && usize::try_from(span.end_byte).is_ok_and(|eb| eb <= end)
                    });
                    if in_tl {
                        ty = RTy::std("LocalKey", vec![ty]);
                    }
                }
                drop(self.decls.consts.insert(name.text(self.src).to_owned(), ty));
            } else if kind == ks.macro_invocation
                && item
                    .child_by_field_id(fs.macro_kw)
                    .is_some_and(|name| name.text(self.src).ends_with("thread_local"))
                && let Some(tokens) = item
                    .named_children()
                    .find(|child| child.kind_id() == ks.token_tree)
                && let Some(synthetic) = wrap_thread_local_mod(tokens.text(self.src))
            {
                if parse_with(&synthetic, |parsed| {
                    let root_node = AstNode::new(parsed.root_node());
                    if root_node.has_error() {
                        return;
                    }
                    let Some(mod_body) = find_kind(root_node, ks.declaration_list) else {
                        return;
                    };
                    for child in mod_body.named_children() {
                        if child.kind_id() == ks.static_item
                            && let (Some(name_node), Some(ty_node)) = (
                                child.child_by_field_id(fs.name),
                                child.child_by_field_id(fs.type_kw),
                            )
                        {
                            let inner = self.rty_synthetic(ty_node, &synthetic);
                            let key_ty = RTy::std("LocalKey", vec![inner]);
                            drop(
                                self.decls
                                    .consts
                                    .insert(name_node.text(&synthetic).to_owned(), key_ty),
                            );
                        }
                    }
                })
                .is_ok()
                {}
            } else {
                // Other items declare nothing a body's expression is typed by.
            }
        }
    }

    /// Lowers a type AST node inside a synthetic source string (e.g. re-parsed `thread_local!`)
    /// without reading `self.src` offsets.
    #[expect(
        clippy::too_many_lines,
        reason = "dispatches primitive, pointer, tuple, slice, function, and named synthetic types"
    )]
    pub(crate) fn rty_synthetic(&self, node: AstNode<'_>, src: &str) -> RTy {
        let ks = kinds();
        let fs = field_ids();
        let kind = node.kind_id();
        if kind == ks.reference_type {
            return node
                .child_by_field_id(fs.type_kw)
                .map_or(RTy::Unknown, |inner| self.rty_synthetic(inner, src));
        }
        if kind == ks.pointer_type {
            let pointee = node
                .child_by_field_id(fs.type_kw)
                .map_or(RTy::Unknown, |inner| self.rty_synthetic(inner, src));
            return RTy::std("pointer", vec![pointee]);
        }
        if kind == ks.tuple_type {
            let count = node.named_child_count();
            let text = node.text(src);
            if count == 0 {
                return RTy::Unit;
            }
            if count == 1 && !text.trim_end_matches(')').trim_end().ends_with(',') {
                return node
                    .named_child(0)
                    .map_or(RTy::Unknown, |inner| self.rty_synthetic(inner, src));
            }
            return RTy::Tuple(
                node.named_children()
                    .map(|child| self.rty_synthetic(child, src))
                    .collect(),
            );
        }
        if kind == ks.array_type {
            return RTy::slice(
                node.child_by_field_id(fs.element)
                    .map_or(RTy::Unknown, |inner| self.rty_synthetic(inner, src)),
            );
        }
        if kind == ks.primitive_type {
            return std_sigs::primitive(node.text(src)).map_or(RTy::Unknown, RTy::prim);
        }
        if kind == ks.function_type {
            return RTy::Func(Box::new(
                node.child_by_field_id(fs.return_type)
                    .map_or(RTy::Unit, |ret| self.rty_synthetic(ret, src)),
            ));
        }
        if !(kind == ks.type_identifier
            || kind == ks.scoped_type_identifier
            || kind == ks.generic_type
            || kind == ks.identifier
            || kind == ks.scoped_identifier)
        {
            return match node.text(src) {
                "()" => RTy::Unit,
                "!" => RTy::Never,
                _ => RTy::Unknown,
            };
        }
        let segments = path_segments(node, src);
        let Some((name, parents)) = segments.split_last() else {
            return RTy::Unknown;
        };
        let mut args = Vec::new();
        if kind == ks.generic_type
            && let Some(list) = node.child_by_field_id(fs.type_arguments)
        {
            for arg in list.named_children() {
                let arg_kind = arg.kind_id();
                if ks.is_literal(arg_kind) {
                    args.push(RTy::Unknown);
                } else if arg_kind != ks.lifetime && arg_kind != ks.type_binding {
                    args.push(self.rty_synthetic(arg, src));
                } else {
                    // Lifetimes and associated type bindings are not positional type args.
                }
            }
        }
        if let Some(head) = self.std_head(parents, name) {
            return match (head, args.len()) {
                ("Result", 1) => RTy::res(args.pop().unwrap_or_default(), RTy::Unknown),
                ("Result", 0) => RTy::Unknown,
                _ => RTy::std(head, args),
            };
        }
        if name == "Result" && args.len() == 1 {
            return RTy::res(args.pop().unwrap_or_default(), RTy::Unknown);
        }
        let resolved = if parents.is_empty() {
            self.resolve_block_type(name).map_or_else(
                || self.ctx.internal_real_name(name).unwrap_or(name).to_owned(),
                str::to_owned,
            )
        } else {
            self.mod_fn_callee(parents, name)
                .unwrap_or_else(|| name.clone())
        };
        let local = parents
            .is_empty()
            .then_some(resolved.as_str())
            .filter(|declared| {
                !self.in_inline_mod
                    && (self.decls.types.contains(*declared)
                        || self.block_items.contains(*declared))
            })
            .map(str::to_owned);
        let view = match name.as_str() {
            "FxHashMap" => RTy::std("HashMap", args.clone()),
            "FxHashSet" => RTy::std("HashSet", args.clone()),
            _ => RTy::Unknown,
        };
        RTy::Ws(Box::new(WsTy {
            ty: Ty {
                text: resolved,
                ..Ty::default()
            },
            local,
            view,
            scope: None,
            args,
        }))
    }

    /// The field types of a struct (or of one enum variant's payload) body.
    fn field_types(
        &mut self,
        body: AstNode<'_>,
        scope: &Scope,
        params: &[String],
        indexed: Option<&[String]>,
    ) -> Vec<(String, RTy)> {
        let ks = kinds();
        let fs = field_ids();
        let ex = extra();
        let hidden = Some(Hidden {
            params,
            self_ty: None,
            indexed,
            fn_indexed: None,
        });
        let mut out = Vec::new();
        if body.kind_id() == ex.named_fields {
            for field in body.named_children() {
                if field.kind_id() == ks.field_declaration
                    && let Some(name) = field.child_by_field_id(fs.name)
                    && let Some(ty_node) = field.child_by_field_id(fs.type_kw)
                {
                    let ty = self.rty_type(ty_node, scope, hidden);
                    out.push((name.text(self.src).to_owned(), ty));
                }
            }
        } else if body.kind_id() == ex.ordered_fields {
            let mut idx = 0_usize;
            for child in body.named_children() {
                let child_kind = child.kind_id();
                if child_kind == ks.visibility_modifier
                    || child_kind == ks.attribute_item
                    || ks.is_comment(child_kind)
                {
                    continue;
                }
                let ty = self.rty_type(child, scope, hidden);
                out.push((idx.to_string(), ty));
                idx = idx.saturating_add(1);
            }
        } else {
            // A unit struct or variant has no fields.
        }
        out
    }

    /// Records the field types of a file-level struct.
    fn collect_struct(&mut self, item: AstNode<'_>, scope: &Scope) {
        let fs = field_ids();
        let (Some(name), Some(body)) = (
            item.child_by_field_id(fs.name),
            item.child_by_field_id(fs.body),
        ) else {
            return;
        };
        let owner = name.text(self.src).to_owned();
        let params = type_param_names(item, self.src);
        for (field, ty) in self.field_types(body, scope, &params, None) {
            drop(self.decls.fields.insert((owner.clone(), field), ty));
        }
    }

    /// Records the payload types of the tuple-like variants of a file-level enum.
    fn collect_enum(&mut self, item: AstNode<'_>, scope: &Scope) {
        let ks = kinds();
        let fs = field_ids();
        let (Some(name), Some(body)) = (
            item.child_by_field_id(fs.name),
            item.child_by_field_id(fs.body),
        ) else {
            return;
        };
        let owner = name.text(self.src).to_owned();
        let params = type_param_names(item, self.src);
        for variant in body.named_children() {
            if variant.kind_id() != ks.enum_variant {
                continue;
            }
            let Some(variant_name) = variant.child_by_field_id(fs.name) else {
                continue;
            };
            let payload = variant
                .child_by_field_id(fs.body)
                .filter(|list| list.kind_id() == extra().ordered_fields)
                .map_or_else(Vec::new, |list| {
                    self.field_types(list, scope, &params, None)
                });
            drop(self.decls.variants.insert(
                (owner.clone(), variant_name.text(self.src).to_owned()),
                payload.into_iter().map(|(_, ty)| ty).collect(),
            ));
        }
    }

    /// Records the return types of the methods of an `impl` of a file-level type.
    fn collect_impl(&mut self, item: AstNode<'_>, scope: &Scope) {
        let ks = kinds();
        let fs = field_ids();
        let (Some(ty_node), Some(body)) = (
            item.child_by_field_id(fs.type_kw),
            item.child_by_field_id(fs.body),
        ) else {
            return;
        };
        let segments = path_segments(ty_node, self.src);
        let [owner] = segments.as_slice() else {
            return;
        };
        if !self.decls.types.contains(owner) {
            return;
        }
        let params = type_param_names(item, self.src);
        let self_ty = if params.is_empty() {
            self.rty_type(ty_node, scope, None)
        } else {
            RTy::Unknown
        };
        for member in body.named_children() {
            if member.kind_id() != ks.function_item {
                continue;
            }
            if let Some((name, ret)) = self.fn_return(member, scope, &params, Some(&self_ty)) {
                let method_key = (owner.clone(), name);
                let slot = if self.decls.methods.contains_key(&method_key) {
                    None
                } else {
                    ret
                };
                drop(self.decls.methods.insert(method_key, slot));
            }
        }
    }

    /// The name and return type of a function item; the type is `None` when the function
    /// is declared more than once at file level.
    fn fn_return(
        &mut self,
        item: AstNode<'_>,
        scope: &Scope,
        outer_params: &[String],
        self_ty: Option<&RTy>,
    ) -> Option<(String, Option<RTy>)> {
        let fs = field_ids();
        let name_node = item.child_by_field_id(fs.name)?;
        let name = name_node.text(self.src).to_owned();
        if self_ty.is_none() && self.decls.fns.contains_key(&name) {
            return Some((name, None));
        }
        let own_params = type_param_names(item, self.src);
        if (!own_params.is_empty() || !outer_params.is_empty())
            && item.child_by_field_id(fs.return_type).is_some_and(|ret| {
                let text = ret.text(self.src);
                mentions(text, &own_params) || mentions(text, outer_params)
            })
        {
            return Some((name, None));
        }
        let ty = self.fn_signature(item, scope, outer_params, self_ty, None, None)?;
        Some((name, Some(ty)))
    }

    /// What the function item `item` returns, as its signature spells it: a `Future` of it
    /// for an `async fn`.
    fn fn_signature(
        &mut self,
        item: AstNode<'_>,
        scope: &Scope,
        outer_params: &[String],
        self_ty: Option<&RTy>,
        indexed: Option<&[String]>,
        fn_indexed: Option<&[String]>,
    ) -> Option<RTy> {
        let fs = field_ids();
        let name_node = item.child_by_field_id(fs.name)?;
        let mut params = type_param_names(item, self.src);
        params.extend(outer_params.iter().cloned());
        let hidden = Some(Hidden {
            params: &params,
            self_ty,
            indexed,
            fn_indexed,
        });
        let ret = item
            .child_by_field_id(fs.return_type)
            .map_or(RTy::Unit, |ret_node| self.rty_type(ret_node, scope, hidden));
        let head = text_between(self.src, item.start_byte(), name_node.start_byte());
        let is_async = head.split_whitespace().any(|word| word == "async");
        Some(if is_async {
            RTy::std("Future", vec![ret])
        } else {
            ret
        })
    }

    /// States the type `ty` of `member` of `owner` for the files that use the declaration
    /// ([`signature_binding`]). A member declared more than once in the file (under `cfg`s,
    /// in several `impl`s) states nothing: which one a use means is not this file's to say.
    fn note_signature(&mut self, owner: Option<&str>, member: &str, ty: &RTy) {
        let name = signature_binding(owner, member);
        let text = defer::Writer::expr(ty);
        let _: &mut Option<String> = self
            .signatures
            .entry(name)
            .and_modify(|stated| *stated = None)
            .or_insert_with(|| (text != "?").then_some(text));
    }

    /// States the types of the fields `body` declares for the type `owner`, each named
    /// `<prefix><field>` as [`Lowerer`] names the fields of a variant.
    pub(crate) fn note_field_signatures(
        &mut self,
        (owner, item): (&str, AstNode<'_>),
        body: AstNode<'_>,
        prefix: &str,
        scope: &Scope,
    ) {
        let params: Vec<String> = scope.generics.keys().cloned().collect();
        let indexed = type_param_names(item, self.src);
        for (field, ty) in self.field_types(body, scope, &params, Some(&indexed)) {
            self.note_signature(Some(owner), &format!("{prefix}{field}"), &ty);
        }
    }

    /// States what the type alias `owner`, declared by `item`, names.
    pub(crate) fn note_alias_signature(
        &mut self,
        (owner, item): (&str, AstNode<'_>),
        target: AstNode<'_>,
        scope: &Scope,
    ) {
        let params: Vec<String> = scope.generics.keys().cloned().collect();
        let indexed = type_param_names(item, self.src);
        let hidden = Some(Hidden {
            params: &params,
            self_ty: None,
            indexed: Some(&indexed),
            fn_indexed: None,
        });
        let ty = self.rty_type(target, scope, hidden);
        self.note_signature(Some(owner), "=", &ty);
    }

    /// The type parameters of the `impl` the method `item` is declared in, by the position
    /// each takes among the type arguments of the implementing type (`impl<K, V> Map<V, K>`
    /// -> `[V, K]`): what a receiver's type arguments stand for in the method's signature.
    fn impl_type_params(&self, item: AstNode<'_>) -> Vec<String> {
        let ks = kinds();
        let fs = field_ids();
        let Some(implementing) = item
            .parent()
            .and_then(AstNode::parent)
            .filter(|outer| outer.kind_id() == ks.impl_item)
        else {
            return Vec::new();
        };
        let declared = type_param_names(implementing, self.src);
        let mut self_ty = implementing.child_by_field_id(fs.type_kw);
        while let Some(reference) = self_ty.filter(|ty| ty.kind_id() == ks.reference_type) {
            self_ty = reference.child_by_field_id(fs.type_kw);
        }
        self_ty
            .filter(|ty| ty.kind_id() == ks.generic_type)
            .and_then(|ty| ty.child_by_field_id(fs.type_arguments))
            .into_iter()
            .flat_map(AstNode::named_children)
            .filter(|arg| arg.kind_id() != ks.lifetime && arg.kind_id() != ks.type_binding)
            .map(|arg| {
                let text = arg.text(self.src);
                if declared.iter().any(|param| param == text) {
                    text.to_owned()
                } else {
                    String::new()
                }
            })
            .collect()
    }

    /// States what the function item `item`, lowered as callable `callable_idx`, returns.
    /// `Self` in a method's signature is left for the use to say ([`defer::SELF_LEAF`]):
    /// the receiver's type, which for a trait's method is not the trait.
    #[expect(
        clippy::too_many_lines,
        reason = "emits return, receiver, closure-param, and generic parameter signatures together"
    )]
    pub(crate) fn note_fn_signature(
        &mut self,
        item: AstNode<'_>,
        scope: &Scope,
        callable_idx: usize,
    ) {
        let Some(callable) = self.hir.callables.get(callable_idx) else {
            return;
        };
        let owner = callable.owner_type.clone();
        let member = format!("{}()", callable.name);
        let params: Vec<String> = scope.generics.keys().cloned().collect();
        let self_ty = owner.is_some().then(|| {
            RTy::Ws(Box::new(WsTy {
                ty: Ty {
                    text: defer::SELF_LEAF.to_owned(),
                    ..Ty::default()
                },
                local: None,
                view: RTy::Unknown,
                scope: None,
                args: Vec::new(),
            }))
        });
        let indexed = self.impl_type_params(item);
        let stated = Some(indexed.as_slice());
        let fn_params = type_param_names(item, self.src);
        let fn_indexed = (!fn_params.is_empty()).then_some(fn_params.as_slice());
        if let Some(ret) =
            self.fn_signature(item, scope, &params, self_ty.as_ref(), stated, fn_indexed)
        {
            self.note_signature(owner.as_deref(), &member, &ret);
        }
        // What the function passes to each closure it takes: `name()<i>` for the closure at
        // position `i` of its non-receiver parameters, `name()p<i>` for the parameter's own
        // type when generic, and `name()self` when it has a receiver.
        let ks = kinds();
        let fs = field_ids();
        let mut hidden_names = fn_params.clone();
        hidden_names.extend(params);
        let hidden = Some(Hidden {
            params: &hidden_names,
            self_ty: self_ty.as_ref(),
            indexed: stated,
            fn_indexed,
        });
        let declared: Vec<AstNode<'_>> = item
            .child_by_field_id(fs.parameters)
            .into_iter()
            .flat_map(AstNode::named_children)
            .collect();
        let mut position = 0_usize;
        for param in declared {
            let kind = param.kind_id();
            let is_receiver = kind == ks.self_parameter
                || param
                    .child_by_field_id(fs.pattern)
                    .is_some_and(|pat| pat.kind_id() == ks.self_kw);
            if is_receiver {
                self.note_signature(owner.as_deref(), &format!("{member}self"), &RTy::Unit);
                continue;
            }
            if kind != ks.parameter {
                continue;
            }
            if let Some(ty_node) = param.child_by_field_id(fs.type_kw) {
                if let Some(fn_type) = callable_type(ty_node, item, self.src) {
                    let spelled: Vec<AstNode<'_>> = fn_type
                        .child_by_field_id(fs.parameters)
                        .into_iter()
                        .flat_map(AstNode::named_children)
                        .collect();
                    let mut given = Vec::new();
                    for ty in spelled {
                        let sub = if ty.kind_id() == ks.parameter {
                            ty.child_by_field_id(fs.type_kw).unwrap_or(ty)
                        } else {
                            ty
                        };
                        given.push(self.rty_type(sub, scope, hidden));
                    }
                    self.note_signature(
                        owner.as_deref(),
                        &format!("{member}{position}"),
                        &RTy::Tuple(given),
                    );
                    if fn_indexed.is_some() || !indexed.is_empty() {
                        let fn_ret = fn_type
                            .child_by_field_id(fs.return_type)
                            .map_or(RTy::Unit, |ret| self.rty_type(ret, scope, hidden));
                        self.note_signature(
                            owner.as_deref(),
                            &format!("{member}p{position}"),
                            &RTy::Func(Box::new(fn_ret)),
                        );
                    }
                } else if fn_indexed.is_some() || !indexed.is_empty() {
                    let param_ty = self.rty_type(ty_node, scope, hidden);
                    if !param_ty.is_unknown() {
                        self.note_signature(
                            owner.as_deref(),
                            &format!("{member}p{position}"),
                            &param_ty,
                        );
                    }
                } else {
                    // Non-generic non-callable parameter needs no pattern signature.
                }
            }
            position = position.saturating_add(1);
        }
    }
}

/// The first `function_type` at or under `node`, at most `depth` levels down.
fn function_type_under(node: AstNode<'_>, depth: u8) -> Option<AstNode<'_>> {
    if node.kind_id() == kinds().function_type {
        return Some(node);
    }
    let below = depth.checked_sub(1)?;
    node.named_children()
        .find_map(|child| function_type_under(child, below))
}

/// The callable type the parameter type `ty` of the function item `item` spells: written in
/// place (`impl Fn(A)`, `&mut dyn FnMut(A)`, `fn(A)`), or as the bound of the type
/// parameter it names (`F: Fn(A)`, in the parameter list or the `where` clause).
fn callable_type<'tree>(
    ty: AstNode<'tree>,
    item: AstNode<'tree>,
    src: &str,
) -> Option<AstNode<'tree>> {
    if let Some(found) = function_type_under(ty, 4) {
        return Some(found);
    }
    let name = ty
        .text(src)
        .trim_start_matches('&')
        .trim_start_matches("mut ")
        .trim();
    if name.is_empty() || !name.chars().all(|ch| ch.is_alphanumeric() || ch == '_') {
        return None;
    }
    let ks = kinds();
    for clause in item.named_children() {
        let kind = clause.kind_id();
        if kind != ks.type_parameters && kind != ks.where_clause {
            continue;
        }
        for bound in clause.named_children() {
            // A parameter or a predicate names the type it bounds first.
            if bound
                .named_child(0)
                .is_some_and(|left| left.text(src) == name)
                && let Some(found) = function_type_under(bound, 4)
            {
                return Some(found);
            }
        }
    }
    None
}

/// Per-body inference state.
#[derive(Debug)]
pub(super) struct State {
    /// Types of expressions typed so far.
    types: BTreeMap<NodeKey, RTy>,
    /// Synthetic locals bound to typed receiver expressions.
    temps: BTreeMap<NodeKey, String>,
    /// Synthetic locals bound to typed variables, by binding site and name.
    var_temps: BTreeMap<(NodeKey, String), String>,
    /// Current depth of nested [`BodyWalker::type_of`] calls.
    depth: u8,
    /// In the walk of a re-parsed macro body: the variables of the invoking body.
    outer: BTreeMap<String, Found>,
    /// The variables the macro invocation about to be re-parsed mentions.
    pending: BTreeMap<String, Found>,
    /// Types unsuffixed integer literals take from the uses of the variables they are
    /// bound to, by binding site and name.
    literal_uses: BTreeMap<(NodeKey, String), RTy>,
}

impl State {
    /// An empty state.
    pub(super) const fn new() -> Self {
        Self {
            types: BTreeMap::new(),
            temps: BTreeMap::new(),
            var_temps: BTreeMap::new(),
            depth: 0,
            outer: BTreeMap::new(),
            pending: BTreeMap::new(),
            literal_uses: BTreeMap::new(),
        }
    }

    /// The state for the walk of the macro body noted last (see
    /// [`BodyWalker::note_macro_env`]).
    pub(super) fn for_macro_body(&mut self) -> Self {
        let mut nested = Self::new();
        nested.outer = mem::take(&mut self.pending);
        if nested.outer.is_empty() {
            nested.outer.clone_from(&self.outer);
        }
        nested
    }
}

/// What a name in an expression refers to.
#[derive(Debug, Clone)]
struct Found {
    /// Its type.
    ty: RTy,
    /// Whether its binding spells the type (`x: T`), so the chain model has it by name.
    typed: bool,
    /// The node that binds it.
    site: NodeKey,
}

/// Whether the pattern `pat` binds (or at least mentions) `name`.
fn binds(pat: AstNode<'_>, name: &str, src: &str) -> bool {
    let kind = pat.kind_id();
    if kind == kinds().identifier || kind == extra().shorthand_field {
        return pat.text(src) == name;
    }
    pat.named_children().any(|child| binds(child, name, src))
}

/// The named sub-patterns of the tuple-like pattern `pat`, each with its element position:
/// a `_` wildcard is an unnamed node, and still an element.
fn positioned<'tree>(pat: AstNode<'tree>, src: &str) -> Vec<(usize, AstNode<'tree>)> {
    let mut out = Vec::new();
    let mut position = 0_usize;
    let mut cursor = pat.walk();
    if cursor.goto_first_child() {
        loop {
            let raw = cursor.node();
            let child = AstNode::new(raw);
            if raw.is_named() {
                out.push((position, child));
                position = position.saturating_add(1);
            } else if child.text(src) == "_" {
                position = position.saturating_add(1);
            } else {
                // Punctuation.
            }
            if !cursor.goto_next_sibling() {
                break;
            }
        }
    }
    out
}

/// The source text from byte `start` up to byte `end`.
fn text_between(src: &str, start: u32, end: u32) -> &str {
    let from = usize::try_from(start).unwrap_or(usize::MAX);
    let to = usize::try_from(end).unwrap_or(usize::MAX);
    src.get(from..to).unwrap_or("")
}

/// Whether `pat` is a plain variable (`x`, `mut x`), which the chain model binds by name.
fn is_plain_binding(pat: AstNode<'_>) -> bool {
    let ks = kinds();
    let kind = pat.kind_id();
    kind == ks.identifier
        || (kind == ks.mut_pattern
            && pat
                .named_children()
                .last()
                .is_some_and(|inner| inner.kind_id() == ks.identifier))
}

/// Whether `inner` lies within `outer`.
fn within(inner: AstNode<'_>, outer: AstNode<'_>) -> bool {
    inner.start_byte() >= outer.start_byte() && inner.end_byte() <= outer.end_byte()
}

/// The callee of a call with its turbofish split off.
fn split_turbofish(func: AstNode<'_>) -> (AstNode<'_>, Option<AstNode<'_>>) {
    if func.kind_id() == kinds().generic_function {
        let fs = field_ids();
        (
            func.child_by_field_id(fs.function).unwrap_or(func),
            func.child_by_field_id(fs.type_arguments),
        )
    } else {
        (func, None)
    }
}

impl BodyWalker<'_, '_, '_, '_> {
    /// The receiver chain of `node` when its full type is inferred: a synthetic local
    /// declared with that type. `None` leaves the expression to the chain model.
    pub(super) fn inferred_chain(&mut self, node: AstNode<'_>) -> Option<Chain> {
        #[cfg(test)]
        if CHAIN_MODEL_ONLY.get() {
            return None;
        }
        let ks = kinds();
        let kind = node.kind_id();
        // A tuple written in place is named element by element by the chain model.
        if kind == ks.self_kw
            || ks.is_literal(kind)
            || kind == ks.macro_invocation
            || kind == ks.tuple_expression
        {
            return None;
        }
        if kind == ks.identifier {
            let found = self.lookup(node)?;
            if found.typed || !found.ty.is_full() {
                return None;
            }
            // A variable the chain model already types (bound from a value this engine
            // typed, or from a declared place) keeps its own name.
            let span = self.span_of(node);
            let bound_name = super::local_binding_name(node.text(self.src));
            if self
                .resolve_local_chain_type(&bound_name, span, 0)
                .is_some()
            {
                return None;
            }
            let var_key = (found.site, node.text(self.src).to_owned());
            if let Some(temp) = self.infer.var_temps.get(&var_key) {
                return Some(Chain::value(temp.clone()));
            }
            let temp = self.bind_inferred(&found.ty)?;
            drop(self.infer.var_temps.insert(var_key, temp.clone()));
            return Some(Chain::value(temp));
        }
        if self.is_declared_place(node) {
            return None;
        }
        let node_key = key(node);
        if let Some(temp) = self.infer.temps.get(&node_key) {
            return Some(Chain::value(temp.clone()));
        }
        let mut ty = self.type_of(node);
        let called = self.called_method(node).map(str::to_owned);
        // A range of integers whose type nothing decides (`(0..16).rev()`) is an iterator
        // all the same.
        let is_range =
            matches!(ty.head(), Some("Range" | "RangeInclusive")) && !matches!(ty, RTy::Ws(_));
        if is_range && !ty.is_full() && called.is_some() {
            let own = called.as_deref().is_some_and(|method| {
                matches!(
                    method,
                    "contains" | "is_empty" | "start_bound" | "end_bound"
                )
            });
            let whole = if own { ty } else { RTy::iter(RTy::Unknown) };
            let temp = self.bind_inferred(&whole)?;
            drop(self.infer.temps.insert(node_key, temp.clone()));
            return Some(Chain::value(temp));
        }
        if !ty.is_full() {
            return None;
        }
        // A range is its own iterator: an adapter called on it is `Iterator`'s, and only a
        // method of the range itself (`contains`) is the range's. A range bound to a name
        // stays the range it is.
        if matches!(ty.head(), Some("Range" | "RangeInclusive"))
            && called.as_deref().is_some_and(|method| {
                !matches!(
                    method,
                    "contains" | "is_empty" | "start_bound" | "end_bound"
                )
            })
        {
            ty = RTy::iter(ty.arg(0));
        }
        // `Cow<T>` is seen through to `T` whose methods are called on it; its own methods
        // (`into_owned`, `to_mut`, `is_borrowed`, `is_owned`, `as_ref`) are `Cow`'s.
        let own_cow =
            ty.head() == Some("Cow") && called.as_deref().is_some_and(defer::is_cow_method);
        let temp = if own_cow {
            let lowered = Ty {
                text: self.low.external_type_text(&["std".to_owned()], "Cow"),
                elem: self.low.rty_to_ty(&ty.arg(0)).map(Box::new),
                ..Ty::default()
            };
            self.bind_lowered(&lowered)
        } else {
            self.bind_inferred(&ty)?
        };
        drop(self.infer.temps.insert(node_key, temp.clone()));
        Some(Chain::value(temp))
    }

    /// Leaves the type of `value`, the receiver of the method call recorded at `call`, to
    /// the whole workspace when this file types it only as far as another file's
    /// declarations ([`crate::defer`]): the core asks for it when the receiver chain has
    /// no type by itself.
    pub(super) fn note_receiver_type(&mut self, value: AstNode<'_>, call: Span) {
        if !self.defers() {
            return;
        }
        // A type known in full without another file's help is the chain's own to name
        // (`inferred_chain`); one known only by its head still says whose method is called.
        let ty = self.type_of(value);
        if !ty.names_receiver() || (ty.is_full() && !ty.has_later()) {
            return;
        }
        let text = defer::Writer::expr(&ty);
        let site = (call.start_byte, call.end_byte);
        let name = receiver_type_binding(call);
        if let Some((idx, written)) = self.low.receiver_types.get(&site)
            && let Some(binding) = self.low.hir.bindings.get_mut(*idx)
            && binding.name == name
        {
            // Two receivers at one place (a macro body walked twice): neither is known.
            if *written != text {
                binding.source = BindingSource::ExplicitType {
                    type_name: "?".to_owned(),
                };
            }
            return;
        }
        let idx = self.low.hir.bindings.len();
        drop(self.low.receiver_types.insert(site, (idx, text.clone())));
        let body = self.body_span;
        let at = Span::new(
            body.start_line,
            body.start_line,
            body.start_byte,
            body.start_byte,
        );
        self.low.push_binding(Binding::new(
            name,
            BindingSource::ExplicitType { type_name: text },
            Some(self.callable_idx),
            body,
            at,
        ));
    }

    /// The method called on the value of `node`, when `node` is a method call's receiver.
    fn called_method(&self, node: AstNode<'_>) -> Option<&str> {
        let ks = kinds();
        let fs = field_ids();
        let mut value = node;
        let mut parent = value.parent()?;
        while parent.kind_id() == ks.parenthesized_expression {
            value = parent;
            parent = value.parent()?;
        }
        if parent.kind_id() != ks.field_expression
            || parent
                .child_by_field_id(fs.value)
                .is_none_or(|recv| key(recv) != key(value))
        {
            return None;
        }
        let call = parent.parent()?;
        (call.kind_id() == ks.call_expression || call.kind_id() == ks.generic_function)
            .then(|| parent.child_by_field_id(fs.field))
            .flatten()
            .map(|field| field.text(self.src))
    }

    /// Declares a synthetic local of type `ty`.
    fn bind_inferred(&mut self, ty: &RTy) -> Option<String> {
        let lowered = self.low.rty_to_ty(ty)?;
        if lowered.text.is_empty() {
            return None;
        }
        Some(self.bind_lowered(&lowered))
    }

    /// Declares a synthetic local of the lowered type `lowered`.
    fn bind_lowered(&mut self, lowered: &Ty) -> String {
        let temp = self.temp_name();
        // Declared where the body starts: the name is unique, and a use reached before the
        // expression in walk order (a re-parsed macro, a hoisted block) still sees it.
        let body = self.body_span;
        let span = Span::new(
            body.start_line,
            body.start_line,
            body.start_byte,
            body.start_byte,
        );
        self.low
            .push_typed_binding(&temp, lowered, self.callable_idx, body, span);
        temp
    }

    /// Whether `node` is `self`, a variable whose binding spells its type, or a field path
    /// from one: the chain model names those as written.
    fn is_declared_place(&mut self, node: AstNode<'_>) -> bool {
        let ks = kinds();
        let kind = node.kind_id();
        if kind == ks.self_kw {
            true
        } else if kind == ks.identifier {
            self.lookup(node).is_none_or(|found| found.typed)
        } else if kind == ks.field_expression {
            node.child_by_field_id(field_ids().value)
                .is_some_and(|value| self.is_declared_place(value))
        } else {
            false
        }
    }

    /// The type of the expression `node`.
    pub(super) fn type_of(&mut self, node: AstNode<'_>) -> RTy {
        let node_key = key(node);
        if let Some(found) = self.infer.types.get(&node_key) {
            return found.clone();
        }
        if self.infer.depth >= 40 {
            return RTy::Unknown;
        }
        // A type that depends on itself is not known.
        drop(self.infer.types.insert(node_key, RTy::Unknown));
        self.infer.depth = self.infer.depth.saturating_add(1);
        let ty = self.type_of_uncached(node);
        self.infer.depth = self.infer.depth.saturating_sub(1);
        drop(self.infer.types.insert(node_key, ty.clone()));
        ty
    }

    /// [`Self::type_of`] without the memo.
    #[expect(
        clippy::too_many_lines,
        clippy::cognitive_complexity,
        reason = "flat dispatch over Rust expression forms"
    )]
    fn type_of_uncached(&mut self, node: AstNode<'_>) -> RTy {
        let ks = kinds();
        let fs = field_ids();
        let ex = extra();
        let kind = node.kind_id();
        let first = node.named_child(0);
        if kind == ks.identifier {
            if let Some(found) = self.lookup(node) {
                return found.ty;
            }
            let name = node.text(self.src);
            if name == "None" {
                return RTy::opt(RTy::Unknown);
            }
            if let Some(qualified) = self.block_type_at(name, self.span_of(node)) {
                return RTy::Ws(Box::new(WsTy {
                    ty: Ty {
                        text: qualified.clone(),
                        ..Ty::default()
                    },
                    local: Some(qualified),
                    view: RTy::Unknown,
                    scope: None,
                    args: Vec::new(),
                }));
            }
            if !self.low.in_inline_mod
                && !self.is_shadowed_type(name)
                && self.low.decls.types.contains(name)
            {
                return self.spelled_type(node);
            }
            RTy::Unknown
        } else if kind == ks.self_kw {
            self.self_type()
        } else if kind == ks.string_literal || kind == ks.raw_string_literal {
            let text = node.text(self.src);
            if text.starts_with('b') {
                // A byte string: `&[u8; N]`, with the methods of a slice.
                RTy::slice(RTy::prim("u8"))
            } else if text.starts_with('c') {
                RTy::Unknown
            } else {
                RTy::prim("str")
            }
        } else if kind == ks.char_literal {
            RTy::prim("char")
        } else if kind == ks.boolean_literal {
            RTy::prim("bool")
        } else if kind == ks.integer_literal || kind == ks.float_literal {
            let text = node.text(self.src);
            [
                "usize", "isize", "u128", "i128", "u16", "u32", "u64", "i16", "i32", "i64", "u8",
                "i8", "f32", "f64",
            ]
            .into_iter()
            .find(|suffix| text.ends_with(suffix))
            .and_then(std_sigs::primitive)
            .map_or(RTy::Unknown, RTy::prim)
        } else if kind == ks.parenthesized_expression
            || kind == ks.unsafe_block
            || kind == ex.async_block
            || kind == ex.const_block
        {
            first.map_or(RTy::Unknown, |inner| self.type_of(inner))
        } else if kind == ks.reference_expression {
            node.child_by_field_id(fs.value)
                .map_or(RTy::Unknown, |inner| self.type_of(inner))
        } else if kind == ks.block {
            block_tail_expr(node, self.src).map_or(RTy::Unit, |tail| self.type_of(tail))
        } else if kind == ks.try_expression {
            let inner = first.map_or(RTy::Unknown, |operand| self.type_of(operand));
            if matches!(inner, RTy::Later(_)) {
                self.later(Op::Try(inner))
            } else if matches!(inner.head(), Some("Option" | "Result")) {
                inner.arg(0)
            } else {
                RTy::Unknown
            }
        } else if kind == ks.await_expression {
            let inner = first.map_or(RTy::Unknown, |operand| self.type_of(operand));
            if matches!(inner, RTy::Later(_)) {
                self.later(Op::Await(inner))
            } else if inner.head() == Some("Future") {
                inner.arg(0)
            } else {
                RTy::Unknown
            }
        } else if kind == ks.type_cast_expression {
            node.child_by_field_id(fs.type_kw)
                .map_or(RTy::Unknown, |ty| self.spelled_type(ty))
        } else if kind == ks.field_expression {
            self.field_type(node)
        } else if kind == ks.call_expression {
            self.call_type(node)
        } else if kind == ks.index_expression {
            self.index_type(node)
        } else if kind == ks.binary_expression {
            self.binary_type(node)
        } else if kind == ks.unary_expression {
            let inner = first.map_or(RTy::Unknown, |operand| self.type_of(operand));
            if node.text(self.src).starts_with('*') {
                if matches!(inner, RTy::Later(_)) {
                    self.later(Op::Deref(inner))
                } else if inner.head() == Some("pointer") && matches!(inner, RTy::Std(..)) {
                    inner.arg(0)
                } else {
                    std_sigs::deref_target(&inner).unwrap_or(inner)
                }
            } else if matches!(&inner, RTy::Std(name, _) if std_sigs::primitive(name).is_some()) {
                inner
            } else {
                RTy::Unknown
            }
        } else if kind == ks.if_expression {
            let then = node
                .child_by_field_id(fs.consequence)
                .map_or(RTy::Unknown, |block| self.type_of(block));
            if matches!(then, RTy::Unknown | RTy::Never) {
                node.child_by_field_id(fs.alternative)
                    .and_then(|clause| clause.named_child(0))
                    .map_or(then, |other| self.type_of(other))
            } else {
                then
            }
        } else if kind == ks.match_expression {
            let arms: Vec<AstNode<'_>> = node
                .child_by_field_id(fs.body)
                .into_iter()
                .flat_map(AstNode::named_children)
                .filter(|arm| arm.kind_id() == ks.match_arm)
                .filter_map(|arm| arm.child_by_field_id(fs.value))
                .collect();
            for value in arms {
                let ty = self.type_of(value);
                if !matches!(ty, RTy::Unknown | RTy::Never) {
                    return ty;
                }
            }
            RTy::Unknown
        } else if kind == ex.return_expression
            || kind == ex.break_expression
            || kind == ex.continue_expression
        {
            RTy::Never
        } else if kind == ks.struct_expression {
            node.child_by_field_id(fs.name)
                .map_or(RTy::Unknown, |name| self.spelled_type(name))
        } else if kind == ks.tuple_expression {
            RTy::Tuple(
                node.named_children()
                    .map(|elem| self.type_of(elem))
                    .collect(),
            )
        } else if kind == ex.unit_expression
            || kind == ks.assignment_expression
            || kind == ks.compound_assignment_expr
        {
            RTy::Unit
        } else if kind == ks.array_expression {
            RTy::slice(first.map_or(RTy::Unknown, |elem| self.type_of(elem)))
        } else if kind == ks.range_expression {
            // Both bounds have one type: an unsuffixed literal bound takes the other's.
            let bounds: Vec<AstNode<'_>> = node.named_children().collect();
            let mut bound_ty = RTy::Unknown;
            for bound in bounds {
                bound_ty = self.type_of(bound);
                if !bound_ty.is_unknown() {
                    break;
                }
            }
            let inclusive =
                node.named_child(0)
                    .zip(node.named_child(1))
                    .is_some_and(|(low, high)| {
                        text_between(self.src, low.end_byte(), high.start_byte()).contains("..=")
                    });
            let head = if inclusive { "RangeInclusive" } else { "Range" };
            RTy::std(head, vec![bound_ty])
        } else if kind == ks.closure_expression {
            RTy::Func(Box::new(self.callable_ret(node, &[])))
        } else if kind == ks.scoped_identifier {
            self.path_value_type(node)
        } else if kind == ks.macro_invocation {
            self.macro_type(node)
        } else {
            RTy::Unknown
        }
    }

    /// The type of `self` in the walked body.
    fn self_type(&self) -> RTy {
        let Some(text) = self
            .scope
            .self_value
            .as_deref()
            .or(self.scope.self_text.as_deref())
        else {
            return RTy::Unknown;
        };
        let local = self
            .scope
            .owner
            .as_deref()
            .filter(|owner| {
                !self.low.in_inline_mod
                    && (self.low.decls.types.contains(*owner)
                        || self.low.block_items.contains(*owner))
            })
            .map(str::to_owned);
        RTy::Ws(Box::new(WsTy {
            ty: Ty {
                text: text.to_owned(),
                ..Ty::default()
            },
            local,
            view: RTy::Unknown,
            scope: None,
            args: Vec::new(),
        }))
    }

    /// Whether the walked body may leave a type to the whole workspace: not when its byte
    /// offsets are scaled approximations of the file's (a rewritten macro body), which no
    /// longer name one call site.
    fn defers(&self) -> bool {
        #[cfg(test)]
        if CHAIN_MODEL_ONLY.get() {
            return false;
        }
        self.remap.is_none_or(|remap| remap.synth_len == 0)
    }

    /// The type the workspace finishes by performing `op`.
    fn later(&self, op: Op) -> RTy {
        if self.defers() {
            RTy::Later(Arc::new(op))
        } else {
            RTy::Unknown
        }
    }

    /// Whether a member of a value of type `ty` is the whole workspace's to look up: `ty` is
    /// itself left to it, or is a non-std type this file does not declare (through smart
    /// pointers).
    fn is_remote(ty: &RTy) -> bool {
        let mut current = ty.clone();
        for _ in 0_u8..4_u8 {
            match &current {
                RTy::Later(_) => return true,
                RTy::Ws(ws) => {
                    return ws.local.is_none() && ws.view.is_unknown() && !ws.ty.text.contains('#');
                }
                RTy::Unknown
                | RTy::Never
                | RTy::Unit
                | RTy::Std(..)
                | RTy::Tuple(_)
                | RTy::Func(_) => {}
            }
            match std_sigs::deref_target(&current) {
                Some(next) => current = next,
                None => break,
            }
        }
        false
    }

    /// Whether a method of a value of type `ty` is one the workspace declares: `ty` is a
    /// non-std type, through smart pointers.
    fn is_named(ty: &RTy) -> bool {
        let mut current = ty.clone();
        for _ in 0_u8..4_u8 {
            if let RTy::Ws(ws) = &current {
                return ws.view.is_unknown() && !ws.ty.text.contains('#');
            }
            match std_sigs::deref_target(&current) {
                Some(next) => current = next,
                None => break,
            }
        }
        false
    }

    /// The byte range of `node` in the file, as a call site recorded for it carries it.
    fn site(&self, node: AstNode<'_>) -> (u32, u32) {
        let span = self.span_of(node);
        (span.start_byte, span.end_byte)
    }

    /// The method call `call` of `name` on a receiver of type `recv`, with its arguments
    /// typed, for the workspace to finish. `skip_closures` leaves closure arguments untyped
    /// (their parameters are what is being asked).
    fn invoke(
        &mut self,
        call: AstNode<'_>,
        recv: RTy,
        name: &str,
        args: Option<AstNode<'_>>,
        turbofish: Option<AstNode<'_>>,
        skip_closures: bool,
    ) -> Invoke {
        let ks = kinds();
        let nodes: Vec<AstNode<'_>> = args
            .into_iter()
            .flat_map(AstNode::named_children)
            .filter(|arg| !ks.is_comment(arg.kind_id()))
            .collect();
        let mut typed = Vec::new();
        for arg in nodes {
            typed.push(self.deferred_arg(arg, skip_closures));
        }
        let spelled: Vec<AstNode<'_>> = turbofish
            .into_iter()
            .flat_map(AstNode::named_children)
            .filter(|arg| {
                let arg_kind = arg.kind_id();
                arg_kind != ks.lifetime && arg_kind != ks.type_binding
            })
            .collect();
        Invoke {
            recv,
            name: name.to_owned(),
            span: self.site(call),
            args: typed,
            turbofish: spelled
                .into_iter()
                .map(|ty| self.spelled_type(ty))
                .collect(),
        }
    }

    /// The argument `arg` of a call left to the workspace.
    fn deferred_arg(&mut self, arg: AstNode<'_>, skip_closures: bool) -> Arg {
        let ks = kinds();
        let kind = arg.kind_id();
        if kind == ks.closure_expression {
            return if skip_closures {
                Arg::default()
            } else {
                Arg {
                    ty: self.type_of(arg),
                    range: false,
                    func: FnRef::None,
                }
            };
        }
        // A function is named in snake case; `None`, a constant or a unit struct is a value.
        let last = arg.text(self.src).rsplit("::").next().unwrap_or("");
        let fn_like = matches!(last, "Some" | "Ok" | "Err")
            || last.starts_with(|ch: char| ch.is_lowercase() || ch == '_');
        let names_fn = fn_like
            && ((kind == ks.identifier && self.lookup(arg).is_none())
                || kind == ks.scoped_identifier);
        if names_fn {
            let func = self.fn_ref(arg);
            if !matches!(func, FnRef::None) {
                return Arg {
                    ty: RTy::Unknown,
                    range: false,
                    func,
                };
            }
            let ret = self.callable_ret(arg, &[]);
            if !ret.is_unknown() {
                return Arg {
                    ty: RTy::Func(Box::new(ret)),
                    range: false,
                    func: FnRef::None,
                };
            }
        }
        Arg {
            ty: self.type_of(arg),
            range: kind == ks.range_expression,
            func: FnRef::None,
        }
    }

    /// The std function the path `arg` names, whose result depends on what it is given.
    fn fn_ref(&self, arg: AstNode<'_>) -> FnRef {
        if arg.kind_id() == kinds().identifier {
            return match arg.text(self.src) {
                "Some" => FnRef::Wrap("Some"),
                "Ok" => FnRef::Wrap("Ok"),
                "Err" => FnRef::Wrap("Err"),
                _ => FnRef::None,
            };
        }
        let segments = path_segments(arg, self.src);
        let [owner, name] = segments.as_slice() else {
            return FnRef::None;
        };
        if matches!(
            (owner.as_str(), name.as_str()),
            ("ToString", "to_string") | ("ToOwned", "to_owned") | ("Clone", "clone")
        ) {
            return FnRef::ValueMethod(name.clone());
        }
        std_sigs::primitive(owner)
            .or_else(|| self.low.std_head(&[], owner))
            .map_or(FnRef::None, |head| FnRef::StdAssoc(head, name.clone()))
    }

    /// The file-level type a value of type `ty` is an instance of, through smart pointers.
    fn local_type(ty: &RTy) -> Option<String> {
        let mut current = ty.clone();
        for _ in 0_u8..4_u8 {
            if let RTy::Ws(ws) = &current {
                return ws.local.clone();
            }
            current = std_sigs::deref_target(&current)?;
        }
        None
    }

    /// The type of the field access `node` (`value.field`, `value.0`).
    fn field_type(&mut self, node: AstNode<'_>) -> RTy {
        let fs = field_ids();
        let (Some(value), Some(field)) = (
            node.child_by_field_id(fs.value),
            node.child_by_field_id(fs.field),
        ) else {
            return RTy::Unknown;
        };
        let mut base = self.type_of(value);
        let name = field.text(self.src);
        for _ in 0_u8..4_u8 {
            if let (RTy::Tuple(_), Ok(idx)) = (&base, name.parse::<usize>()) {
                return base.arg(idx);
            }
            let public = std_sigs::field(&base, name);
            if !public.is_unknown() && !matches!(base, RTy::Ws(_)) {
                return public;
            }
            if matches!(base, RTy::Later(_)) {
                return self.later(Op::Field(base, name.to_owned()));
            }
            if let RTy::Ws(ws) = &base {
                if Self::is_remote(&base) {
                    return self.later(Op::Field(base, name.to_owned()));
                }
                return ws
                    .local
                    .as_ref()
                    .and_then(|owner| {
                        self.low
                            .block_decls
                            .get(&(owner.clone(), name.to_owned()))
                            .and_then(|opt| opt.as_ref())
                            .or_else(|| {
                                self.low.decls.fields.get(&(owner.clone(), name.to_owned()))
                            })
                    })
                    .cloned()
                    .unwrap_or_default();
            }
            match std_sigs::deref_target(&base) {
                Some(next) => base = next,
                None => break,
            }
        }
        RTy::Unknown
    }

    /// The type of `base[index]`.
    fn index_type(&mut self, node: AstNode<'_>) -> RTy {
        let (Some(base_node), Some(index)) = (node.named_child(0), node.named_child(1)) else {
            return RTy::Unknown;
        };
        let mut base = self.type_of(base_node);
        let by_range = index.kind_id() == kinds().range_expression;
        for _ in 0_u8..4_u8 {
            if matches!(base, RTy::Later(_)) {
                return self.later(Op::Index(base, by_range));
            }
            match base.head() {
                Some("Vec" | "slice") if by_range => return RTy::slice(base.arg(0)),
                Some("String" | "str") if by_range => return RTy::prim("str"),
                Some("Vec" | "VecDeque" | "slice") => return base.arg(0),
                Some("HashMap" | "BTreeMap") => return base.arg(1),
                _ => {}
            }
            match std_sigs::deref_target(&base) {
                Some(next) => base = next,
                None => break,
            }
        }
        RTy::Unknown
    }

    /// The type of a binary expression: `bool` for comparisons and logic, the operand type
    /// for arithmetic on primitives.
    fn binary_type(&mut self, node: AstNode<'_>) -> RTy {
        let fs = field_ids();
        let (Some(left), Some(right)) = (
            node.child_by_field_id(fs.left),
            node.child_by_field_id(fs.right),
        ) else {
            return RTy::Unknown;
        };
        let operator = text_between(self.src, left.end_byte(), right.start_byte()).trim();
        if matches!(
            operator,
            "==" | "!=" | "<" | ">" | "<=" | ">=" | "&&" | "||"
        ) {
            return RTy::prim("bool");
        }
        let is_numeric = |ty: &RTy| matches!(ty, RTy::Std(name, _) if std_sigs::is_int(name) || matches!(*name, "f32" | "f64"));
        let lhs = self.type_of(left);
        if is_numeric(&lhs) || (operator == "+" && lhs.head() == Some("String")) {
            return lhs;
        }
        if matches!(lhs, RTy::Later(_)) {
            return self.later(Op::Number(lhs));
        }
        if lhs.is_unknown() && !matches!(operator, "<<" | ">>") {
            let rhs = self.type_of(right);
            if is_numeric(&rhs)
                && (kinds().is_literal(left.kind_id())
                    || matches!(operator, "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^"))
            {
                return rhs;
            }
        }
        RTy::Unknown
    }

    /// The type a std macro invocation yields.
    fn macro_type(&self, node: AstNode<'_>) -> RTy {
        let name = node
            .child_by_field_id(field_ids().macro_kw)
            .map_or("", |name| name.text(self.src));
        match name.rsplit("::").next().unwrap_or(name) {
            "format" if !self.low.ctx.local_macros.contains("format") => RTy::prim("String"),
            "matches" | "cfg" => RTy::prim("bool"),
            "concat" | "stringify" | "include_str" | "file" | "module_path" => RTy::prim("str"),
            "line" | "column" => RTy::prim("u32"),
            "todo" | "unimplemented" | "unreachable" | "panic" => RTy::Never,
            _ => RTy::Unknown,
        }
    }

    /// The type of a path used as a value: `usize::MAX`, a unit variant of a file-level
    /// enum, a constant.
    fn path_value_type(&mut self, node: AstNode<'_>) -> RTy {
        let fs = field_ids();
        let segments = path_segments(node, self.src);
        let [owner, name] = segments.as_slice() else {
            return RTy::Unknown;
        };
        if let Some(prim) = std_sigs::primitive(owner) {
            return std_sigs::assoc_fn(prim, &[], name, &mut |_| RTy::Unknown);
        }
        let is_variant = !self.low.in_inline_mod
            && !self.is_shadowed_type(owner)
            && self
                .low
                .decls
                .variants
                .contains_key(&(owner.clone(), name.clone()));
        if is_variant && let Some(path) = node.child_by_field_id(fs.path) {
            return self.spelled_type(path);
        }
        RTy::Unknown
    }

    /// Whether a block-scoped `use` or block-local type declaration rebinds `name` in the walked body.
    fn is_shadowed_type(&self, name: &str) -> bool {
        self.local_uses.iter().any(|(alias, _, _)| alias == name)
            || self.low.resolve_block_type(name).is_some()
    }

    /// Resolves `name` to a block-local qualified type name when a `block_scopes` entry
    /// containing `span` declares it and no tighter `local_uses` shadows it.
    pub(super) fn block_type_at(&self, name: &str, span: Span) -> Option<String> {
        let (block_span, qualified) =
            self.low
                .block_scopes
                .iter()
                .rev()
                .find_map(|(scope, map)| {
                    (scope.start_byte <= span.start_byte && span.end_byte <= scope.end_byte)
                        .then(|| map.get(name).map(|qual| (*scope, qual.clone())))
                        .flatten()
                })?;
        let shadowed_by_inner_use = self.local_uses.iter().rev().any(|(alias, _, use_scope)| {
            alias == name
                && use_scope.start_byte <= span.start_byte
                && span.end_byte <= use_scope.end_byte
                && use_scope.start_byte > block_span.start_byte
        });
        (!shadowed_by_inner_use).then_some(qualified)
    }

    /// The type of the call `node`.
    fn call_type(&mut self, node: AstNode<'_>) -> RTy {
        let ks = kinds();
        let fs = field_ids();
        let Some(raw_func) = node.child_by_field_id(fs.function) else {
            return RTy::Unknown;
        };
        let args = node.child_by_field_id(fs.arguments);
        let (func, turbofish) = split_turbofish(raw_func);
        let func_kind = func.kind_id();
        if func_kind == ks.field_expression {
            let (Some(value), Some(field)) = (
                func.child_by_field_id(fs.value),
                func.child_by_field_id(fs.field),
            ) else {
                return RTy::Unknown;
            };
            let recv = self.type_of(value);
            let method = field.text(self.src).to_owned();
            if recv.has_later() {
                let call = self.invoke(node, recv, &method, args, turbofish, false);
                return self.later(Op::Method(call));
            }
            if recv.head().is_some() {
                let known =
                    std_sigs::method(&recv, &method, &mut |ask| self.answer(args, turbofish, ask));
                if !known.is_unknown() || !Self::is_named(&recv) {
                    return known;
                }
            }
            let declared = Self::local_type(&recv)
                .and_then(|owner| {
                    if self.low.block_items.contains(&owner) {
                        self.low.block_decls.get(&(owner, method.clone())).cloned()
                    } else {
                        self.low
                            .decls
                            .methods
                            .get(&(owner, method.clone()))
                            .cloned()
                    }
                })
                .flatten();
            if let Some(ret) = declared {
                return ret;
            }
            // A method of a type of another file, or one this file declares more than once
            // or not at all (a trait's): the one the call is resolved to says.
            if Self::is_named(&recv) {
                let call = self.invoke(node, recv, &method, args, turbofish, false);
                return self.later(Op::Method(call));
            }
            return RTy::Unknown;
        }
        if func_kind == ks.identifier {
            let name = func.text(self.src).to_owned();
            let first_arg = |walker: &mut Self| {
                args.and_then(|list| list.named_child(0))
                    .map_or(RTy::Unknown, |arg| walker.type_of(arg))
            };
            if let Some(found) = self.lookup(func) {
                return match found.ty {
                    RTy::Func(ret) => *ret,
                    RTy::Ws(ws) if self.low.block_items.contains(&ws.ty.text) => RTy::Ws(ws),
                    RTy::Unknown
                    | RTy::Never
                    | RTy::Unit
                    | RTy::Std(..)
                    | RTy::Ws(_)
                    | RTy::Tuple(_)
                    | RTy::Later(_) => RTy::Unknown,
                };
            }
            return match name.as_str() {
                "Some" => RTy::opt(first_arg(self)),
                "Ok" => RTy::res(first_arg(self), RTy::Unknown),
                "Err" => RTy::res(RTy::Unknown, first_arg(self)),
                _ => self.local_fn_return(func, &name, node, (args, turbofish)),
            };
        }
        if func_kind == ks.scoped_identifier {
            return self.path_call_type(node, func, args, turbofish);
        }
        match self.type_of(func) {
            RTy::Func(ret) => *ret,
            RTy::Unknown
            | RTy::Never
            | RTy::Unit
            | RTy::Std(..)
            | RTy::Ws(_)
            | RTy::Tuple(_)
            | RTy::Later(_) => RTy::Unknown,
        }
    }

    /// The type a bare call of the function or tuple struct `name` yields; `site` is the
    /// node the call site is recorded for, `call` its arguments and turbofish (none when
    /// the function is named as a value).
    fn local_fn_return<'tree>(
        &mut self,
        func: AstNode<'tree>,
        name: &str,
        site: AstNode<'tree>,
        (args, turbofish): (Option<AstNode<'tree>>, Option<AstNode<'tree>>),
    ) -> RTy {
        let remote = |walker: &mut Self| {
            let call = walker.invoke(site, RTy::Unknown, name, args, turbofish, false);
            walker.later(Op::Call(call))
        };
        if let Some(qualified) = self.block_type_at(name, self.span_of(func)) {
            return RTy::Ws(Box::new(WsTy {
                ty: Ty {
                    text: qualified.clone(),
                    ..Ty::default()
                },
                local: Some(qualified),
                view: RTy::Unknown,
                scope: None,
                args: Vec::new(),
            }));
        }
        if self.low.in_inline_mod || self.is_shadowed_type(name) {
            return remote(self);
        }
        if self.low.decls.types.contains(name) {
            return self.spelled_type(func);
        }
        let declared = self
            .low
            .ctx
            .local_fns
            .contains(name)
            .then(|| self.low.decls.fns.get(name).cloned().flatten())
            .flatten();
        // A function of another file, or one this file declares more than once (under
        // `cfg`s, in modules): the one the call is resolved to says.
        declared.unwrap_or_else(|| remote(self))
    }

    /// The type a path call (`Type::assoc(..)`, `module::function(..)`) yields.
    fn path_call_type(
        &mut self,
        site: AstNode<'_>,
        func: AstNode<'_>,
        args: Option<AstNode<'_>>,
        turbofish: Option<AstNode<'_>>,
    ) -> RTy {
        let segments = path_segments(func, self.src);
        let Some((name, parents)) = segments.split_last() else {
            return RTy::Unknown;
        };
        let Some((owner, grandparents)) = parents.split_last() else {
            return RTy::Unknown;
        };
        if grandparents.is_empty()
            && let Some(qualified) = self.block_type_at(owner, self.span_of(func))
        {
            if let Some(ret) = self
                .low
                .block_decls
                .get(&(qualified.clone(), name.clone()))
                .cloned()
                .flatten()
            {
                return ret;
            }
            let owner_ty = RTy::Ws(Box::new(WsTy {
                ty: Ty {
                    text: qualified.clone(),
                    ..Ty::default()
                },
                local: Some(qualified),
                view: RTy::Unknown,
                scope: None,
                args: Vec::new(),
            }));
            let call = self.invoke(site, owner_ty, name, args, turbofish, false);
            return self.later(Op::Call(call));
        }
        let shadowed = self.is_shadowed_type(owner);
        if !shadowed {
            let known = self.known_path_call(func, (name, owner, grandparents), args, turbofish);
            if !known.is_unknown() {
                return known;
            }
            // A function or associated function of another file, or one this file does not
            // decide alone: the one the call is resolved to says. The path before the name is
            // the type when it names one (`Index::open`), for `Self` in the signature.
            let is_std = matches!(self.low.ctx.resolve_path(parents), PathRoot::External(_))
                && self
                    .low
                    .ctx
                    .expand_external(parents)
                    .first()
                    .is_some_and(|root| is_std_root(root));
            let std_owner = grandparents.is_empty() && std_sigs::primitive(owner).is_some()
                || self.low.std_head(grandparents, owner).is_some();
            if is_std || std_owner {
                return RTy::Unknown;
            }
        }
        let names_type = owner.starts_with(|ch: char| ch.is_uppercase());
        let owner_ty = if shadowed {
            RTy::Unknown
        } else {
            match func.child_by_field_id(field_ids().path) {
                Some(path) if names_type => self.spelled_type(path),
                Some(_) | None => RTy::Unknown,
            }
        };
        let callee = self
            .low
            .mod_fn_callee(parents, name)
            .unwrap_or_else(|| name.clone());
        let call = self.invoke(site, owner_ty, &callee, args, turbofish, false);
        self.later(Op::Call(call))
    }

    /// [`Self::path_call_type`] as far as this file and the std signatures decide it.
    fn known_path_call(
        &mut self,
        func: AstNode<'_>,
        (name, owner, grandparents): (&String, &String, &[String]),
        args: Option<AstNode<'_>>,
        turbofish: Option<AstNode<'_>>,
    ) -> RTy {
        let spelled: Vec<String> = grandparents
            .iter()
            .cloned()
            .chain([owner.clone()])
            .collect();
        let parents = spelled.as_slice();
        let local_owner = if grandparents.is_empty() && owner == "Self" {
            self.scope.owner.clone()
        } else if grandparents.is_empty() {
            Some(owner.clone())
        } else {
            None
        }
        .filter(|declared| !self.low.in_inline_mod && self.low.decls.types.contains(declared));
        if let Some(declared) = local_owner {
            if let Some(ret) = self
                .low
                .decls
                .methods
                .get(&(declared.clone(), name.clone()))
            {
                return ret.clone().unwrap_or_default();
            }
            let is_variant = self
                .low
                .decls
                .variants
                .contains_key(&(declared, name.clone()));
            return match func.child_by_field_id(field_ids().path) {
                Some(path) if is_variant => self.spelled_type(path),
                Some(_) | None => RTy::Unknown,
            };
        }
        let head = if grandparents.is_empty() {
            std_sigs::primitive(owner).or_else(|| self.low.std_head(grandparents, owner))
        } else {
            self.low.std_head(grandparents, owner)
        };
        if let Some(std_type) = head {
            return std_sigs::assoc_fn(std_type, &[], name, &mut |ask| {
                self.answer(args, turbofish, ask)
            });
        }
        if matches!(self.low.ctx.resolve_path(parents), PathRoot::External(_))
            && self
                .low
                .ctx
                .expand_external(parents)
                .first()
                .is_some_and(|root| is_std_root(root))
        {
            return std_sigs::module_fn(owner, name, &mut |ask| self.answer(args, turbofish, ask));
        }
        RTy::Unknown
    }

    /// Answers what a std signature asks about the call with arguments `args`.
    fn answer(
        &mut self,
        args: Option<AstNode<'_>>,
        turbofish: Option<AstNode<'_>>,
        ask: Ask,
    ) -> RTy {
        let nth = |idx: usize| {
            args?
                .named_children()
                .filter(|arg| !kinds().is_comment(arg.kind_id()))
                .nth(idx)
        };
        match ask {
            Ask::Arg(idx) => nth(idx).map_or(RTy::Unknown, |arg| self.type_of(arg)),
            Ask::IsRange(idx) => {
                if nth(idx).is_some_and(|arg| arg.kind_id() == kinds().range_expression) {
                    RTy::Unit
                } else {
                    RTy::Unknown
                }
            }
            Ask::Turbofish(idx) => turbofish
                .and_then(|list| list.named_child(idx))
                .map_or(RTy::Unknown, |ty| self.spelled_type(ty)),
            Ask::Ret(idx, params) => {
                nth(idx).map_or(RTy::Unknown, |arg| self.callable_ret(arg, &params))
            }
        }
    }

    /// The type the callable expression `arg` (a closure, or a path naming a function)
    /// returns when called with arguments of types `params`.
    #[expect(
        clippy::too_many_lines,
        reason = "one arm per form of callable expression"
    )]
    fn callable_ret(&mut self, arg: AstNode<'_>, params: &[RTy]) -> RTy {
        let ks = kinds();
        let fs = field_ids();
        let kind = arg.kind_id();
        let first = params.first().cloned().unwrap_or_default();
        if kind == ks.closure_expression {
            if let Some(ret) = arg.child_by_field_id(fs.return_type) {
                return self.spelled_type(ret);
            }
            return match arg
                .child_by_field_id(fs.body)
                .map_or(RTy::Unknown, |body| self.type_of(body))
            {
                RTy::Never => RTy::Unknown,
                ty @ (RTy::Unknown
                | RTy::Unit
                | RTy::Std(..)
                | RTy::Ws(_)
                | RTy::Tuple(_)
                | RTy::Func(_)
                | RTy::Later(_)) => ty,
            };
        }
        if kind == ks.identifier {
            if let Some(found) = self.lookup(arg) {
                return match found.ty {
                    RTy::Func(ret) => *ret,
                    RTy::Unknown
                    | RTy::Never
                    | RTy::Unit
                    | RTy::Std(..)
                    | RTy::Ws(_)
                    | RTy::Tuple(_)
                    | RTy::Later(_) => RTy::Unknown,
                };
            }
            let name = arg.text(self.src).to_owned();
            return match name.as_str() {
                "Some" => RTy::opt(first),
                "Ok" => RTy::res(first, RTy::Unknown),
                "Err" => RTy::res(RTy::Unknown, first),
                _ if self.low.in_inline_mod
                    || self.is_shadowed_type(&name)
                    || !(self.low.ctx.local_fns.contains(&name)
                        || self.low.decls.types.contains(&name)) =>
                {
                    if name.starts_with(|ch: char| ch.is_lowercase() || ch == '_') {
                        self.later(Op::Call(Invoke {
                            recv: RTy::Unknown,
                            name,
                            span: self.site(arg),
                            args: Vec::new(),
                            turbofish: Vec::new(),
                        }))
                    } else {
                        RTy::Unknown
                    }
                }
                _ => match self.local_fn_return(arg, &name, arg, (None, None)) {
                    RTy::Later(_) => RTy::Unknown,
                    known @ (RTy::Unknown
                    | RTy::Never
                    | RTy::Unit
                    | RTy::Std(..)
                    | RTy::Ws(_)
                    | RTy::Tuple(_)
                    | RTy::Func(_)) => known,
                },
            };
        }
        if kind != ks.scoped_identifier {
            return RTy::Unknown;
        }
        let segments = path_segments(arg, self.src);
        // The function a path names as a value is recorded as a reference at the path: what
        // it is resolved to says what it returns.
        let referenced = |walker: &Self, name: &str| {
            if name.starts_with(|ch: char| ch.is_lowercase() || ch == '_') {
                walker.later(Op::Call(Invoke {
                    recv: RTy::Unknown,
                    name: name.to_owned(),
                    span: walker.site(arg),
                    args: Vec::new(),
                    turbofish: Vec::new(),
                }))
            } else {
                RTy::Unknown
            }
        };
        let [owner, name] = segments.as_slice() else {
            let is_std = segments.first().is_some_and(|root| is_std_root(root));
            return match segments.last() {
                Some(name) if segments.len() > 2 && !is_std => referenced(self, name),
                Some(_) | None => RTy::Unknown,
            };
        };
        match (owner.as_str(), name.as_str()) {
            ("ToString", "to_string") | ("ToOwned", "to_owned") | ("Clone", "clone") => {
                return if first.head().is_some() {
                    std_sigs::method(&first, name, &mut |_| RTy::Unknown)
                } else {
                    RTy::Unknown
                };
            }
            _ => {}
        }
        let head = std_sigs::primitive(owner).or_else(|| self.low.std_head(&[], owner));
        if let Some(std_type) = head {
            // `String::as_str`, `str::trim`: a method of the value passed in.
            let derefs_to = matches!(
                (first.head(), std_type),
                (Some("String"), "str") | (Some("Vec"), "slice") | (Some("PathBuf"), "Path")
            );
            if first.head() == Some(std_type) || derefs_to {
                return std_sigs::method(&first, name, &mut |_| RTy::Unknown);
            }
            return std_sigs::assoc_fn(std_type, &[], name, &mut |ask| match ask {
                Ask::Arg(0) => first.clone(),
                Ask::Arg(_) | Ask::Ret(..) | Ask::Turbofish(_) | Ask::IsRange(_) => RTy::Unknown,
            });
        }
        let declared = if owner == "Self" {
            self.scope.owner.clone()
        } else {
            Some(owner.clone())
        }
        .filter(|ty| {
            !self.low.in_inline_mod
                && !self.is_shadowed_type(ty)
                && self.low.decls.types.contains(ty)
        });
        declared
            .and_then(|ty| self.low.decls.methods.get(&(ty, name.clone())).cloned())
            .flatten()
            .unwrap_or_else(|| referenced(self, name))
    }

    /// What the identifier `ident` refers to: the innermost binding of its name in scope.
    /// `None` when no local binds it.
    fn lookup(&mut self, ident: AstNode<'_>) -> Option<Found> {
        let name = ident.text(self.src).to_owned();
        self.lookup_from(&name, ident)
    }

    /// What `name` refers to at `start`. In a re-parsed macro body, a name its tree does
    /// not bind is one of the body the macro is invoked in.
    fn lookup_from(&mut self, name: &str, start: AstNode<'_>) -> Option<Found> {
        let local = self.lookup_in_tree(name, start);
        if local.is_some() || self.macro_depth == 0 {
            return local;
        }
        self.infer.outer.get(name).cloned()
    }

    /// Types the variables the macro invocation `node` mentions, for the walk of its
    /// re-parsed arguments (a separate tree, which cannot see them).
    pub(super) fn note_macro_env(&mut self, node: AstNode<'_>) {
        let mut env = BTreeMap::new();
        let text = node.text(self.src);
        for word in text.split(|ch: char| !(ch.is_alphanumeric() || ch == '_')) {
            if env.len() >= 48 {
                break;
            }
            if word.is_empty()
                || env.contains_key(word)
                || !word.starts_with(|ch: char| ch.is_lowercase() || ch == '_')
            {
                continue;
            }
            if let Some(found) = self.lookup_from(word, node)
                && !found.ty.is_unknown()
            {
                drop(env.insert(word.to_owned(), found));
            }
        }
        self.infer.pending = env;
    }

    /// The type a type expression of the walked body spells.
    fn spelled_type(&mut self, node: AstNode<'_>) -> RTy {
        if self.macro_depth > 0 {
            // A re-parsed macro body: its offsets are not those of the file's text.
            return RTy::Unknown;
        }
        self.low.rty_type(node, self.scope, None)
    }

    /// [`Self::lookup_from`] within the tree of `start` alone.
    #[expect(
        clippy::too_many_lines,
        clippy::cognitive_complexity,
        reason = "one arm per binding construct of the language"
    )]
    fn lookup_in_tree(&mut self, wanted: &str, start: AstNode<'_>) -> Option<Found> {
        let ks = kinds();
        let fs = field_ids();
        let ex = extra();
        let name = wanted.to_owned();
        let mut child = start;
        while let Some(parent) = child.parent() {
            let kind = parent.kind_id();
            if kind == ks.block {
                let mut site = None;
                let mut shadowed_by_item = false;
                let mut shadowed_type = None;
                let mut tl_match: Option<(AstNode<'_>, RTy)> = None;
                for stmt in parent.named_children() {
                    let stmt_kind = stmt.kind_id();
                    let is_item = stmt_kind == ks.function_item
                        || stmt_kind == ks.const_item
                        || stmt_kind == ks.static_item
                        || stmt_kind == ks.struct_item
                        || stmt_kind == ks.enum_item
                        || stmt_kind == ks.type_item
                        || stmt_kind == ks.trait_item;
                    if is_item
                        && stmt
                            .child_by_field_id(fs.name)
                            .is_some_and(|item| item.text(self.src) == name)
                    {
                        shadowed_by_item = true;
                        if stmt_kind == ks.struct_item
                            || stmt_kind == ks.enum_item
                            || stmt_kind == ks.type_item
                        {
                            shadowed_type = self.block_type_at(&name, self.span_of(start));
                        }
                    }
                    if stmt_kind == ks.macro_invocation
                        && stmt.text(self.src).contains(&name)
                        && stmt
                            .child_by_field_id(fs.macro_kw)
                            .is_some_and(|mac| mac.text(self.src).ends_with("thread_local"))
                        && let Some(tokens) = stmt
                            .named_children()
                            .find(|token| token.kind_id() == ks.token_tree)
                        && let Some(synthetic) = wrap_thread_local_mod(tokens.text(self.src))
                    {
                        let found_tl = parse_with(&synthetic, |parsed| {
                            let root_node = AstNode::new(parsed.root_node());
                            if root_node.has_error() {
                                return None;
                            }
                            let mod_body = find_kind(root_node, ks.declaration_list)?;
                            for tl_child in mod_body.named_children() {
                                if tl_child.kind_id() == ks.static_item
                                    && let (Some(ident_node), Some(ty_node)) = (
                                        tl_child.child_by_field_id(fs.name),
                                        tl_child.child_by_field_id(fs.type_kw),
                                    )
                                    && ident_node.text(&synthetic) == name
                                {
                                    let inner = self.low.rty_synthetic(ty_node, &synthetic);
                                    return Some(RTy::std("LocalKey", vec![inner]));
                                }
                            }
                            None
                        })
                        .ok()
                        .flatten();
                        if let Some(ty) = found_tl {
                            tl_match = Some((stmt, ty));
                        }
                    }
                    if stmt.start_byte() < child.start_byte()
                        && stmt_kind == ks.let_declaration
                        && stmt
                            .child_by_field_id(fs.pattern)
                            .is_some_and(|pat| binds(pat, &name, self.src))
                    {
                        site = Some(stmt);
                    }
                }
                if let Some(stmt) = site {
                    return Some(self.let_binding_type(stmt, &name));
                }
                if let Some((tl_stmt, tl_ty)) = tl_match {
                    return Some(Found {
                        ty: tl_ty,
                        typed: true,
                        site: key(tl_stmt),
                    });
                }
                if shadowed_by_item {
                    let ty = shadowed_type.map_or(RTy::Unknown, |qualified| {
                        RTy::Ws(Box::new(WsTy {
                            ty: Ty {
                                text: qualified.clone(),
                                ..Ty::default()
                            },
                            local: Some(qualified),
                            view: RTy::Unknown,
                            scope: None,
                            args: Vec::new(),
                        }))
                    });
                    return Some(Found {
                        ty,
                        typed: true,
                        site: key(parent),
                    });
                }
            } else if kind == ks.closure_expression {
                let params = parent.child_by_field_id(fs.parameters);
                if let Some(list) = params
                    && !within(child, list)
                    && binds(list, &name, self.src)
                {
                    return Some(self.closure_param_type(parent, list, &name));
                }
            } else if kind == ks.function_item {
                let params = parent.child_by_field_id(fs.parameters)?;
                for param in params.named_children() {
                    if param.kind_id() != ks.parameter {
                        continue;
                    }
                    let (Some(pat), Some(ty_node)) = (
                        param.child_by_field_id(fs.pattern),
                        param.child_by_field_id(fs.type_kw),
                    ) else {
                        continue;
                    };
                    if binds(pat, &name, self.src) {
                        let declared = self.spelled_type(ty_node);
                        return Some(Found {
                            ty: self.pattern_type(pat, &name, &declared).unwrap_or_default(),
                            typed: is_plain_binding(pat),
                            site: key(param),
                        });
                    }
                }
                return self.const_type(&name, parent);
            } else if kind == ks.for_expression {
                if let (Some(pat), Some(value), Some(body)) = (
                    parent.child_by_field_id(fs.pattern),
                    parent.child_by_field_id(fs.value),
                    parent.child_by_field_id(fs.body),
                ) && within(child, body)
                    && binds(pat, &name, self.src)
                {
                    let iterated = self.type_of(value);
                    let item = if matches!(iterated, RTy::Later(_)) {
                        self.later(Op::Item(iterated))
                    } else {
                        std_sigs::item_of(&iterated)
                    };
                    return Some(Found {
                        ty: self.pattern_type(pat, &name, &item).unwrap_or_default(),
                        typed: false,
                        site: key(pat),
                    });
                }
            } else if kind == ks.if_expression || kind == ks.while_expression {
                let scoped = parent
                    .child_by_field_id(fs.consequence)
                    .or_else(|| parent.child_by_field_id(fs.body));
                if let (Some(cond), Some(block)) = (parent.child_by_field_id(fs.condition), scoped)
                    && within(child, block)
                    && let Some(found) = self.condition_binding(cond, &name, None)
                {
                    return Some(found);
                }
            } else if kind == ks.let_chain {
                if let Some(found) = self.condition_binding(parent, &name, Some(child)) {
                    return Some(found);
                }
            } else if kind == ks.match_arm || kind == ks.match_pattern {
                let arm = if kind == ks.match_arm {
                    parent
                } else {
                    parent.parent()?
                };
                let pattern = arm
                    .child_by_field_id(fs.pattern)
                    .and_then(|wrapper| wrapper.named_child(0));
                if let Some(pat) = pattern
                    && !within(child, pat)
                    && binds(pat, &name, self.src)
                {
                    let scrutinee = arm
                        .parent()
                        .and_then(AstNode::parent)
                        .and_then(|whole| whole.child_by_field_id(fs.value))
                        .map_or(RTy::Unknown, |value| self.type_of(value));
                    return Some(Found {
                        ty: self
                            .pattern_type(pat, &name, &scrutinee)
                            .unwrap_or_default(),
                        typed: false,
                        site: key(pat),
                    });
                }
            } else if kind == ks.impl_item
                || kind == ks.trait_item
                || kind == ks.mod_item
                || kind == ex.source_file
            {
                return self.const_type(&name, parent);
            } else {
                // No other construct binds names.
            }
            child = parent;
        }
        None
    }

    /// A file-level constant or static named `name`, seen from within `item`.
    fn const_type(&self, name: &str, item: AstNode<'_>) -> Option<Found> {
        if self.low.in_inline_mod {
            return None;
        }
        self.low.decls.consts.get(name).map(|ty| Found {
            ty: ty.clone(),
            typed: true,
            site: key(item),
        })
    }

    /// The binding of `name` by the `let` statement `stmt`.
    fn let_binding_type(&mut self, stmt: AstNode<'_>, name: &str) -> Found {
        let fs = field_ids();
        let pattern = stmt.child_by_field_id(fs.pattern);
        let declared = stmt.child_by_field_id(fs.type_kw);
        let whole = match (declared, stmt.child_by_field_id(fs.value)) {
            (Some(ty_node), _) => self.spelled_type(ty_node),
            (None, Some(value)) => self.type_of(value),
            (None, None) => RTy::Unknown,
        };
        let mut ty = pattern
            .and_then(|pat| self.pattern_type(pat, name, &whole))
            .unwrap_or_default();
        if ty.is_unknown()
            && declared.is_none()
            && pattern.is_some_and(is_plain_binding)
            && stmt
                .child_by_field_id(fs.value)
                .is_some_and(|value| value.kind_id() == kinds().integer_literal)
        {
            ty = self.literal_use_type(stmt, name, None);
        } else if declared.is_none()
            && pattern.is_some_and(is_plain_binding)
            && !ty.is_full_or_later()
            && matches!(
                &ty,
                RTy::Std(
                    "Option" | "Vec" | "VecDeque" | "HashSet" | "BTreeSet" | "HashMap" | "BTreeMap",
                    _
                )
            )
        {
            // `let mut first = None; .. first = Some(child);`: what it is filled with says.
            let filled = self.literal_use_type(stmt, name, Some(&ty));
            if !filled.is_unknown() {
                ty = filled;
            }
        } else {
            // Known in full, or nothing a later use could complete.
        }
        Found {
            ty,
            typed: declared.is_some() && pattern.is_some_and(is_plain_binding),
            site: key(stmt),
        }
    }

    /// The integer type the unsuffixed literal bound to `name` by `stmt` takes from how the
    /// variable is used after it (the backward half of the inference): the index of a std
    /// sequence is a `usize`, an operand of arithmetic or of a comparison has the type of
    /// the other operand. Unknown when no use decides it.
    ///
    /// With `partial`, the variable is instead an empty container or `None` whose type the
    /// initializer leaves open, and the use that decides it is the first to fill it
    /// ([`Self::fill_use_site`]).
    fn literal_use_type(&mut self, stmt: AstNode<'_>, name: &str, partial: Option<&RTy>) -> RTy {
        let site = key(stmt);
        let memo = (site, name.to_owned());
        if let Some(known) = self.infer.literal_uses.get(&memo) {
            return known.clone();
        }
        // A use that mentions the variable itself (`idx < idx + 1`) finds it undecided.
        drop(self.infer.literal_uses.insert(memo.clone(), RTy::Unknown));
        let Some(block) = stmt.parent() else {
            return RTy::Unknown;
        };
        let mut stack: Vec<AstNode<'_>> = block
            .named_children()
            .filter(|later| later.start_byte() >= stmt.end_byte())
            .collect();
        stack.reverse();
        let mut found = RTy::Unknown;
        let mut budget = 4_000_u16;
        while let Some(node) = stack.pop() {
            budget = budget.saturating_sub(1);
            if budget == 0 {
                break;
            }
            if node.kind_id() == kinds().identifier {
                if node.text(self.src) == name
                    && self
                        .lookup_in_tree(name, node)
                        .is_some_and(|bound| bound.site == site)
                    && let Some(ty) = match partial {
                        None => self.literal_use_site(node),
                        Some(open) => self.fill_use_site(node, open),
                    }
                {
                    found = ty;
                    break;
                }
                continue;
            }
            let mut children: Vec<AstNode<'_>> = node.named_children().collect();
            children.reverse();
            stack.extend(children);
        }
        drop(self.infer.literal_uses.insert(memo, found.clone()));
        found
    }

    /// The type the use `ident` gives a variable initialized to the open `partial`
    /// (`Vec::new()`, `None`): an assignment of a value of the same std type, or the first
    /// element pushed or inserted. `None` when the use fills nothing or leaves it open.
    fn fill_use_site(&mut self, ident: AstNode<'_>, partial: &RTy) -> Option<RTy> {
        let ks = kinds();
        let fs = field_ids();
        let RTy::Std(head, _) = partial else {
            return None;
        };
        let parent = ident.parent()?;
        let kind = parent.kind_id();
        if kind == ks.assignment_expression {
            let (left, right) = (
                parent.child_by_field_id(fs.left)?,
                parent.child_by_field_id(fs.right)?,
            );
            if key(left) != key(ident) {
                return None;
            }
            let assigned = self.type_of(right);
            return (matches!(&assigned, RTy::Std(other, _) if other == head)
                && assigned.is_full_or_later())
            .then_some(assigned);
        }
        if kind != ks.field_expression
            || parent
                .child_by_field_id(fs.value)
                .is_none_or(|value| key(value) != key(ident))
        {
            return None;
        }
        let call = parent.parent()?;
        if call.kind_id() != ks.call_expression
            || call
                .child_by_field_id(fs.function)
                .is_none_or(|func| key(func) != key(parent))
        {
            return None;
        }
        let method = parent
            .child_by_field_id(fs.field)?
            .text(self.src)
            .to_owned();
        let args: Vec<AstNode<'_>> = call
            .child_by_field_id(fs.arguments)?
            .named_children()
            .collect();
        let filled = match (*head, method.as_str(), args.as_slice()) {
            ("Vec", "push", [item])
            | ("VecDeque", "push_back" | "push_front", [item])
            | ("HashSet" | "BTreeSet", "insert", [item]) => {
                RTy::std(head, vec![self.type_of(*item)])
            }
            ("HashMap" | "BTreeMap", "insert", [map_key, value]) => {
                RTy::std(head, vec![self.type_of(*map_key), self.type_of(*value)])
            }
            _ => return None,
        };
        filled.is_full_or_later().then_some(filled)
    }

    /// The integer type the use `ident` of a variable requires of it, if it decides one.
    fn literal_use_site(&mut self, ident: AstNode<'_>) -> Option<RTy> {
        let ks = kinds();
        let fs = field_ids();
        let is_sequence = |ty: &RTy| {
            !matches!(ty, RTy::Ws(_))
                && matches!(
                    ty.head(),
                    Some("Vec" | "VecDeque" | "slice" | "array" | "str" | "String")
                )
        };
        let int_of =
            |ty: RTy| matches!(&ty, RTy::Std(prim, _) if std_sigs::is_int(prim)).then_some(ty);
        // `seq[i..]`, `seq.get(i..)`: the bound of a range is the range's use.
        let mut value = ident;
        let mut parent = value.parent()?;
        if parent.kind_id() == ks.range_expression {
            value = parent;
            parent = value.parent()?;
        }
        let kind = parent.kind_id();
        if kind == ks.index_expression {
            let base = parent.named_child(0)?;
            if key(base) == key(value) {
                return None;
            }
            let base_ty = self.type_of(base);
            return is_sequence(&base_ty).then(|| RTy::prim("usize"));
        }
        if kind == ks.arguments {
            let call = parent.parent()?;
            let func = call.child_by_field_id(fs.function)?;
            if func.kind_id() != ks.field_expression {
                return None;
            }
            let method = func.child_by_field_id(fs.field)?.text(self.src).to_owned();
            let recv = func.child_by_field_id(fs.value)?;
            let recv_ty = self.type_of(recv);
            let indexes = match method.as_str() {
                "get" | "get_mut" | "split_at" | "truncate" | "swap" | "is_char_boundary" => {
                    is_sequence(&recv_ty)
                }
                "skip" | "take" | "nth" | "step_by" => {
                    !matches!(recv_ty, RTy::Ws(_)) && recv_ty.head() == Some("Iterator")
                }
                _ => false,
            };
            return indexes.then(|| RTy::prim("usize"));
        }
        if key(value) != key(ident) {
            return None;
        }
        if kind == ks.binary_expression || kind == ks.compound_assignment_expr {
            let (left, right) = (
                parent.child_by_field_id(fs.left)?,
                parent.child_by_field_id(fs.right)?,
            );
            let operator = text_between(self.src, left.end_byte(), right.start_byte()).trim();
            if matches!(operator, "<<" | ">>" | "<<=" | ">>=" | "&&" | "||") {
                return None;
            }
            let other = if key(left) == key(ident) { right } else { left };
            return int_of(self.type_of(other));
        }
        None
    }

    /// The binding of `name` by an `if let` / `while let` condition (or a chain of them).
    /// With `before`, only the conditions of the chain written before that operand count.
    fn condition_binding(
        &mut self,
        cond: AstNode<'_>,
        name: &str,
        before: Option<AstNode<'_>>,
    ) -> Option<Found> {
        let ks = kinds();
        let fs = field_ids();
        let mut site = None;
        if cond.kind_id() == ks.let_condition {
            site = Some(cond);
        } else if cond.kind_id() == ks.let_chain {
            for operand in cond.named_children() {
                if before.is_some_and(|limit| operand.start_byte() >= limit.start_byte()) {
                    break;
                }
                if operand.kind_id() == ks.let_condition
                    && operand
                        .child_by_field_id(fs.pattern)
                        .is_some_and(|pat| binds(pat, name, self.src))
                {
                    site = Some(operand);
                }
            }
        } else {
            // A plain boolean condition binds nothing.
        }
        let let_cond = site?;
        let pat = let_cond.child_by_field_id(fs.pattern)?;
        if !binds(pat, name, self.src) {
            return None;
        }
        let value = let_cond
            .child_by_field_id(fs.value)
            .map_or(RTy::Unknown, |expr| self.type_of(expr));
        Some(Found {
            ty: self.pattern_type(pat, name, &value).unwrap_or_default(),
            typed: false,
            site: key(pat),
        })
    }

    /// The binding of `name` by a parameter of `closure`.
    fn closure_param_type(
        &mut self,
        closure: AstNode<'_>,
        params: AstNode<'_>,
        name: &str,
    ) -> Found {
        let ks = kinds();
        let fs = field_ids();
        for (idx, param) in positioned(params, self.src) {
            if !binds(param, name, self.src) {
                continue;
            }
            if param.kind_id() == ks.parameter {
                let (Some(pat), Some(ty_node)) = (
                    param.child_by_field_id(fs.pattern),
                    param.child_by_field_id(fs.type_kw),
                ) else {
                    break;
                };
                if !binds(pat, name, self.src) {
                    break;
                }
                let declared = self.spelled_type(ty_node);
                return Found {
                    ty: self.pattern_type(pat, name, &declared).unwrap_or_default(),
                    typed: is_plain_binding(pat),
                    site: key(param),
                };
            }
            let given = self
                .closure_param_types(closure)
                .and_then(|types| types.get(idx).cloned())
                .unwrap_or_default();
            return Found {
                ty: self.pattern_type(param, name, &given).unwrap_or_default(),
                typed: false,
                site: key(param),
            };
        }
        Found {
            ty: RTy::Unknown,
            typed: false,
            site: key(params),
        }
    }

    /// The parameter types the context of `closure` gives it: those of the std method it
    /// is passed to.
    fn closure_param_types(&mut self, closure: AstNode<'_>) -> Option<Vec<RTy>> {
        let ks = kinds();
        let fs = field_ids();
        let args = closure
            .parent()
            .filter(|list| list.kind_id() == ks.arguments)?;
        let call = args
            .parent()
            .filter(|node| node.kind_id() == ks.call_expression)?;
        let (func, turbofish) = split_turbofish(call.child_by_field_id(fs.function)?);
        let idx = args
            .named_children()
            .filter(|arg| !ks.is_comment(arg.kind_id()))
            .position(|arg| key(arg) == key(closure))?;
        if func.kind_id() != ks.field_expression {
            return self.callee_closure_params(closure, call, func, idx);
        }
        let recv = self.type_of(func.child_by_field_id(fs.value)?);
        let method = func.child_by_field_id(fs.field)?.text(self.src).to_owned();
        if !recv.has_later() {
            let known = std_sigs::closure_params(&recv, &method, idx, &mut |ask| {
                self.answer(Some(args), turbofish, ask)
            });
            if known.is_some() || !Self::is_named(&recv) {
                return known;
            }
        }
        // The receiver's type, or the method (one of a workspace type), is the workspace's
        // to say: so is each parameter.
        let count = closure
            .child_by_field_id(fs.parameters)
            .map_or(0, |list| positioned(list, self.src).len());
        let asked = Arc::new(self.invoke(call, recv, &method, Some(args), turbofish, true));
        Some(
            (0..count)
                .map(|param| self.later(Op::ClosureParam(Arc::clone(&asked), idx, param)))
                .collect(),
        )
    }

    /// The parameter types of `closure`, argument `idx` of the call `call` of the function
    /// the path `func` names: what the signature of the workspace function the call is
    /// resolved to says.
    fn callee_closure_params(
        &mut self,
        closure: AstNode<'_>,
        call: AstNode<'_>,
        func: AstNode<'_>,
        idx: usize,
    ) -> Option<Vec<RTy>> {
        let ks = kinds();
        let fs = field_ids();
        let kind = func.kind_id();
        let segments = path_segments(func, self.src);
        let (name, parents) = segments.split_last()?;
        let is_local_value = kind == ks.identifier && self.lookup(func).is_some();
        let is_path = kind == ks.identifier || kind == ks.scoped_identifier;
        let is_std = segments.first().is_some_and(|root| is_std_root(root))
            || parents
                .split_last()
                .is_some_and(|(owner, rest)| self.low.std_head(rest, owner).is_some());
        if is_std && name == "scope" && parents.last().map(String::as_str) == Some("thread") {
            return Some(vec![RTy::std("Scope", Vec::new())]);
        }
        if !is_path || is_local_value || is_std || !name.starts_with(char::is_lowercase) {
            return None;
        }
        let names_type = parents
            .last()
            .is_some_and(|owner| owner.starts_with(char::is_uppercase));
        let owner = match func.child_by_field_id(fs.path) {
            Some(path) if names_type => self.spelled_type(path),
            Some(_) | None => RTy::Unknown,
        };
        let count = closure
            .child_by_field_id(fs.parameters)
            .map_or(0, |list| positioned(list, self.src).len());
        let (_, turbofish) = split_turbofish(call.child_by_field_id(fs.function)?);
        let args = call.child_by_field_id(fs.arguments);
        let asked = Arc::new(self.invoke(call, owner, name, args, turbofish, true));
        Some(
            (0..count)
                .map(|param| self.later(Op::CallParam(Arc::clone(&asked), idx, param)))
                .collect(),
        )
    }

    /// The type of the field `field_name` the struct pattern `pat` reads from a value of
    /// type `ty` that this file does not declare: a struct of another file, or a variant
    /// with named fields, left to the workspace.
    fn remote_field(&self, pat: AstNode<'_>, ty: &RTy, field_name: &str) -> RTy {
        let path = pat
            .child_by_field_id(field_ids().type_kw)
            .map_or_else(Vec::new, |node| path_segments(node, self.src));
        match path.last() {
            Some(last) if Self::is_named(ty) || matches!(ty, RTy::Later(_)) => {
                self.later(Op::Variant(ty.clone(), format!("{last}#{field_name}")))
            }
            Some(_) | None => RTy::Unknown,
        }
    }

    /// The type `name` gets when the pattern `pat` matches a value of type `ty`; `None`
    /// when `pat` does not bind `name`.
    #[expect(
        clippy::too_many_lines,
        clippy::cognitive_complexity,
        reason = "one arm per pattern form of the language"
    )]
    fn pattern_type(&mut self, pat: AstNode<'_>, name: &str, ty: &RTy) -> Option<RTy> {
        let ks = kinds();
        let fs = field_ids();
        let kind = pat.kind_id();
        if kind == ks.identifier || kind == extra().shorthand_field {
            return (pat.text(self.src) == name).then(|| ty.clone());
        }
        if !binds(pat, name, self.src) {
            return None;
        }
        if kind == ks.mut_pattern || kind == ks.ref_pattern || kind == ks.reference_pattern {
            let inner = pat.named_children().last()?;
            return self.pattern_type(inner, name, ty);
        }
        if kind == ks.captured_pattern {
            let mut parts = pat.named_children();
            let binder = parts.next()?;
            if binder.text(self.src) == name {
                return Some(ty.clone());
            }
            return self.pattern_type(parts.last()?, name, ty);
        }
        if kind == ks.or_pattern {
            return pat
                .named_children()
                .find_map(|alt| self.pattern_type(alt, name, ty));
        }
        if kind == ks.tuple_pattern {
            let mut open_ended = false;
            for (idx, elem) in positioned(pat, self.src) {
                if elem.kind_id() == ks.remaining_field_pattern {
                    open_ended = true;
                    continue;
                }
                let elem_ty = if open_ended {
                    RTy::Unknown
                } else if matches!(ty, RTy::Later(_)) {
                    self.later(Op::TupleElem(ty.clone(), idx))
                } else if matches!(ty, RTy::Tuple(_)) {
                    ty.arg(idx)
                } else {
                    RTy::Unknown
                };
                if let Some(found) = self.pattern_type(elem, name, &elem_ty) {
                    return Some(found);
                }
            }
            return Some(RTy::Unknown);
        }
        if kind == ks.slice_pattern {
            let elem_ty = if matches!(ty, RTy::Later(_)) {
                self.later(Op::SliceElem(ty.clone()))
            } else if matches!(ty.head(), Some("Vec" | "slice")) {
                ty.arg(0)
            } else {
                RTy::Unknown
            };
            let elems: Vec<AstNode<'_>> = pat.named_children().collect();
            for elem in elems {
                let rest = elem.kind_id() == ks.captured_pattern;
                let given = if rest { RTy::Unknown } else { elem_ty.clone() };
                if let Some(found) = self.pattern_type(elem, name, &given) {
                    return Some(found);
                }
            }
            return Some(RTy::Unknown);
        }
        if kind == ks.tuple_struct_pattern {
            let path = pat.child_by_field_id(fs.type_kw)?;
            let segments = path_segments(path, self.src);
            let payload = self.variant_payload(&segments, ty);
            let mut open_ended = false;
            for (position, part) in positioned(pat, self.src) {
                if key(part) == key(path) {
                    continue;
                }
                if part.kind_id() == ks.remaining_field_pattern {
                    open_ended = true;
                    continue;
                }
                // The path is element 0 of the node; the payload starts after it.
                let part_ty = match (&payload, position.checked_sub(1)) {
                    (_, None) => RTy::Unknown,
                    (_, Some(_)) if open_ended => RTy::Unknown,
                    (Some(types), Some(idx)) => types.get(idx).cloned().unwrap_or_default(),
                    (None, Some(idx)) => self.remote_payload(&segments, ty, idx),
                };
                if let Some(found) = self.pattern_type(part, name, &part_ty) {
                    return Some(found);
                }
            }
            return Some(RTy::Unknown);
        }
        if kind == ks.struct_pattern {
            let owner = Self::local_type(ty);
            let fields: Vec<AstNode<'_>> = pat.named_children().collect();
            for field in fields {
                if field.kind_id() != ks.field_pattern || !binds(field, name, self.src) {
                    continue;
                }
                let field_name = field
                    .child_by_field_id(fs.name)
                    .map_or("", |node| node.text(self.src));
                let known = owner.as_ref().and_then(|declared| {
                    self.low
                        .decls
                        .fields
                        .get(&(declared.clone(), field_name.to_owned()))
                });
                let local = known.cloned();
                let field_ty = local.unwrap_or_else(|| self.remote_field(pat, ty, field_name));
                return match field.child_by_field_id(fs.pattern) {
                    Some(inner) => self.pattern_type(inner, name, &field_ty),
                    None => Some(field_ty),
                };
            }
            return Some(RTy::Unknown);
        }
        Some(RTy::Unknown)
    }

    /// Element `idx` of the payload of the tuple variant (or tuple struct) the pattern path
    /// `segments` names, matched against a value whose type, or whose type's declaration,
    /// is the workspace's to say.
    fn remote_payload(&self, segments: &[String], ty: &RTy, idx: usize) -> RTy {
        let Some((variant, parents)) = segments.split_last() else {
            return RTy::Unknown;
        };
        if parents.is_empty()
            && let Some(which) = ["Some", "Ok", "Err"]
                .into_iter()
                .find(|name| name == variant)
        {
            return if idx == 0 && matches!(ty, RTy::Later(_)) {
                self.later(Op::Payload(ty.clone(), which))
            } else {
                RTy::Unknown
            };
        }
        if matches!(ty, RTy::Later(_)) || Self::is_named(ty) {
            self.later(Op::Variant(ty.clone(), format!("{variant}#{idx}")))
        } else {
            RTy::Unknown
        }
    }

    /// The payload types of the tuple variant (or tuple struct) the pattern path `segments`
    /// names, matched against a value of type `ty`.
    fn variant_payload(&self, segments: &[String], ty: &RTy) -> Option<Vec<RTy>> {
        let (variant, parents) = segments.split_last()?;
        if parents.is_empty() {
            match (variant.as_str(), ty.head()) {
                ("Some", Some("Option")) | ("Ok", Some("Result")) => return Some(vec![ty.arg(0)]),
                ("Err", Some("Result")) => return Some(vec![ty.arg(1)]),
                ("Some" | "Ok" | "Err", _) => return None,
                _ => {}
            }
        }
        // `Entry::Vacant(slot)` / `Entry::Occupied(slot)` of a map's `entry(key)`.
        if ty.head() == Some("Entry")
            && let [.., enum_name] = parents
            && enum_name == "Entry"
        {
            let slot = match variant.as_str() {
                "Vacant" => "VacantEntry",
                "Occupied" => "OccupiedEntry",
                _ => return None,
            };
            return Some(vec![RTy::std(slot, vec![ty.arg(0), ty.arg(1)])]);
        }
        if self.low.in_inline_mod {
            return None;
        }
        let owner = Self::local_type(ty)?;
        match parents {
            // `Wrapper(inner)`: a tuple struct pattern.
            [] if *variant == owner => {
                let mut out = Vec::new();
                while let Some(field) = self
                    .low
                    .decls
                    .fields
                    .get(&(owner.clone(), out.len().to_string()))
                {
                    out.push(field.clone());
                }
                Some(out)
            }
            [enum_name] if *enum_name == owner || enum_name == "Self" => self
                .low
                .decls
                .variants
                .get(&(owner, variant.clone()))
                .cloned(),
            _ => None,
        }
    }
}
