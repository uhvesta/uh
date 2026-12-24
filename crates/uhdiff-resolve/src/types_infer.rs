//! Type arguments a call infers rather than writes.
//!
//! A generic method's type parameters are fixed by its arguments (`<T> T first(List<T> xs)`
//! called with a `List<Pet>` returns a `Pet`), a lambda's parameters by the functional
//! interface it is passed for (`pets.stream().map(p -> ..)`: `p` is a `Pet`), and what a lambda
//! returns fixes type parameters in turn (`map(p -> p.getOwner())` is a `Stream<Owner>`). The
//! core knows where each value is written and what the workspace declares; the type texts are
//! the language's, so unifying a parameter's declared type with an argument's is the adapter's
//! ([`Adapter::infer_type_arguments`] for a workspace method, [`Adapter::library_member_type`]
//! and [`Adapter::library_param_type`] for a library's). This module is what joins them:
//!
//! - [`chain_type_text`]: the type of an expression chain as a text, type arguments included.
//! - [`call_arg_texts`]: a call's argument types as an adapter reads them, each `#expr:` chain
//!   typed and each lambda or method reference given what it returns
//!   ([`hir::lambda_result_binding`]).
//! - [`inferred_call_step`]: a call of a generic workspace method written with the type
//!   arguments its arguments infer, so the walk substitutes them as written ones.
//! - [`inferred_param_text`] and [`library_lambda_param`]: the functional interface a lambda
//!   is passed for, with the type parameters the other arguments (and, for a library call
//!   written as an argument, the parameter it is passed for) fix.
//!
//! Nothing is guessed: an argument of unknown type binds nothing, two arguments that disagree
//! leave a parameter unknown, and a lambda whose returned expressions are not all of one type
//! returns nothing known.

use super::{
    Adapter, BindingSource, CallableId, Cow, DepSlice, FileId, FxHashMap, IndexedCall,
    IndexedCallable, InternalType, LambdaTarget, Registry, ResolvedType, RootHints, Span, TypeId,
    Workspace, call_arg_count, declared_type_text, dep, functional_param, has_chain_separator, hir,
    internal_member_text, library_member_text, method_param_text, method_type_params,
    owner_methods, owner_type_params, replace_type_ident, resolve_expr_type, returned_type_text,
    split_last_member, substitute_type_params, trim_end_fast, trim_fast, type_param_constraint,
    type_param_name, walk_chain, wildcard_bound, written_type_args,
};
use super::{Substitution, TableTag};
use crate::calls::{ARG_EXPR_PREFIX, sole_certain_target};
use core::cell::{Cell, RefCell};
use uhdiff_hir::language::{LAMBDA_RESULT, LibraryCall};

/// How deep one inference may nest (an argument's chain, a lambda's result, the receiver of
/// the call a lambda is passed to) before its answer is "unknown".
const MAX_NESTING: u8 = 16;

/// A lambda argument: its file, the start and end byte of the call it is passed to, and its
/// index among the call's arguments.
type LambdaKey = (FileId, u32, u32, u32);

/// An argument being typed: its file, the start and end byte of the call it is passed to, and
/// its position.
type ArgumentKey = (FileId, u32, u32, usize);

/// What the lambdas of one workspace return ([`lambda_result_text`]), per thread: a chain
/// through `n` lambdas asks for the first one's result at every later step, and each ask
/// would walk the chain before it again.
struct LambdaResults {
    /// The [`Workspace::lookup_memo_epoch`] the results belong to.
    epoch: u64,
    /// Each result worked out free of its surroundings, with what it read.
    known: FxHashMap<LambdaKey, (Option<String>, Option<DepSlice>)>,
    /// The lambdas whose result is being worked out, outermost first.
    open: Vec<LambdaKey>,
}

thread_local! {
    /// The nesting of the inference running on this thread.
    static NESTING: Cell<u8> = const { Cell::new(0) };
    /// Whether the inference running on this thread met an answer that is "unknown" only
    /// because of what surrounds it ([`note_cut`]).
    static CUT: Cell<bool> = const { Cell::new(false) };
    /// The arguments being typed on this thread, outermost first ([`typing_argument`]).
    static OPEN_ARGUMENTS: RefCell<Vec<ArgumentKey>> = const { RefCell::new(Vec::new()) };
    /// This thread's [`LambdaResults`].
    static LAMBDA_RESULTS: RefCell<LambdaResults> = RefCell::new(LambdaResults {
        epoch: 0,
        known: FxHashMap::default(),
        open: Vec::new(),
    });
}

/// Records that an answer just given is "unknown" only because of what is being resolved
/// around it (a cycle, the nesting limit), not because of what the workspace says: whatever
/// the inference in progress concludes from it holds here and now only, and is not kept.
pub(super) fn note_cut() {
    CUT.set(true);
}

/// Runs `infer` one level deeper, or returns `None` when [`MAX_NESTING`] is reached.
fn nested<Found>(infer: impl FnOnce() -> Option<Found>) -> Option<Found> {
    let level = NESTING.get();
    if level >= MAX_NESTING {
        note_cut();
        return None;
    }
    NESTING.set(level.saturating_add(1));
    let found = infer();
    NESTING.set(level);
    found
}

/// Where an expression is written: its file, enclosing callable and the span of the call (or
/// declaration) it belongs to.
type Scope = (FileId, Option<CallableId>, Span);

/// Which of a call's arguments [`call_arg_texts`] types.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ArgTexts {
    /// Every argument: chains are typed, and lambdas carry what they return.
    Full,
    /// As [`Self::Full`], but the lambda at this position is only marked as one. For typing
    /// that lambda's own parameters, which what it returns must not feed (the other lambdas'
    /// results may: `Collector.of(() -> new Joiner(), .., j -> j.join())` hands `j` what the
    /// first returns).
    Without(usize),
    /// Only what the adapter typed itself. For the expected type of an argument, which the
    /// other arguments' chains (they may wait on it) must not feed.
    Written,
}

/// The adapter of `file_id`'s language.
fn adapter_of<'reg>(
    index: &Workspace,
    registry: &'reg Registry,
    file_id: FileId,
) -> Option<&'reg dyn Adapter> {
    let file = index.files.get(file_id.idx())?;
    registry.by_id(file.language_id)
}

/// Whether `adapter` infers type arguments at all ([`Adapter::infer_type_arguments`]): one
/// that does binds `T` to the type of an argument passed for a parameter declared `T`. Asked
/// before anything is worked out for an adapter that would infer nothing from it.
fn infers(adapter: &dyn Adapter) -> bool {
    adapter
        .infer_type_arguments(&["T"], &[("T", "Probe")])
        .first()
        .is_some_and(Option::is_some)
}

/// The type the declared type text `text` of a lambda parameter names. A library type the
/// adapter has data on and names by its own path (`java.util.Map.Entry<..>`, the element a
/// library's signature hands the lambda) is that type, which the file need not import; any
/// other text names what it does in `file_id`.
pub(super) fn classify_param_text(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    text: &str,
) -> ResolvedType {
    let head = trim_fast(text.split(['<', '[']).next().unwrap_or(text));
    let by_path = adapter_of(index, registry, file_id).is_some_and(|adapter| {
        adapter.is_stdlib_import(head) && adapter.library_subtype(head, head) == Some(true)
    });
    if by_path && !text.ends_with(']') {
        return ResolvedType::External {
            is_stdlib: true,
            origin: head.to_owned(),
            member: None,
        };
    }
    super::classify_type_expr(index, registry, file_id, text)
}

/// The type text of the workspace type `inner`, with its type arguments, and the file that
/// declares it. `None` when the name stands for several declarations.
fn internal_text(index: &Workspace, inner: &InternalType) -> Option<(FileId, String)> {
    let [id] = inner.ids.as_slice() else {
        return None;
    };
    let decl = index.types.get(id.idx())?;
    let name = if inner.name.is_empty() {
        decl.name.as_str()
    } else {
        inner.name.as_str()
    };
    if inner.type_args.is_empty() {
        return Some((decl.file_id, name.to_owned()));
    }
    let args: Vec<&str> = inner
        .type_args
        .iter()
        .map(|(_, arg)| arg.as_str())
        .collect();
    Some((decl.file_id, format!("{name}<{}>", args.join(", "))))
}

/// `before` (what precedes a chain step, separator included) as the qualifier of the step's
/// own call site.
fn qualifier_of(before: &str) -> &str {
    trim_end_fast(trim_end_fast(before).trim_end_matches(['.', ':', '?']))
}

/// The type of the value of the expression chain `chain` written at `scope`, as a type text
/// with its type arguments (`java/util/List<com/acme/Pet>`), and the file whose names it is
/// written in. `None` when the chain's type is unknown or is no workspace or library class.
pub(super) fn chain_type_text(
    index: &Workspace,
    registry: &Registry,
    scope: Scope,
    chain: &str,
) -> Option<(FileId, String)> {
    chain_type(index, registry, scope, chain)?.1
}

/// The type of the value of the expression chain `chain` written at `scope`, and its type
/// text as [`chain_type_text`] gives it, both from one walk of the chain. `None` past the
/// nesting an inference may have.
fn chain_type(
    index: &Workspace,
    registry: &Registry,
    scope: Scope,
    chain: &str,
) -> Option<(ResolvedType, Option<(FileId, String)>)> {
    nested(|| {
        let (file_id, enclosing_callable, call_span) = scope;
        let trimmed = trim_fast(chain);
        let (value, declared) = walk_chain(
            index,
            registry,
            file_id,
            enclosing_callable,
            call_span,
            trimmed,
            (false, true),
            0,
            RootHints::default(),
        );
        let text = match &value {
            ResolvedType::Internal(inner) => internal_text(index, inner),
            ResolvedType::External {
                is_stdlib: true,
                origin,
                member: None,
            } => declared
                // A one-step chain is a name: what it is declared as, or what calling it
                // returns.
                .or_else(|| {
                    if has_chain_separator(trimmed) {
                        return None;
                    }
                    declared_type_text(index, registry, scope, trimmed, 1)
                        .or_else(|| returned_type_text(index, registry, scope, (trimmed, 0), 1))
                })
                .or_else(|| Some((file_id, origin.clone()))),
            ResolvedType::External {
                is_stdlib: _,
                origin: _,
                member: _,
            }
            | ResolvedType::Package(_)
            | ResolvedType::Builtin
            | ResolvedType::InterfaceLiteral(_)
            | ResolvedType::Union(_)
            | ResolvedType::Unknown => None,
        };
        Some((value, text))
    })
}

/// The type text of the chain `chain` when its last step gives an array (`p.kids()` declared
/// to return a `Pet[]`, `type.getDeclaredFields()`), which [`chain_type_text`], made for
/// values with members, does not type.
pub(crate) fn array_chain_text(
    index: &Workspace,
    registry: &Registry,
    scope: Scope,
    chain: &str,
) -> Option<String> {
    let trimmed = trim_fast(chain);
    let Some((prefix, step, _)) = split_last_member(trimmed) else {
        if trimmed.ends_with(']') {
            return None;
        }
        let text = if trimmed.ends_with(')') {
            returned_type_text(index, registry, scope, (trimmed, 0), 0)?.1
        } else {
            declared_type_text(index, registry, scope, trimmed, 0)?.1
        };
        return text.ends_with("[]").then_some(text);
    };
    if step.ends_with(']') {
        return None;
    }
    let before = trimmed.strip_suffix(step)?;
    let (file_id, _, call_span) = scope;
    let (value, declared) = chain_type(index, registry, scope, prefix)?;
    let text = match value {
        ResolvedType::Internal(inner) => {
            let arity = call_arg_count(step).or_else(|| {
                let name = trim_fast(step.split(['(', '[', '<']).next()?);
                index.chain_link_arg_count(file_id, call_span, prefix, name)
            });
            internal_member_text(index, &inner, (step, arity))?.1
        }
        ResolvedType::External {
            is_stdlib: true,
            origin,
            member: None,
        } => {
            library_member_text(
                (index, registry),
                (file_id, call_span),
                (&origin, declared.as_ref()),
                (before, step),
            )?
            .1
        }
        ResolvedType::External {
            is_stdlib: _,
            origin: _,
            member: _,
        }
        | ResolvedType::Package(_)
        | ResolvedType::Builtin
        | ResolvedType::InterfaceLiteral(_)
        | ResolvedType::Union(_)
        | ResolvedType::Unknown => return None,
    };
    text.ends_with("[]").then_some(text)
}

/// The call site of the chain link `name(..)` written after `before` inside `call_span`: the
/// one site, or the first of several that pass the same arguments. Of several that differ,
/// the one written where `call_span` starts is the link of the span's own receiver chain
/// (`f.done(one).then(p -> f.done(p.owner()))`: the first `done`), which an argument's
/// call, written later, cannot be.
pub(super) fn chain_link_call<'idx>(
    index: &'idx Workspace,
    (file_id, call_span): (FileId, Span),
    (before, name): (&str, &str),
) -> Option<&'idx IndexedCall> {
    let qualifier = qualifier_of(before);
    let links: Vec<&IndexedCall> = index
        .calls_in_byte_range(file_id, call_span.start_byte, call_span.end_byte)
        .iter()
        .filter_map(|&(_, idx)| index.calls.get(idx))
        .filter(|call| {
            !call.function_reference
                && call.callee == name
                && call.qualifier.as_deref().map(str::trim) == Some(qualifier)
        })
        .collect();
    let agree = |sites: &[&'idx IndexedCall]| {
        let (first, others) = sites.split_first()?;
        others
            .iter()
            .all(|other| {
                other.arg_count == first.arg_count && other.arg_types() == first.arg_types()
            })
            .then_some(*first)
    };
    agree(&links).or_else(|| {
        let leading: Vec<&IndexedCall> = links
            .iter()
            .copied()
            .filter(|call| call.span.start_byte == call_span.start_byte)
            .collect();
        agree(&leading)
    })
}

/// Returns `true` when `text` is `<lambda>` or an arity-qualified `<lambda>:N` marker without a
/// `->Ret` result suffix.
fn is_bare_lambda_arg(text: &str) -> bool {
    text == hir::LAMBDA_ARG
        || text
            .strip_prefix(hir::LAMBDA_ARG)
            .and_then(|rest| rest.strip_prefix(':'))
            .is_some_and(|digits| {
                !digits.is_empty() && digits.bytes().all(|byte| byte.is_ascii_digit())
            })
}

/// Extracts the result type suffix after `->` from `<lambda>->Ret` or `<lambda>:N->Ret`.
fn lambda_arg_result(text: &str) -> Option<&str> {
    let rest = text.strip_prefix(hir::LAMBDA_ARG)?;
    let (head, result) = rest.split_once(LAMBDA_RESULT)?;
    (head.is_empty()
        || head.strip_prefix(':').is_some_and(|digits| {
            !digits.is_empty() && digits.bytes().all(|byte| byte.is_ascii_digit())
        }))
    .then_some(result)
}

/// Types the argument at `position` of `call` with `infer`, or gives `None` when that same
/// argument is already being typed further out. The links of a chain are found by their text
/// and place, so in `Stream.concat(Stream.concat(a.xs(), b), c).map(f)` the inner call reads
/// as the outer one, whose argument it is.
fn typing_argument(
    call: &IndexedCall,
    position: usize,
    infer: impl FnOnce() -> Option<String>,
) -> Option<String> {
    let argument = (
        call.file_id,
        call.span.start_byte,
        call.span.end_byte,
        position,
    );
    let entered = OPEN_ARGUMENTS.with_borrow_mut(|open| {
        let fresh = !open.contains(&argument);
        if fresh {
            open.push(argument);
        }
        fresh
    });
    if !entered {
        note_cut();
        return None;
    }
    let found = infer();
    let _left = OPEN_ARGUMENTS.with_borrow_mut(Vec::pop);
    found
}

/// The types of the arguments of `call` as an adapter's inference reads them
/// ([`LibraryCall`]): one entry per argument, `None` for one of unknown type. `None` when the
/// call site does not say how many arguments it passes.
pub(super) fn call_arg_texts(
    index: &Workspace,
    registry: &Registry,
    call: &IndexedCall,
    which: ArgTexts,
) -> Option<Vec<Option<String>>> {
    let count = usize::try_from(call.arg_count?).ok()?;
    let types = call.arg_types();
    if types.is_empty() {
        return Some(vec![None; count]);
    }
    let scope = (call.file_id, call.enclosing_callable, call.span);
    let mut out = Vec::with_capacity(types.len());
    for (position, entry) in types.iter().enumerate() {
        let Some(text) = entry.as_deref() else {
            out.push(None);
            continue;
        };
        if is_bare_lambda_arg(text) {
            let returned = (which == ArgTexts::Full
                || matches!(which, ArgTexts::Without(own) if own != position))
            .then(|| {
                let arg_index = u32::try_from(position).ok()?;
                lambda_result_text(index, registry, call, arg_index)
            })
            .flatten();
            out.push(Some(returned.map_or_else(
                || text.to_owned(),
                |result| format!("{text}{LAMBDA_RESULT}{result}"),
            )));
        } else if let Some(chain) = text.strip_prefix(ARG_EXPR_PREFIX) {
            out.push(if which == ArgTexts::Written {
                None
            } else {
                typing_argument(call, position, || {
                    array_chain_text(index, registry, scope, chain).or_else(|| {
                        chain_type_text(index, registry, scope, chain).map(|(_, ty)| ty)
                    })
                })
            });
        } else {
            out.push(Some(text.to_owned()));
        }
    }
    Some(out)
}

/// Whether a lambda's result is already known, being worked out, or to be worked out now.
enum ResultProbe {
    /// Known from an earlier ask.
    Known(Option<String>),
    /// Being worked out by a caller of this ask: a cycle.
    Open,
    /// Unknown yet; the lambda is now marked as being worked out.
    Miss,
}

/// The type the lambda or method reference passed as argument `arg_index` of `call` returns:
/// the one type every expression it returns has ([`hir::lambda_result_binding`]). Worked out
/// once per workspace and thread, unless the answer hung on what was being resolved around
/// it ([`note_cut`]).
fn lambda_result_text(
    index: &Workspace,
    registry: &Registry,
    call: &IndexedCall,
    arg_index: u32,
) -> Option<String> {
    let key: LambdaKey = (
        call.file_id,
        call.span.start_byte,
        call.span.end_byte,
        arg_index,
    );
    let epoch = index.lookup_memo_epoch;
    let recording = dep::is_recording();
    let probe = LAMBDA_RESULTS.with_borrow_mut(|memo| {
        if memo.epoch != epoch {
            memo.epoch = epoch;
            memo.known.clear();
            memo.open.clear();
        }
        if let Some((found, deps)) = memo.known.get(&key) {
            if !recording {
                return ResultProbe::Known(found.clone());
            }
            if let Some(saved) = *deps
                && dep::replay_slab(epoch, saved)
            {
                return ResultProbe::Known(found.clone());
            }
        }
        if memo.open.contains(&key) {
            return ResultProbe::Open;
        }
        memo.open.push(key);
        ResultProbe::Miss
    });
    match probe {
        ResultProbe::Known(found) => return found,
        ResultProbe::Open => {
            note_cut();
            return None;
        }
        ResultProbe::Miss => {}
    }
    let cut_before = CUT.replace(false);
    let mark = (epoch != 0).then(dep::begin_memo_frame).flatten();
    let found = nested(|| returned_text(index, registry, call, arg_index));
    let deps = (epoch != 0)
        .then(|| dep::finish_memo_frame_slab(epoch, mark))
        .flatten();
    let cut = CUT.replace(cut_before);
    if cut {
        note_cut();
    }
    LAMBDA_RESULTS.with_borrow_mut(|memo| {
        if memo.epoch != epoch {
            return;
        }
        let _: Option<LambdaKey> = memo.open.pop();
        if epoch != 0 && !cut {
            drop(memo.known.insert(key, (found.clone(), deps)));
        }
    });
    found
}

/// [`lambda_result_text`], worked out.
fn returned_text(
    index: &Workspace,
    registry: &Registry,
    call: &IndexedCall,
    arg_index: u32,
) -> Option<String> {
    let name = hir::lambda_result_binding(call.span, arg_index);
    let mut agreed: Option<String> = None;
    for binding in index.file_bindings_named(call.file_id, &name) {
        let text = match &binding.source {
            BindingSource::ExplicitType { type_name } => type_name.clone(),
            BindingSource::FieldAccess { expr } => {
                chain_type_text(
                    index,
                    registry,
                    (binding.file_id, binding.enclosing_callable, binding.span),
                    expr,
                )?
                .1
            }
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
            } => return None,
        };
        if text == "?" {
            return None;
        }
        match &agreed {
            Some(previous) if *previous != text => return None,
            Some(_) => {}
            None => agreed = Some(text),
        }
    }
    agreed
}

/// The declared type of the parameter of `method` that argument `position` of a call passing
/// `arg_count` arguments is passed for: for an argument a variable-arity parameter collects,
/// its element type, unless the one argument in its place is itself an array.
fn param_text_for<'method>(
    method: &'method IndexedCallable,
    position: usize,
    arg_count: usize,
    arg: &str,
) -> Option<&'method str> {
    let last = method.param_types.len().checked_sub(1)?;
    if !method.is_variadic || position < last {
        return method.param_types.get(position).map(String::as_str);
    }
    let collected = method.param_types.get(last)?.trim();
    let passes_array = arg_count == method.param_types.len() && arg.ends_with("[]");
    if passes_array {
        return Some(collected);
    }
    collected
        .strip_suffix("[]")
        .or_else(|| collected.strip_suffix("..."))
        .map(str::trim)
}

/// What the function type of the workspace functional interface `fi` (written in `file_id`)
/// returns, with the interface's type parameters replaced by `fi`'s arguments: `T` for a
/// `Task<T>` declaring `V run()` as `Task<V>`. `None` when `fi` is no workspace interface with
/// exactly one abstract method.
fn workspace_function_return(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    fi: &str,
) -> Option<String> {
    let ResolvedType::Internal(inner) = super::classify_type_expr(index, registry, file_id, fi)
    else {
        return None;
    };
    let [id] = inner.ids.as_slice() else {
        return None;
    };
    let decl = index.types.get(id.idx())?;
    if decl.fields.iter().any(|field| field.name.is_none()) {
        return None;
    }
    let sam = single_abstract_method(index, *id)?;
    let [raw] = sam.return_types.as_slice() else {
        return None;
    };
    let params: Vec<String> = decl
        .type_params
        .iter()
        .map(|param| type_param_name(param).to_owned())
        .collect();
    let args: Vec<(FileId, String)> = written_type_args(file_id, fi)
        .into_iter()
        .map(|(arg_file, arg)| (arg_file, wildcard_bound(&arg).to_owned()))
        .collect();
    Some(
        match substitute_type_params(raw, sam.file_id, &params, &args) {
            Substitution::Declared(text) | Substitution::Argument(_, text) => text.to_owned(),
            Substitution::Container(text, _) => text,
        },
    )
}

/// The one abstract instance method of the workspace interface `id`, when it is not generic.
pub(crate) fn single_abstract_method(index: &Workspace, id: TypeId) -> Option<&IndexedCallable> {
    dep::record_u32(TableTag::MethodsOfType, id.0);
    let mut abstract_methods = index
        .methods_of_type
        .get(id.idx())
        .into_iter()
        .flatten()
        .filter_map(|&method_sym| index.type_methods.get(&(id, method_sym)))
        .flatten()
        .filter_map(|cid| index.callables.get(cid.idx()))
        .filter(|method| !method.has_body && !method.is_static);
    let (Some(sam), None) = (abstract_methods.next(), abstract_methods.next()) else {
        return None;
    };
    sam.type_params.is_empty().then_some(sam)
}

/// Owner type parameters and their instantiated argument types for method parameter substitution.
type OwnerSubst<'subst> = (&'subst [String], &'subst [(FileId, String)]);

/// The type arguments the argument types `args` of a call infer for the type parameters of
/// the generic workspace callable `method` ([`Adapter::infer_type_arguments`]), one per type
/// parameter in order.
fn inferred_type_args(
    index: &Workspace,
    registry: &Registry,
    adapter: &dyn Adapter,
    method: &IndexedCallable,
    args: &[Option<String>],
    owner_subst: Option<OwnerSubst<'_>>,
) -> Vec<Option<String>> {
    let names: Vec<&str> = method
        .type_params
        .iter()
        .map(|param| type_param_name(param))
        .collect();
    let mut owned: Vec<(String, String)> = Vec::new();
    for (position, arg) in args.iter().enumerate() {
        let Some(text) = arg.as_deref() else {
            continue;
        };
        let Some(raw_param) = param_text_for(method, position, args.len(), text) else {
            continue;
        };
        let param: Cow<'_, str> = if let Some((owner_params, owner_args)) = owner_subst
            && !owner_params.is_empty()
            && !owner_args.is_empty()
        {
            let mut substituted = raw_param.to_owned();
            for (owner_param, (_, arg_text)) in owner_params.iter().zip(owner_args.iter()) {
                if !arg_text.is_empty()
                    && let Cow::Owned(next) =
                        replace_type_ident(&substituted, type_param_name(owner_param), arg_text)
                {
                    substituted = next;
                }
            }
            Cow::Owned(substituted)
        } else {
            Cow::Borrowed(raw_param)
        };
        // A lambda passed for a workspace functional interface returns what that interface's
        // function type does; a library interface's function type is the adapter's to read.
        let returned = lambda_arg_result(text);
        if let Some(result) = returned
            && let Some(function_return) =
                workspace_function_return(index, registry, method.file_id, &param)
        {
            owned.push((function_return, result.to_owned()));
        } else {
            owned.push((wildcard_bound(&param).to_owned(), text.to_owned()));
        }
    }
    let pairs: Vec<(&str, &str)> = owned
        .iter()
        .map(|(param, arg)| (param.as_str(), arg.as_str()))
        .collect();
    let mut inferred = adapter.infer_type_arguments(&names, &pairs);
    inferred.resize(names.len(), None);
    inferred
}

/// The step `step` (a call written after `before` inside `call_span`) of a chain on a value
/// of the workspace type `inner`, rewritten with the type arguments its arguments infer for
/// the generic method it calls: `first<com/acme/Pet>()` for `first(pets)` with `<T> T
/// first(List<T> xs)`. A type parameter nothing fixes is written as its declared bound, or
/// `?`. Of several overloads, the one the call resolves to by its argument types is read.
/// `None` when the step writes its own type arguments, when no overload the call may bind to
/// is generic or one is not, when the overloads infer differently, or when nothing is
/// inferred.
pub(super) fn inferred_call_step(
    index: &Workspace,
    registry: &Registry,
    (file_id, call_span): (FileId, Span),
    inner: &InternalType,
    (before, step): (&str, &str),
) -> Option<String> {
    if !step.ends_with("()") || step.contains('<') {
        return None;
    }
    let name = trim_fast(step.strip_suffix("()")?);
    let generic: Vec<&IndexedCallable> = owner_methods(index, &inner.name, &inner.ids, name)
        .into_iter()
        .filter_map(|cid| index.callables.get(cid.idx()))
        .collect();
    if !generic.iter().any(|method| !method.type_params.is_empty()) {
        return None;
    }
    let adapter = adapter_of(index, registry, file_id).filter(|adapter| infers(*adapter))?;
    let link = chain_link_call(index, (file_id, call_span), (before, name))?;
    let arg_count = link.arg_count?;
    let mut candidates: Vec<&IndexedCallable> = generic
        .into_iter()
        .filter(|method| method.accepts_arg_count(arg_count))
        .collect();
    nested(|| {
        // Of several overloads, the one the call's argument types settle on.
        if candidates.len() > 1
            && let Some(chosen) = sole_certain_target(index, registry, link)
            && let Some(method) = candidates.iter().find(|method| method.id == chosen)
        {
            candidates = vec![*method];
        }
        if candidates.is_empty()
            || candidates
                .iter()
                .any(|method| method.type_params.is_empty())
        {
            return None;
        }
        let args = call_arg_texts(index, registry, link, ArgTexts::Full)?;
        let owner_params = if inner.type_args.is_empty() {
            Vec::new()
        } else {
            owner_type_params(index, &inner.name, &inner.ids)
        };
        let owner_subst = (!owner_params.is_empty() && !inner.type_args.is_empty())
            .then_some((owner_params.as_slice(), inner.type_args.as_slice()));
        let mut agreed: Option<Vec<String>> = None;
        for method in candidates {
            let inferred = inferred_type_args(index, registry, adapter, method, &args, owner_subst);
            if inferred.iter().all(Option::is_none) {
                return None;
            }
            let written: Vec<String> = inferred
                .into_iter()
                .zip(&method.type_params)
                .map(|(arg, param)| {
                    arg.or_else(|| type_param_constraint(param).map(str::to_owned))
                        .unwrap_or_else(|| "?".to_owned())
                })
                .collect();
            match &agreed {
                Some(previous) if *previous != written => return None,
                Some(_) => {}
                None => agreed = Some(written),
            }
        }
        agreed.map(|written| format!("{name}<{}>()", written.join(", ")))
    })
}

/// The declared type text of the member `step` of the workspace type `inner`, as
/// [`internal_member_text`] found it (`found`), with the type parameters of the generic
/// method `step` calls replaced by the type arguments `step` writes (or
/// [`inferred_call_step`] wrote for it).
pub(super) fn with_method_type_args(
    index: &Workspace,
    inner: &InternalType,
    (step, arity): (&str, Option<u32>),
    found: (FileId, String),
) -> (FileId, String) {
    if !step.ends_with(')') || !step.contains('<') {
        return found;
    }
    let Some(name) = step.split(['(', '<']).next().map(trim_fast) else {
        return found;
    };
    let (decl_file, text) = found;
    let args = written_type_args(decl_file, step);
    let params = method_type_params(index, &inner.ids, name, arity);
    if args.is_empty() || args.len() != params.len() {
        return (decl_file, text);
    }
    let mut replaced = text;
    for (param, (_, arg)) in params.iter().zip(&args) {
        if let Cow::Owned(next) = replace_type_ident(&replaced, type_param_name(param), arg) {
            replaced = next;
        }
    }
    (decl_file, replaced)
}

/// The declared type text of the parameter of the generic workspace callable `method` that
/// argument `arg_index` of `call` (a lambda) is passed for, with the method's type parameters
/// replaced by what the call's other arguments infer for them: `Function<com/acme/Pet, R>`
/// for the lambda of `apply(pet, p -> ..)` with `<A, R> R apply(A a, Function<A, R> f)`.
/// A type parameter nothing fixes stays in the text.
pub(super) fn inferred_param_text(
    index: &Workspace,
    registry: &Registry,
    call: &IndexedCall,
    method: &IndexedCallable,
    arg_index: u32,
) -> Option<(FileId, String)> {
    if method.type_params.is_empty() {
        return None;
    }
    let adapter = adapter_of(index, registry, call.file_id).filter(|adapter| infers(*adapter))?;
    let position = usize::try_from(arg_index).ok()?;
    nested(|| {
        let args = call_arg_texts(index, registry, call, ArgTexts::Without(position))?;
        let raw = param_text_for(method, position, args.len(), hir::LAMBDA_ARG)?;
        let inferred = inferred_type_args(index, registry, adapter, method, &args, None);
        let mut text = wildcard_bound(raw).to_owned();
        let mut any = false;
        for (param, arg) in method.type_params.iter().zip(&inferred) {
            if let Some(bound) = arg
                && let Cow::Owned(next) = replace_type_ident(&text, type_param_name(param), bound)
            {
                text = next;
                any = true;
            }
        }
        any.then_some((method.file_id, text))
    })
}

/// The declared type of the parameter that argument `arg_index` of the library call `call`
/// (on the receiver chain `receiver`) is passed for ([`Adapter::library_param_type`]), as seen
/// from the receiver's type arguments, the call's other arguments (`which` of them) and its
/// expected type. `None` when the receiver is no library value the adapter has data on.
fn library_param_text(
    index: &Workspace,
    registry: &Registry,
    call: &IndexedCall,
    (receiver, arg_index): (&str, usize),
    which: ArgTexts,
) -> Option<String> {
    let scope = (call.file_id, call.enclosing_callable, call.span);
    let adapter = adapter_of(index, registry, call.file_id)?;
    let (
        ResolvedType::External {
            is_stdlib: true,
            origin,
            member: None,
        },
        declared,
    ) = chain_type(index, registry, scope, receiver)?
    else {
        return None;
    };
    let receiver_type = declared
        .as_ref()
        .map_or(origin.as_str(), |(_, text)| text.as_str());
    let mut owned = call_arg_texts(index, registry, call, which)?;
    // The argument asked about says nothing of its own parameter.
    if let Some(own) = owned.get_mut(arg_index)
        && !own.as_deref().is_some_and(is_bare_lambda_arg)
    {
        *own = None;
    }
    let arg_types: Vec<Option<&str>> = owned.iter().map(Option::as_deref).collect();
    let expected = expected_type(index, registry, call);
    adapter.library_param_type(
        LibraryCall {
            owner: &origin,
            receiver_type,
            method: &call.callee,
            arg_types: &arg_types,
            expected: expected.as_deref(),
        },
        arg_index,
    )
}

/// The type the result of `call` must have where it is written, when `call` is an argument
/// of another call whose parameter there is known: `Collector<Pet, ?, ?>` for
/// `Collectors.toMap(..)` inside `pets.stream().collect(..)`. The enclosing call is the
/// innermost one that records `call`'s chain as an argument; its parameter is a library
/// method's ([`Adapter::library_param_type`]) or the one type every workspace overload the
/// call may bind to declares.
fn expected_type(index: &Workspace, registry: &Registry, call: &IndexedCall) -> Option<String> {
    let qualifier = call.qualifier.as_deref().map(str::trim)?;
    let written = format!("{ARG_EXPR_PREFIX}{qualifier}.{}", call.callee);
    let caller = index.callables.get(call.enclosing_callable?.idx())?;
    let (outer, position) = index
        .calls_in_byte_range(call.file_id, caller.span.start_byte, call.span.start_byte)
        .iter()
        .filter_map(|&(_, idx)| index.calls.get(idx))
        .filter(|other| {
            other.span.end_byte >= call.span.end_byte
                && other.span != call.span
                && !other.function_reference
        })
        .filter_map(|other| {
            let position = other.arg_types().iter().position(|entry| {
                entry.as_deref().is_some_and(|text| {
                    text.strip_prefix(written.as_str())
                        .is_some_and(|rest| rest.starts_with(['(', '<']))
                })
            })?;
            Some((other, position))
        })
        .min_by_key(|(other, _)| other.span.end_byte.saturating_sub(other.span.start_byte))?;
    let receiver = outer.qualifier.as_deref().map(str::trim)?;
    nested(|| {
        match resolve_expr_type(
            index,
            registry,
            outer.file_id,
            outer.enclosing_callable,
            outer.span,
            receiver,
            0,
        ) {
            ResolvedType::Internal(inner) => {
                workspace_param_text(index, outer, &inner, u32::try_from(position).ok()?)
            }
            ResolvedType::External {
                is_stdlib: true,
                origin: _,
                member: None,
            } => library_param_text(
                index,
                registry,
                outer,
                (receiver, position),
                ArgTexts::Written,
            ),
            ResolvedType::External {
                is_stdlib: _,
                origin: _,
                member: _,
            }
            | ResolvedType::Package(_)
            | ResolvedType::Builtin
            | ResolvedType::InterfaceLiteral(_)
            | ResolvedType::Union(_)
            | ResolvedType::Unknown => None,
        }
    })
}

/// The declared type of parameter `arg_index` of the workspace method `call` runs on a value
/// of type `inner`: the one text every overload accepting the call's argument count
/// declares, free of type parameters.
fn workspace_param_text(
    index: &Workspace,
    call: &IndexedCall,
    inner: &InternalType,
    arg_index: u32,
) -> Option<String> {
    let arg_count = call.arg_count?;
    let owner_params = if inner.type_args.is_empty() {
        Vec::new()
    } else {
        owner_type_params(index, &inner.name, &inner.ids)
    };
    let mut agreed: Option<String> = None;
    for method in owner_methods(index, &inner.name, &inner.ids, &call.callee)
        .into_iter()
        .filter_map(|cid| index.callables.get(cid.idx()))
        .filter(|method| method.accepts_arg_count(arg_count))
    {
        let (_, text) =
            method_param_text(index, method, arg_index, &owner_params, &inner.type_args)?;
        match &agreed {
            Some(previous) if *previous != text => return None,
            Some(_) => {}
            None => agreed = Some(text),
        }
    }
    agreed
}

/// The declared type text of parameter `param_index` of the lambda passed as argument
/// `arg_index` of the library call `call` on the receiver chain `receiver`: read off the
/// functional interface the argument is passed for ([`library_param_text`]), so `o` of
/// `pets.stream().map(Pet::getOwner).map(o -> ..)` is an `Owner`.
pub(super) fn library_lambda_param(
    index: &Workspace,
    registry: &Registry,
    call: &IndexedCall,
    receiver: &str,
    (arg_index, param_index): (u32, u32),
) -> Option<(FileId, String)> {
    nested(|| {
        let position = usize::try_from(arg_index).ok()?;
        let functional = library_param_text(
            index,
            registry,
            call,
            (receiver, position),
            ArgTexts::Without(position),
        )?;
        let adapter = adapter_of(index, registry, call.file_id)?;
        adapter
            .library_lambda_param(
                LambdaTarget::Functional {
                    type_text: &functional,
                },
                param_index,
            )
            .map(|text| (call.file_id, text))
            .or_else(|| functional_param(index, registry, call.file_id, &functional, param_index))
    })
}
