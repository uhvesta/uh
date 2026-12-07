//! Opaque external values: where the untyped receiver of a call came from.
//!
//! A method call whose receiver has no inferred type is only a workspace failure when the
//! workspace is what hides the type (an untyped parameter, a dynamic value). When the receiver
//! is a value external code produced (`re.compile(p).match(s)`, `mockMvc.perform(..)
//! .andExpect(..)`, `codecs.UniversalDecoder()` on a package variable set by a third-party
//! call), no source in the workspace could type it: the call is a step of an *opaque external
//! chain*, recorded in [`ResolutionOutput::opaque`] under the boundary the chain starts at
//! (its *head*), and is no unresolved call.
//!
//! [`receiver`] walks the receiver expression step by step, asking the type layer for the type
//! of each prefix. The first step the type layer cannot type on an external value is the head;
//! everything after it is opaque, through further calls, fields, indexing, awaits, unwraps and
//! assignment to locals, fields and package variables. The walk also collects the workspace
//! types that *flowed into* the external code (an argument's type, a type argument or class
//! literal, the type arguments of the receiver's declared type): when the call's method is
//! declared on one of them, [`emit`] adds a [`PossibleReason::ExternalPassthrough`] edge
//! (`verify(repo).findByName()` may run `PetRepo.findByName`).
//!
//! Two more values are external code's: a parameter of a callback handed to a third-party
//! call (`test("x", t => t.is(a, b))`: the library supplies `t`; the standard library's
//! callbacks mostly get back what the call was given, so theirs only gain edges to the types
//! that flowed in), and the result of calling a name
//! nothing declares or imports where the language's runtime provides such names as globals
//! (`describe(..)`, `expect(x).toBe(y)`: [`callee`]). No module can be named for such a global,
//! so its head is `` global `describe` `` and no boundary id.

use super::{
    BindingSource, CallableId, ExternalKind, FileId, IndexedCall, MethodLookup, OpaqueChain,
    PROVIDED_ORIGIN, PackageValues, PossibleReason, Registry, ResolutionOutput, ResolvedType, Span,
    TYPE_LOST_IN_STDLIB, TypeId, TypeLookup, Workspace, call_adapter, declared_type_text,
    emit_overload_set, external_boundary_name, find_binding_in_scope, imported_module_binding_expr,
    is_element_accessor, is_generic_wrapper, matching_close, push_unresolved, resolve_call,
    resolve_path_or_expr_type, resolve_qualified_or_method, returns_view,
};
use crate::types::{classify_type_expr, defines_global};
use uhdiff_index::{import_local_name, split_top_level_commas};

/// Binding assignments followed from a receiver's root name before giving up.
const MAX_DEPTH: u8 = 6;
/// Steps of one receiver chain walked before giving up.
const MAX_STEPS: usize = 32;
/// Workspace types declaring the called method above which no passthrough edge is added: the
/// more types flowed in, the less the method's name says about which one it runs on.
const MAX_FLOW_TYPES: usize = 4;
/// Passthrough edges of one call (overloads and overrides included) above which none is added.
const MAX_FLOW_EDGES: usize = 12;

/// An opaque external value: what [`receiver`] found a call's untyped receiver to be.
#[derive(Debug, Clone, PartialEq, Eq)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent facts about one value, each read on its own"
)]
pub(super) struct Opaque {
    /// Whether the chain starts in the standard library (a gap of the adapter's type table)
    /// rather than in third-party code.
    is_stdlib: bool,
    /// Boundary id of the chain's head: the last step whose receiver had a type.
    head: String,
    /// Workspace types that flowed into the external code along the chain, sorted.
    flows: Vec<TypeId>,
    /// Methods called on the opaque value along the chain so far (the head's included).
    fluent: Vec<String>,
    /// Whether something the walk could not inspect flowed in (an argument of unknown type):
    /// an element taken out of the value may then be a workspace value after all.
    blind: bool,
    /// Whether the chain starts at a generic wrapper ([`is_generic_wrapper`]: `Optional`,
    /// `Arc`, `Box`), whose methods hand back, or run on, what was put into it.
    transparent: bool,
    /// Whether a third-party value flowed in as an argument (`collect(toImmutableMap(..))`):
    /// what a standard-library step leaves untyped may then be of that library's making.
    foreign: bool,
    /// Whether the value is one the standard library hands to a callback (an option's
    /// content, a collection's element): most likely a workspace value, so only a method that
    /// a type which flowed in declares is evidence, and a call that reaches none is no step
    /// of an opaque chain.
    held: bool,
}

/// One step of a receiver chain: a name with what directly follows it.
#[derive(Debug, Clone, Copy)]
struct Step<'expr> {
    /// The step's name (`perform`, `os`, `com/acme/Pet`).
    name: &'expr str,
    /// Byte offset in the chain where the step's text ends (the prefix through this step).
    end: usize,
    /// Byte offset in the chain where the previous step's text ends.
    prev_end: usize,
    /// Text between the call parentheses when the step is called (empty where the language
    /// writes chain links without their arguments).
    call: Option<&'expr str>,
    /// Type argument text (`<Pet>`, Go `[int, Pet]`) written on the step.
    type_args: Option<&'expr str>,
    /// Whether the step takes an element or unwraps (`[0]`, `#elem`).
    element: bool,
}

/// Where a walk stands after a step.
enum State {
    /// A value, module or type of an external origin, typed by the type layer.
    External {
        /// Whether the origin is the standard library's.
        is_stdlib: bool,
        /// The external module (or type).
        origin: String,
        /// Member path within the origin.
        member: Option<String>,
    },
    /// Anything else the type layer typed.
    Typed(ResolvedType),
    /// An opaque external value.
    Opaque(Opaque),
}

/// The file, enclosing callable and span an expression is evaluated at.
type Site = (FileId, Option<CallableId>, Span);

/// Shared inputs of a walk.
struct Walk<'run> {
    /// The workspace.
    index: &'run Workspace,
    /// Language adapters.
    registry: &'run Registry,
    /// The call whose receiver is walked (names boundary ids like its own boundaries).
    call: &'run IndexedCall,
}

/// The opaque external value `qualifier`, the untyped receiver of `call`, is; `None` when
/// the receiver is not provably a value external code produced.
pub(super) fn receiver(
    index: &Workspace,
    registry: &Registry,
    call: &IndexedCall,
    caller_id: CallableId,
    qualifier: &str,
) -> Option<Opaque> {
    let walk = Walk {
        index,
        registry,
        call,
    };
    let mut found = walk.origin((call.file_id, Some(caller_id), call.span), qualifier, 0)?;
    // A method on a wrapper may be the wrapped value's own.
    if found.transparent && found.blind {
        return None;
    }
    found.flows.sort_unstable();
    found.flows.dedup();
    if found.held && reached(index, registry, call, &found).is_empty() {
        return None;
    }
    Some(found)
}

/// The opaque value an untyped receiver chain is when only its external head is known
/// (`origin` and the member path `tail` the chain took from it, arguments dropped): named by
/// the first member of the path.
pub(super) fn from_head(
    index: &Workspace,
    registry: &Registry,
    call: &IndexedCall,
    (is_stdlib, origin, tail): (bool, &str, &str),
) -> Option<Opaque> {
    let language = index
        .files
        .get(call.file_id.idx())
        .map(|file| file.language_id);
    if origin.starts_with('.')
        || origin.starts_with("generated::")
        || language.is_some_and(|lang| {
            index.workspace_module_package(lang, origin).is_some()
                || (lang == "go" && index.generated_extras.is_generated_go_module(origin))
        })
        || index
            .unmapped_workspace_import(call.file_id, origin)
            .is_some()
    {
        return None;
    }
    // The path's first name alone: what follows it in the text (dropped arguments leave
    // operators and punctuation behind) names nothing.
    let first = tail
        .split(['.', ':'])
        .map(str::trim)
        .find(|segment| !segment.is_empty())
        .map_or("", |segment| {
            let end = segment
                .find(|ch: char| !(ch.is_alphanumeric() || matches!(ch, '_' | '$')))
                .unwrap_or(segment.len());
            segment.get(..end).unwrap_or_default()
        });
    if first.is_empty()
        || first.starts_with('#')
        || (language == Some("rust")
            && (tail.contains('^') || !rust_tail_first_is_call(tail, first)))
    {
        return None;
    }
    match global_property(index, registry, call, (origin, None), first, true) {
        GlobalProperty::Workspace => return None,
        GlobalProperty::Runtime(found) => return Some(found),
        GlobalProperty::Boundary => {}
    }
    let (_, target) = external_boundary_name(index, registry, call, origin, None, first);
    // A head the stdlib type surely lacks (`String.missing`) names no API to be opaque about,
    // except in Java where JDK version gaps condense as opaque stdlib chains.
    if is_stdlib
        && language != Some("java")
        && call_adapter(index, registry, call)
            .is_some_and(|adapter| adapter.lacks_stdlib_member(&target))
    {
        return None;
    }
    Some(Opaque {
        is_stdlib,
        head: format!("ext::{}", target.trim_end_matches('.')),
        flows: Vec::new(),
        fluent: Vec::new(),
        blind: true,
        held: false,
        foreign: false,
        transparent: false,
    })
}

/// The opaque value the bare call `call` runs, or `None`: a value external code produced or
/// supplied, called as a function (`done()` for a callback's parameter `done`), or a global
/// the runtime or a test framework provides (`describe(..)`).
pub(super) fn callee(
    index: &Workspace,
    registry: &Registry,
    call: &IndexedCall,
    caller_id: CallableId,
) -> Option<Opaque> {
    let walk = Walk {
        index,
        registry,
        call,
    };
    let site = (call.file_id, Some(caller_id), call.span);
    let found = if find_binding_in_scope(
        index,
        call.file_id,
        Some(caller_id),
        call.span,
        &call.callee,
    )
    .is_some()
    {
        walk.origin(site, &call.callee, 0)?
    } else {
        walk.global(site, &call.callee)?
    };
    // The call runs the value itself. One made from a workspace type or callable
    // (`functools.partial(Serializer, ..)`) may run that: no edge names it, so the call stays
    // the unresolved call through a value it was.
    (!found.held && found.flows.is_empty()).then_some(found)
}

/// The methods `call` may run on the opaque value `found`: per workspace type that flowed
/// into the chain, its methods of the called name that accept the call's arguments. Empty
/// when the name is one the chain already called on the external value, a builtin method's,
/// or declared on more than [`MAX_FLOW_TYPES`] of the types.
fn reached(
    index: &Workspace,
    registry: &Registry,
    call: &IndexedCall,
    found: &Opaque,
) -> Vec<(TypeId, Vec<CallableId>)> {
    if found.flows.is_empty()
        || found.fluent.contains(&call.callee)
        || call_adapter(index, registry, call)
            .is_some_and(|adapter| adapter.is_builtin_method(&call.callee))
    {
        return Vec::new();
    }
    let mut hits: Vec<(TypeId, Vec<CallableId>)> = Vec::new();
    for &id in &found.flows {
        let MethodLookup::Found(mut targets) = index.find_type_methods(&[id], &call.callee, 0)
        else {
            continue;
        };
        if let Some(arg_count) = call.arg_count {
            targets.retain(|cid| {
                index
                    .callables
                    .get(cid.idx())
                    .is_some_and(|callable| callable.accepts_arg_count(arg_count))
            });
        }
        if !targets.is_empty() {
            hits.push((id, targets));
        }
    }
    if hits.len() > MAX_FLOW_TYPES {
        hits.clear();
    }
    hits
}

/// What a call through a property of the runtime's global object is ([`global_property`]).
pub(super) enum GlobalProperty {
    /// Not such a call, or a call of a member the runtime's global object has
    /// (`window.addEventListener(..)`): the boundary its path names.
    Boundary,
    /// The workspace declares the property's name: a workspace value.
    Workspace,
    /// A global the runtime provides, whose type nothing supplies.
    Runtime(Opaque),
}

/// What `call` is when it reaches `callee` through the member path `member` of `origin`
/// and `origin` is the runtime's global object ([`uhdiff_hir::language::Adapter::is_global_object`]),
/// whose properties are the global names: the first name after it decides. `callee` is itself
/// a property the chain goes on from when `chained` (the head of an opaque chain), else the
/// member the call runs.
pub(super) fn global_property(
    index: &Workspace,
    registry: &Registry,
    call: &IndexedCall,
    (origin, member): (&str, Option<&str>),
    callee: &str,
    chained: bool,
) -> GlobalProperty {
    if !call_adapter(index, registry, call).is_some_and(|adapter| adapter.is_global_object(origin))
    {
        return GlobalProperty::Boundary;
    }
    let property = member
        .and_then(|path| {
            path.split(['.', ':'])
                .map(str::trim)
                .find(|name| !name.is_empty())
        })
        .or_else(|| (chained && !callee.is_empty()).then_some(callee));
    if workspace_declares(index, property.unwrap_or(callee)) {
        return GlobalProperty::Workspace;
    }
    property.map_or(GlobalProperty::Boundary, |name| {
        GlobalProperty::Runtime(Opaque {
            is_stdlib: true,
            head: format!("global `{origin}.{name}`"),
            flows: Vec::new(),
            fluent: Vec::new(),
            blind: true,
            held: false,
            foreign: false,
            transparent: false,
        })
    })
}

/// Whether the workspace declares a callable, type or module-level value named `name`.
fn workspace_declares(index: &Workspace, name: &str) -> bool {
    index
        .callables_named(name)
        .is_some_and(|ids| !ids.is_empty())
        || index.types_named(name).is_some_and(|ids| !ids.is_empty())
        || index.globals_named(name).is_some_and(|ids| !ids.is_empty())
        || defines_global(index, name)
}

/// Records `call` as a step of the opaque external chain `found`, with a
/// [`PossibleReason::ExternalPassthrough`] edge to each method of a workspace type that
/// flowed into the chain which the call may run.
///
/// No edge when the method's name is one the chain already called on the external value (a
/// fluent method of the external API matching a workspace method by coincidence), is a
/// builtin method's, or is declared on more than [`MAX_FLOW_TYPES`] of the flowed-in types.
pub(super) fn emit(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    found: &Opaque,
    out: &mut ResolutionOutput,
) {
    // A workspace value whose type a standard-library step lost is no external value: the
    // call is possibly a flowed-in type's method, else unresolved, and never a chain step.
    let lost = lost_in_stdlib(index, registry, call, found);
    if !lost {
        let file = index
            .files
            .get(call.file_id.idx())
            .map_or_else(String::new, |indexed| indexed.rel_path.clone());
        let expression = call.qualifier.as_deref().map_or_else(
            || format!("{}()", call.callee),
            |qual| format!("{qual}.{}()", call.callee),
        );
        out.opaque.push(OpaqueChain {
            file,
            line: call.span.start_line,
            expression,
            head: found.head.clone(),
            kind: if found.is_stdlib {
                ExternalKind::Stdlib
            } else {
                ExternalKind::Dependency
            },
            calls: 1,
        });
    }
    let (edge_start, ext_start, unres_start) =
        (out.edges.len(), out.externals.len(), out.unresolved.len());
    for (id, targets) in &reached(index, registry, call, found) {
        emit_overload_set(index, registry, caller_id, call, &[*id], targets, out);
    }
    out.externals.truncate(ext_start);
    out.unresolved.truncate(unres_start);
    if out.edges.len().saturating_sub(edge_start) > MAX_FLOW_EDGES {
        out.edges.truncate(edge_start);
    }
    for edge in out.edges.get_mut(edge_start..).into_iter().flatten() {
        edge.possible = Some(PossibleReason::ExternalPassthrough);
    }
    if lost && out.edges.len() == edge_start {
        let step = found.head.strip_prefix("ext::").unwrap_or(&found.head);
        push_unresolved(index, call, &format!("{TYPE_LOST_IN_STDLIB} `{step}`"), out);
    }
}

/// Records a standard-library gap call (`target` absent from the adapter's stdlib
/// signature table) as an [`ExternalKind::Stdlib`] step of an opaque chain.
pub(super) fn emit_stdlib_gap(
    index: &Workspace,
    registry: &Registry,
    caller_id: CallableId,
    call: &IndexedCall,
    target: &str,
    out: &mut ResolutionOutput,
) {
    let found = Opaque {
        is_stdlib: true,
        head: format!("ext::{}", target.trim_end_matches('.')),
        flows: Vec::new(),
        fluent: Vec::new(),
        blind: false,
        held: false,
        foreign: false,
        transparent: false,
    };
    emit(index, registry, caller_id, call, &found, out);
}

/// Whether the opaque value `found` is no external value after all: its chain is headed at
/// a standard-library member whose untyped result is a value that flowed in
/// ([`uhdiff_hir::language::Adapter::stdlib_result_is_input`]: `Optional<T>.get()`,
/// `Stream<T>.map(f)`), a workspace type flowed into the chain, and no third-party value was
/// passed in (whose type may be what is lost: `collect(toImmutableMap(..))`). A chain is an
/// opaque external one only when no workspace type is known to have flowed through it; with
/// none, an untyped standard-library result is taken for the library's own
/// (`Class.forName(n).getConstructor().newInstance()`).
fn lost_in_stdlib(
    index: &Workspace,
    registry: &Registry,
    call: &IndexedCall,
    found: &Opaque,
) -> bool {
    found.is_stdlib
        && !found.foreign
        && !found.flows.is_empty()
        && found.head.strip_prefix("ext::").is_some_and(|target| {
            call_adapter(index, registry, call)
                .is_some_and(|adapter| adapter.stdlib_result_is_input(target))
        })
}

impl Walk<'_> {
    /// The type the type layer gives `expr` at `site`.
    fn type_of(&self, (file_id, caller, span): Site, expr: &str) -> ResolvedType {
        resolve_path_or_expr_type(
            self.index,
            self.registry,
            file_id,
            caller,
            span,
            expr,
            false,
        )
    }

    /// The opaque value `raw` evaluates to at `site`, or `None`.
    fn origin(&self, site: Site, raw: &str, depth: u8) -> Option<Opaque> {
        match self.walk(site, raw, depth)? {
            State::Opaque(found) => Some(found),
            State::External {
                is_stdlib: _,
                origin: _,
                member: _,
            }
            | State::Typed(_) => None,
        }
    }

    /// What `raw` evaluates to at `site`: where the walk stands after its last step.
    fn walk(&self, site: Site, raw: &str, depth: u8) -> Option<State> {
        if depth > MAX_DEPTH {
            return None;
        }
        let chain = peel(raw);
        let steps = split_steps(chain)?;
        let (first, rest) = steps.split_first()?;
        let root_name = first.name.rsplit(['/', '$']).next().unwrap_or(first.name);
        // What flowed into the typed external steps before the head.
        let mut carried = Opaque {
            is_stdlib: false,
            head: String::new(),
            flows: Vec::new(),
            fluent: Vec::new(),
            blind: false,
            held: false,
            foreign: false,
            transparent: is_generic_wrapper(root_name),
        };
        let mut state = self.root(site, chain, first, depth)?;
        // The type arguments of an external root value's declared type (`List<Pet> ps`)
        // flowed into every step after it.
        if matches!(
            state,
            State::External {
                is_stdlib: _,
                origin: _,
                member: _,
            }
        ) && first.call.is_none()
            && let Some((decl_file, text)) = chain
                .get(..first.end)
                .and_then(|root| declared_type_text(self.index, self.registry, site, root, 0))
        {
            self.type_tokens(decl_file, &text, &mut carried.flows);
        }
        if let (
            State::External {
                is_stdlib: _,
                origin: _,
                member: _,
            },
            Some(args),
        ) = (&state, first.call)
        {
            self.inputs(site, "", first.name, args, &mut carried);
        }
        for step in rest {
            let prefix = chain.get(..step.end)?;
            let before = chain.get(..step.prev_end)?;
            state = match state {
                State::Opaque(mut found) => {
                    self.pass(site, before, step, &mut found)?;
                    State::Opaque(found)
                }
                State::External {
                    is_stdlib,
                    origin,
                    member,
                } => {
                    let typed = self.type_of(site, prefix);
                    if matches!(typed, ResolvedType::Unknown) {
                        let mut found = self.head(
                            site,
                            before,
                            step,
                            (is_stdlib, &origin, member.as_deref()),
                            &carried,
                        )?;
                        found.transparent |= carried.transparent;
                        State::Opaque(found)
                    } else {
                        if let Some(text) = step.type_args {
                            self.type_tokens(site.0, text, &mut carried.flows);
                        }
                        if let Some(args) = step.call {
                            self.inputs(site, before, step.name, args, &mut carried);
                        }
                        state_of(typed)
                    }
                }
                State::Typed(receiver_type) => {
                    let typed = self.type_of(site, prefix);
                    if matches!(typed, ResolvedType::Unknown) {
                        State::Opaque(self.inherited(site, before, step, &receiver_type)?)
                    } else {
                        state_of(typed)
                    }
                }
            };
        }
        Some(state)
    }

    /// The state after a chain's first step.
    fn root(&self, site: Site, chain: &str, first: &Step<'_>, depth: u8) -> Option<State> {
        let prefix = chain.get(..first.end)?;
        let typed = self.type_of(site, prefix);
        if !matches!(typed, ResolvedType::Unknown) {
            return Some(state_of(typed));
        }
        if first.call.is_some() {
            // A call of an imported external function the type table has no row for.
            let ResolvedType::External {
                is_stdlib,
                origin,
                member,
            } = self.type_of(site, first.name)
            else {
                // A call of a global the runtime provides.
                let mut found = self.global(site, first.name)?;
                self.pass(site, "", first, &mut found)?;
                return Some(State::Opaque(found));
            };
            // An imported name is the function itself (a default import), named as its own
            // call's boundary is.
            let imported = self
                .index
                .files
                .get(site.0.idx())
                .filter(|file| {
                    file.imports
                        .iter()
                        .any(|import| import_local_name(import) == first.name)
                })
                .map_or("", |_| first.name);
            let (member_path, callee) = member.as_deref().map_or((None, imported), |path| {
                path.rsplit_once('.')
                    .map_or((None, path), |(owner, name)| (Some(owner), name))
            });
            let mut found = self.opaque_at(is_stdlib, &origin, member_path, callee)?;
            found.transparent |= is_generic_wrapper(callee);
            // The call site names the function itself, whatever alias the chain spells.
            let named = Step {
                name: if callee.is_empty() {
                    first.name
                } else {
                    callee
                },
                ..*first
            };
            self.pass(site, "", &named, &mut found)?;
            return Some(State::Opaque(found));
        }
        // A name: what it was assigned from.
        let (bound, takes_element) = self.bound(site, first.name, depth)?;
        match bound {
            State::Opaque(mut found) => {
                if (takes_element || first.element) && found.blind {
                    return None;
                }
                // The chain's own calls on the value are not those the binding was made by.
                found.fluent.clear();
                Some(State::Opaque(found))
            }
            // A value of a known external type: the chain's next step is typed from it.
            external @ State::External {
                is_stdlib: _,
                origin: _,
                member: _,
            } if !takes_element && !first.element => Some(external),
            State::External {
                is_stdlib: _,
                origin: _,
                member: _,
            }
            | State::Typed(_) => None,
        }
    }

    /// What the name `name` was bound to at `site` (the walk state of the expression it was
    /// assigned from, or of the external code that supplies it), and whether the name is an
    /// element of that value. `None` when the binding says nothing of an external origin.
    fn bound(&self, site: Site, name: &str, depth: u8) -> Option<(State, bool)> {
        let (file_id, caller, span) = site;
        let bound =
            if let Some(binding) = find_binding_in_scope(self.index, file_id, caller, span, name) {
                let at = (binding.file_id, binding.enclosing_callable, binding.span);
                match &binding.source {
                    BindingSource::CallReturn {
                        expr,
                        return_index: _,
                    }
                    | BindingSource::FieldAccess { expr }
                    | BindingSource::Alias { target: expr } => {
                        (self.walk(at, expr, depth.saturating_add(1))?, false)
                    }
                    BindingSource::CollectionElem { collection: expr }
                    | BindingSource::CollectionKey { collection: expr } => {
                        (self.walk(at, expr, depth.saturating_add(1))?, true)
                    }
                    BindingSource::LambdaParam {
                        call: Some(host),
                        arg_index,
                        param_index: _,
                        declared: _,
                    } => {
                        let found =
                            self.callback_param(site, binding.file_id, (*host, *arg_index), depth)?;
                        (State::Opaque(found), false)
                    }
                    BindingSource::LambdaParam {
                        call: None,
                        arg_index: _,
                        param_index: _,
                        declared: Some(fi),
                    } => {
                        let ResolvedType::External {
                            is_stdlib,
                            origin,
                            member,
                        } = classify_type_expr(self.index, self.registry, binding.file_id, fi)
                        else {
                            return None;
                        };
                        let (_, target) = external_boundary_name(
                            self.index,
                            self.registry,
                            self.call,
                            &origin,
                            member.as_deref(),
                            "",
                        );
                        let head = format!("ext::{}", target.trim_end_matches('.'));
                        let mut flows = Vec::new();
                        self.type_tokens(binding.file_id, fi, &mut flows);
                        (
                            State::Opaque(Opaque {
                                is_stdlib,
                                head,
                                flows,
                                fluent: Vec::new(),
                                blind: false,
                                held: is_stdlib,
                                foreign: false,
                                transparent: false,
                            }),
                            false,
                        )
                    }
                    BindingSource::ExplicitType { type_name: _ }
                    | BindingSource::OrFallback {
                        declared: _,
                        fallback: _,
                    }
                    | BindingSource::Merged { targets: _ }
                    | BindingSource::FunctionValue { target: _ }
                    | BindingSource::LambdaParam {
                        call: None,
                        arg_index: _,
                        param_index: _,
                        declared: None,
                    } => return None,
                }
            } else {
                // A name nothing binds is not taken for a runtime global here (`$.ajax(..)`): a
                // local the adapter did not bind (a `catch` parameter) reads the same.
                let (target_file, target_span, expr) =
                    imported_module_binding_expr(self.index, file_id, name)?;
                let at = (target_file, None, target_span);
                (self.walk(at, &expr, depth.saturating_add(1))?, false)
            };
        Some(bound)
    }

    /// The opaque value a parameter of a callback is when the call the callback is argument
    /// `arg_index` of (at `host_span` in `file_id`) runs external code only, which then
    /// supplies the parameter: headed where that call is.
    ///
    /// `None` when the call runs workspace code (its signature types the parameter), or when
    /// it may hand the callback one of its own inputs that the walk could not inspect
    /// (`each(items, item => ..)` for untyped `items`: a workspace value, untyped for a
    /// workspace reason).
    fn callback_param(
        &self,
        (used_file, _, used): Site,
        file_id: FileId,
        (host_span, arg_index): (Span, u32),
        depth: u8,
    ) -> Option<Opaque> {
        // The parameter is used within the callback, so within the call: each call a walk
        // follows from here is strictly wider than the last.
        if depth > MAX_DEPTH
            || used_file != file_id
            || used == host_span
            || used.start_byte < host_span.start_byte
            || used.end_byte > host_span.end_byte
        {
            return None;
        }
        let host = self
            .index
            .calls_at_start(file_id, host_span.start_byte)
            .iter()
            .filter_map(|&(_, idx)| self.index.calls.get(idx))
            .find(|site_call| {
                site_call.span == host_span
                    && !site_call.is_property_access
                    && !site_call.function_reference
            })?;
        if self.index.runs_workspace_trait_method(&host.callee) {
            return None;
        }
        let host_site = (host.file_id, host.enclosing_callable, host.span);
        let before = host.qualifier.as_deref().map_or("", str::trim);
        let hands_back = hands_inputs_to_callback(&host.callee);
        // A method of an opaque value: the chain goes on into the callback.
        let receiver = if before.is_empty() {
            None
        } else {
            self.origin(host_site, before, depth.saturating_add(1))
        };
        let mut found = if let Some(mut found) = receiver {
            if found.blind && hands_back {
                return None;
            }
            found.fluent.clear();
            found
        } else {
            let mut scratch = ResolutionOutput::default();
            resolve_call(
                self.index,
                self.registry,
                host,
                &PackageValues::default(),
                &mut scratch,
            );
            if !scratch.edges.is_empty() || !scratch.unresolved.is_empty() {
                return None;
            }
            let (is_stdlib, head) = match (scratch.externals.first(), scratch.opaque.first()) {
                (Some(hit), _)
                    if !matches!(hit.kind, ExternalKind::Generated)
                        && hit.origin != PROVIDED_ORIGIN =>
                {
                    (hit.kind == ExternalKind::Stdlib, hit.id.clone())
                }
                (None, Some(chain)) => (chain.kind == ExternalKind::Stdlib, chain.head.clone()),
                (Some(_) | None, _) => return None,
            };
            let mut found = Opaque {
                is_stdlib,
                head,
                flows: Vec::new(),
                fluent: Vec::new(),
                blind: false,
                held: false,
                foreign: false,
                transparent: false,
            };
            let on_value = !before.is_empty()
                && (before.contains('(') || self.receiver_is_value(host_site, before));
            // The type arguments of the receiver's declared type (`List<Pet>`).
            if let Some((decl_file, text)) =
                declared_type_text(self.index, self.registry, host_site, before, 0)
                    .filter(|_| !before.is_empty())
            {
                self.type_tokens(decl_file, &text, &mut found.flows);
            } else if on_value {
                found.blind = true;
            } else {
                // A function of a module or type: only its arguments flow in.
            }
            found
        };
        // The callback itself is the call's only argument, or the others are inspected.
        if host.arg_count != Some(1) {
            let skip = usize::try_from(arg_index).ok();
            self.recorded(host_site, host, skip, &mut found);
        }
        // The standard library hands a callback what it was given (an option's content, a
        // collection's elements), whatever the method is called: most likely a workspace
        // value, so only an edge to a type that flowed in is evidence.
        let library = found.is_stdlib;
        if found.blind && (hands_back || library) {
            return None;
        }
        found.held |= library;
        Some(found)
    }

    /// The opaque value a call of the bare name `name` yields when the name is a global the
    /// language's runtime (or a test framework) provides: nothing in the file binds it, the
    /// file imports no such name, the workspace declares none, and the adapter says undeclared
    /// names are such globals. No module can be named for it, so its head is no boundary id.
    fn global(&self, (file_id, caller, span): Site, name: &str) -> Option<Opaque> {
        let file = self.index.files.get(file_id.idx())?;
        let adapter = self.registry.by_id(file.language_id)?;
        let is_name = !name.is_empty()
            && name
                .chars()
                .all(|ch| ch.is_alphanumeric() || matches!(ch, '_' | '$'));
        // A capitalized name is a type's: one the workspace does not index (a class declared
        // within a function) is not known to be the runtime's.
        if !is_name
            || name.starts_with(char::is_uppercase)
            || matches!(name, "this" | "self" | "super")
            || !adapter.undeclared_bare_names_are_globals()
            || adapter.is_builtin(name)
            || find_binding_in_scope(self.index, file_id, caller, span, name).is_some()
            // Bound anywhere in the file: a local assigned after its declaration.
            || self.index.file_bindings_named(file_id, name).next().is_some()
            || file
                .imports
                .iter()
                .any(|import| import_local_name(import) == name)
            || workspace_declares(self.index, name)
            // A function declared within another one of the file (`outer.name`).
            || self
                .index
                .callables_by_file
                .get(file_id.idx())
                .into_iter()
                .flatten()
                .filter_map(|id| self.index.callables.get(id.idx()))
                .any(|callable| {
                    callable
                        .name
                        .rsplit(['.', ':'])
                        .next()
                        .is_some_and(|last| last == name)
                })
        {
            return None;
        }
        Some(Opaque {
            is_stdlib: false,
            head: format!("global `{name}`"),
            flows: Vec::new(),
            fluent: Vec::new(),
            blind: false,
            held: false,
            foreign: false,
            transparent: false,
        })
    }

    /// The opaque value headed at `callee` of the external `origin` (member path `member`),
    /// or `None` when the origin names workspace code that was not found.
    fn opaque_at(
        &self,
        is_stdlib: bool,
        origin: &str,
        member: Option<&str>,
        callee: &str,
    ) -> Option<Opaque> {
        let language = self
            .index
            .files
            .get(self.call.file_id.idx())
            .map(|file| file.language_id)?;
        if (language == "go" && self.index.generated_extras.is_generated_go_module(origin))
            || origin.starts_with('.')
            || origin.starts_with("generated::")
            || self
                .index
                .workspace_module_package(language, origin)
                .is_some()
            || self
                .index
                .unmapped_workspace_import(self.call.file_id, origin)
                .is_some()
        {
            return None;
        }
        match global_property(
            self.index,
            self.registry,
            self.call,
            (origin, member),
            callee,
            true,
        ) {
            GlobalProperty::Workspace => return None,
            GlobalProperty::Runtime(found) => return Some(found),
            GlobalProperty::Boundary => {}
        }
        let (_, target) =
            external_boundary_name(self.index, self.registry, self.call, origin, member, callee);
        // A head the stdlib type surely lacks names no API to be opaque about, except in
        // Java where JDK version gaps condense as opaque stdlib chains.
        if is_stdlib
            && language != "java"
            && call_adapter(self.index, self.registry, self.call)
                .is_some_and(|adapter| adapter.lacks_stdlib_member(&target))
        {
            return None;
        }
        Some(Opaque {
            is_stdlib,
            head: format!("ext::{}", target.trim_end_matches('.')),
            flows: Vec::new(),
            fluent: Vec::new(),
            blind: false,
            held: false,
            foreign: false,
            transparent: member
                .and_then(|path| path.split('.').next())
                .is_some_and(is_generic_wrapper),
        })
    }

    /// The opaque value the step `step` yields on the external value `before` (of `origin`,
    /// member path `member`), whose result the type layer does not know: the chain's head.
    fn head(
        &self,
        site: Site,
        before: &str,
        step: &Step<'_>,
        (is_stdlib, origin, member): (bool, &str, Option<&str>),
        carried: &Opaque,
    ) -> Option<Opaque> {
        let language = self
            .index
            .files
            .get(self.call.file_id.idx())
            .map(|file| file.language_id);
        if step.name.is_empty()
            || step.name.starts_with('#')
            || (step.element && step.call.is_none())
            || (language == Some("rust") && (step.call.is_none() || before.contains('^')))
        {
            return None;
        }
        let mut found = self.opaque_at(is_stdlib, origin, member, step.name)?;
        found.flows.extend(carried.flows.iter().copied());
        found.blind |= carried.blind;
        found.foreign |= carried.foreign;
        // The type arguments of the receiver's declared type flowed into it when it was made.
        // A generic wrapper held in a variable with no declared type (`let v = Vec::new()`)
        // holds whatever other statements put into it; a call result of this chain does not.
        if let Some((decl_file, text)) =
            declared_type_text(self.index, self.registry, site, before, 0)
        {
            self.type_tokens(decl_file, &text, &mut found.flows);
        } else if found.transparent || carried.transparent {
            found.blind |= !before.contains('(') && self.receiver_is_value(site, before);
        } else {
            // A third-party value: what its methods return is its own.
        }
        self.pass(site, before, step, &mut found)?;
        Some(found)
    }

    /// Whether the chain `before` starts at a local, field or package variable (a value that
    /// other statements may have filled) rather than at a module or type.
    fn receiver_is_value(&self, (file_id, caller, span): Site, before: &str) -> bool {
        let root_len = before
            .find(|ch: char| !(ch.is_alphanumeric() || matches!(ch, '_' | '#')))
            .unwrap_or(before.len());
        before.get(..root_len).is_some_and(|root| {
            find_binding_in_scope(self.index, file_id, caller, span, root).is_some()
        })
    }

    /// The opaque value the call `step` yields on the workspace-typed value `before` when the
    /// method it runs is external (inherited from a foreign base, an embedded external type):
    /// headed at that method's boundary, with the receiver's type and the type arguments of
    /// its foreign bases flowed in.
    fn inherited(
        &self,
        site: Site,
        before: &str,
        step: &Step<'_>,
        receiver_type: &ResolvedType,
    ) -> Option<Opaque> {
        let ResolvedType::Internal(inner) = receiver_type else {
            return None;
        };
        let (file_id, caller, _) = site;
        // A collection of the type (`ids.iter()`) hands back the workspace's own values.
        if step.call.is_none()
            || !inner.wrappers.is_empty()
            || self.index.is_generated_reference(file_id, &inner.ids)
        {
            return None;
        }
        let link = self.link(site, before, step.name)?;
        let mut scratch = ResolutionOutput::default();
        let defaults = PackageValues::default();
        resolve_qualified_or_method(
            self.index,
            self.registry,
            caller?,
            link,
            before,
            &defaults,
            &mut scratch,
        );
        let hit = scratch.externals.first()?;
        if !scratch.edges.is_empty()
            || !scratch.unresolved.is_empty()
            || matches!(hit.kind, ExternalKind::Generated)
            || hit.origin == PROVIDED_ORIGIN
        {
            return None;
        }
        let mut found = Opaque {
            is_stdlib: hit.kind == ExternalKind::Stdlib,
            head: hit.id.clone(),
            flows: inner.ids.clone(),
            fluent: Vec::new(),
            blind: false,
            held: false,
            foreign: false,
            transparent: false,
        };
        for (args_file, text) in &inner.type_args {
            self.type_tokens(*args_file, text, &mut found.flows);
        }
        for decl in inner
            .ids
            .iter()
            .filter_map(|id| self.index.types.get(id.idx()))
        {
            for base in decl.fields.iter().filter(|field| field.name.is_none()) {
                self.type_tokens(decl.file_id, &base.type_name, &mut found.flows);
            }
        }
        self.pass(site, before, step, &mut found)?;
        Some(found)
    }

    /// Carries the opaque value `found` through `step` (written after `before`): its inputs
    /// flow in, and a call joins the chain's fluent names. `None` when the step may hand back
    /// a workspace value: a workspace trait method, or an element taken out of a value
    /// something uninspected flowed into.
    fn pass(&self, site: Site, before: &str, step: &Step<'_>, found: &mut Opaque) -> Option<()> {
        if self.index.runs_workspace_trait_method(step.name) {
            return None;
        }
        // An element is what was put into the value before; the step's own arguments (a key,
        // an index) are not what it hands back.
        let takes_element = step.element
            || found.transparent
            || (step.call.is_some() && is_element_accessor(step.name) && !returns_view(step.name));
        if takes_element && found.blind {
            return None;
        }
        if let Some(text) = step.type_args {
            self.type_tokens(site.0, text, &mut found.flows);
        }
        if let Some(args) = step.call {
            self.inputs(site, before, step.name, args, found);
        }
        if step.call.is_some() {
            found.fluent.push(step.name.to_owned());
        }
        Some(())
    }

    /// The call site of the chain link `before.name(..)` within `site`'s span (of the call
    /// of `name` itself when the chain starts at it: `before` is empty).
    fn link(&self, (file_id, _, span): Site, before: &str, name: &str) -> Option<&IndexedCall> {
        self.index
            .calls_in_byte_range(file_id, span.start_byte, span.end_byte)
            .iter()
            .filter_map(|&(_, idx)| self.index.calls.get(idx))
            .find(|site_call| {
                !site_call.function_reference
                    && site_call.callee == name
                    && (before.is_empty()
                        || site_call.qualifier.as_deref().map_or("", str::trim) == before)
            })
    }

    /// Adds what flows into the call `before.name(args)` to `found`: the workspace types of
    /// its arguments and type arguments. Arguments are read from `args` when the chain is
    /// written with them, else from the link's own call site; an argument of unknown type
    /// (or a link whose arguments nothing records) leaves `found` blind.
    fn inputs(&self, site: Site, before: &str, name: &str, args: &str, found: &mut Opaque) {
        let written = args.trim();
        if !written.is_empty() {
            for arg in split_top_level_commas(written) {
                self.argument(site, arg, found);
            }
            return;
        }
        let Some(link) = self.link(site, before, name) else {
            found.blind = true;
            return;
        };
        self.recorded(site, link, None, found);
    }

    /// Adds what the call site `link` records of its inputs to `found` (its type arguments
    /// and the types of its arguments, but for argument `skip`), leaving `found` blind when
    /// an argument's type is unknown or the arguments are not recorded.
    fn recorded(&self, site: Site, link: &IndexedCall, skip: Option<usize>, found: &mut Opaque) {
        for text in link.type_args() {
            self.type_tokens(site.0, text, &mut found.flows);
        }
        let count = link.arg_count.and_then(|count| usize::try_from(count).ok());
        if count == Some(0) {
            return;
        }
        let types = link.arg_types();
        if count != Some(types.len()) {
            found.blind = true;
            return;
        }
        for (position, entry) in types.iter().enumerate() {
            if skip == Some(position) {
                continue;
            }
            match entry.as_deref() {
                None => found.blind = true,
                Some(text) => match text.strip_prefix(super::ARG_EXPR_PREFIX) {
                    Some(expr) => self.argument(site, expr, found),
                    None => self.type_tokens(site.0, text, &mut found.flows),
                },
            }
        }
    }

    /// Adds the workspace type of the argument expression `raw` to `found`, or leaves it
    /// blind when the argument is neither a literal nor typed.
    fn argument(&self, site: Site, raw: &str, found: &mut Opaque) {
        let trimmed = raw.trim();
        // A keyword argument's value (`name=value`).
        let arg = trimmed
            .split_once('=')
            .filter(|(key, value)| {
                !key.is_empty()
                    && key.chars().all(|ch| ch.is_alphanumeric() || ch == '_')
                    && !value.starts_with('=')
            })
            .map_or(trimmed, |(_, value)| value.trim());
        let expr = arg.trim_start_matches(['&', '*']);
        if is_literal(expr) {
            return;
        }
        if let Some((decl_file, text)) =
            declared_type_text(self.index, self.registry, site, expr, 0)
        {
            self.type_tokens(decl_file, &text, &mut found.flows);
        }
        match self.type_of(site, expr) {
            ResolvedType::Internal(inner) => {
                if !self.index.is_generated_reference(site.0, &inner.ids) {
                    found.flows.extend(inner.ids.iter().copied());
                }
                for (args_file, text) in &inner.type_args {
                    self.type_tokens(*args_file, text, &mut found.flows);
                }
            }
            ResolvedType::Unknown => {
                found.blind = true;
                // The result of a third-party function (`toImmutableMap(..)`) is that
                // library's, typed or not.
                found.foreign |= expr.split_once('(').is_some_and(|(written, _)| {
                    let callee = written.trim();
                    !callee.is_empty()
                        && matches!(
                            self.type_of(site, callee),
                            ResolvedType::External {
                                is_stdlib: false,
                                origin: _,
                                member: _,
                            }
                        )
                });
            }
            ResolvedType::External {
                is_stdlib: false,
                origin: _,
                member: _,
            } => found.foreign = true,
            ResolvedType::Package(_)
            | ResolvedType::External {
                is_stdlib: true,
                origin: _,
                member: _,
            }
            | ResolvedType::Union(_)
            | ResolvedType::Builtin
            | ResolvedType::InterfaceLiteral(_) => {}
        }
    }

    /// Adds the workspace types the type text `text` (written in `file_id`) names to `flows`.
    fn type_tokens(&self, file_id: FileId, text: &str, flows: &mut Vec<TypeId>) {
        let mut lookup = |token: &str| -> bool {
            if token.is_empty() || token.as_bytes().first().is_some_and(u8::is_ascii_digit) {
                return false;
            }
            match self.index.lookup_type(file_id, token) {
                TypeLookup::Found(ids)
                    if !ids.is_empty() && !self.index.is_generated_reference(file_id, &ids) =>
                {
                    flows.extend(ids);
                    true
                }
                TypeLookup::Found(_)
                | TypeLookup::External { import_path: _ }
                | TypeLookup::NotFound => false,
            }
        };
        // A type is written by its path (`com/acme/Pet`, `model.Pet`) or its name alone.
        for path in text
            .split(|ch: char| !(ch.is_alphanumeric() || matches!(ch, '_' | '/' | '$' | '.' | ':')))
        {
            let spelled = path.trim_matches(['.', ':']);
            if lookup(spelled) {
                continue;
            }
            for name in spelled
                .split(['/', '$', '.', ':'])
                .filter(|name| *name != spelled)
            {
                let _found: bool = lookup(name);
            }
        }
    }
}

/// Whether a function or method of this name hands the callback it is given its own inputs
/// (the elements of a collection argument or receiver, a wrapped value), not a value of its
/// own making.
fn hands_inputs_to_callback(name: &str) -> bool {
    matches!(
        name,
        "map"
            | "forEach"
            | "for_each"
            | "each"
            | "filter"
            | "find"
            | "reduce"
            | "fold"
            | "some"
            | "every"
            | "any"
            | "all"
            | "flatMap"
            | "flat_map"
            | "sort"
            | "sorted"
            | "sortBy"
            | "sort_by"
            | "then"
            | "and_then"
            | "inspect"
            | "tap"
            | "apply"
            | "ifPresent"
            | "computeIfAbsent"
            | "removeIf"
    )
}

/// The walk state a typed prefix stands for.
fn state_of(resolved: ResolvedType) -> State {
    match resolved {
        ResolvedType::External {
            is_stdlib,
            origin,
            member,
        } => State::External {
            is_stdlib,
            origin,
            member,
        },
        other @ (ResolvedType::Internal(_)
        | ResolvedType::Package(_)
        | ResolvedType::Union(_)
        | ResolvedType::Builtin
        | ResolvedType::InterfaceLiteral(_)
        | ResolvedType::Unknown) => State::Typed(other),
    }
}

/// Whether `first` in a Rust external chain tail is directly invoked as a function/method
/// call (`first(...)` or `first::<...>(...)`) rather than a field, pattern variant or op.
fn rust_tail_first_is_call(tail: &str, first: &str) -> bool {
    let trimmed = tail.trim_start_matches(['.', ':', ' ', '\t']);
    let Some(after_first) = trimmed.strip_prefix(first) else {
        return false;
    };
    let mut rest = after_first.trim_start();
    if let Some(turbo) = rest.strip_prefix("::") {
        let turbo_trimmed = turbo.trim_start();
        if !turbo_trimmed.starts_with('<') {
            return false;
        }
        let Some(close) = matching_close(turbo_trimmed, 0) else {
            return false;
        };
        rest = turbo_trimmed
            .get(close.saturating_add(1)..)
            .unwrap_or_default()
            .trim_start();
    }
    rest.starts_with('(')
}

/// Whether `expr` is a literal: it carries no workspace type into a call.
fn is_literal(expr: &str) -> bool {
    expr.is_empty()
        || expr.starts_with(|ch: char| ch.is_ascii_digit() || matches!(ch, '"' | '\'' | '`' | '-'))
        || matches!(
            expr,
            "nil" | "None" | "null" | "true" | "false" | "True" | "False" | "undefined"
        )
}

/// `raw` without what wraps a value and leaves where it came from unchanged: whitespace, an
/// `await`, a reference or dereference, enclosing parentheses.
fn peel(raw: &str) -> &str {
    let mut expr = raw.trim();
    loop {
        let before = expr;
        expr = expr.strip_prefix("await ").unwrap_or(expr).trim_start();
        expr = expr.strip_prefix("&mut ").unwrap_or(expr);
        expr = expr.trim_start_matches(['&', '*']);
        if expr.starts_with('(') && matching_close(expr, 0) == Some(expr.len().saturating_sub(1)) {
            expr = expr
                .get(1..expr.len().saturating_sub(1))
                .unwrap_or(expr)
                .trim();
        }
        if expr == before {
            return expr;
        }
    }
}

/// Splits a receiver chain into its steps, or `None` when it is not a plain chain of names,
/// calls, type arguments and element accesses (an operator, a literal, a closure).
fn split_steps(chain: &str) -> Option<Vec<Step<'_>>> {
    let bytes = chain.as_bytes();
    let mut steps: Vec<Step<'_>> = Vec::new();
    let mut idx = 0_usize;
    while idx < bytes.len() {
        let prev_end = idx;
        // Separator between steps: `.`, `::`, `?.`, `->`.
        if !steps.is_empty() {
            idx = match (bytes.get(idx), bytes.get(idx.saturating_add(1))) {
                (Some(b':'), Some(b':')) | (Some(b'-'), Some(b'>')) | (Some(b'?'), Some(b'.')) => {
                    idx.saturating_add(2)
                }
                (Some(b'.'), _) => idx.saturating_add(1),
                _ => return None,
            };
        }
        let name_start = idx;
        // A synthetic binding's name starts with `#`.
        if bytes.get(idx) == Some(&b'#') {
            idx = idx.saturating_add(1);
        }
        let name_len = chain
            .get(idx..)?
            .find(|ch: char| {
                !(ch.is_alphanumeric() || ch == '_' || ch == '$' || (steps.is_empty() && ch == '/'))
            })
            .unwrap_or_else(|| bytes.len().saturating_sub(idx));
        idx = idx.saturating_add(name_len);
        let name = chain.get(name_start..idx)?;
        if name.is_empty() || name == "#" {
            return None;
        }
        let mut step = Step {
            name,
            end: idx,
            prev_end,
            call: None,
            type_args: None,
            element: false,
        };
        // What follows the name: type arguments, a call, element accesses, unwraps.
        loop {
            match bytes.get(idx) {
                Some(b':')
                    if bytes.get(idx.saturating_add(1)) == Some(&b':')
                        && bytes.get(idx.saturating_add(2)) == Some(&b'<') =>
                {
                    let open = idx.saturating_add(2);
                    let close = matching_close(chain, open)?;
                    step.type_args = chain.get(open.saturating_add(1)..close);
                    idx = close.saturating_add(1);
                }
                Some(b'<') if step.call.is_none() => {
                    let close = matching_close(chain, idx)?;
                    step.type_args = chain.get(idx.saturating_add(1)..close);
                    idx = close.saturating_add(1);
                }
                Some(b'(') if step.call.is_none() => {
                    let close = matching_close(chain, idx)?;
                    step.call = chain.get(idx.saturating_add(1)..close);
                    idx = close.saturating_add(1);
                }
                Some(b'[') => {
                    let close = matching_close(chain, idx)?;
                    // Type arguments of a generic call (`Map[int, Pet](xs)`), else an index.
                    if step.call.is_none() && bytes.get(close.saturating_add(1)) == Some(&b'(') {
                        step.type_args = chain.get(idx.saturating_add(1)..close);
                    } else {
                        step.element = true;
                    }
                    idx = close.saturating_add(1);
                }
                Some(b'#') => {
                    let len = chain
                        .get(idx.saturating_add(1)..)?
                        .find(|ch: char| !(ch.is_alphanumeric() || ch == '_'))
                        .unwrap_or_else(|| bytes.len().saturating_sub(idx.saturating_add(1)));
                    step.element = true;
                    idx = idx.saturating_add(1).saturating_add(len);
                }
                Some(b'!') => idx = idx.saturating_add(1),
                Some(b'?') if bytes.get(idx.saturating_add(1)) != Some(&b'.') => {
                    idx = idx.saturating_add(1);
                }
                _ => break,
            }
        }
        step.end = idx;
        steps.push(step);
        if steps.len() > MAX_STEPS {
            return None;
        }
    }
    (!steps.is_empty()).then_some(steps)
}

#[cfg(test)]
mod tests {
    use super::{peel, split_steps};

    /// `(name, called, element)` of each step of `chain`.
    fn shape(chain: &str) -> Option<Vec<(&str, bool, bool)>> {
        Some(
            split_steps(chain)?
                .iter()
                .map(|step| (step.name, step.call.is_some(), step.element))
                .collect(),
        )
    }

    #[test]
    fn splits_calls_fields_and_elements() {
        assert_eq!(
            shape("mockMvc.perform().andExpect"),
            Some(vec![
                ("mockMvc", false, false),
                ("perform", true, false),
                ("andExpect", false, false)
            ])
        );
        assert_eq!(
            shape("r.On(\"Find\", p.x()).Return(p)[0]"),
            Some(vec![
                ("r", false, false),
                ("On", true, false),
                ("Return", true, true)
            ])
        );
        assert_eq!(
            shape("serde_json::from_str::<Pet>()?"),
            Some(vec![
                ("serde_json", false, false),
                ("from_str", true, false)
            ])
        );
        assert_eq!(
            shape("xs#elem.name"),
            Some(vec![("xs", false, true), ("name", false, false)])
        );
    }

    #[test]
    fn keeps_arguments_and_type_arguments() {
        let steps = split_steps("org/mockito/Mockito.mock<com/acme/PetRepo>()").unwrap_or_default();
        assert_eq!(steps.len(), 2);
        assert_eq!(
            steps.first().map(|step| step.name),
            Some("org/mockito/Mockito")
        );
        assert_eq!(
            steps.get(1).and_then(|step| step.type_args),
            Some("com/acme/PetRepo")
        );
        let generic = split_steps("lo.Map[int, Pet](xs, f)").unwrap_or_default();
        assert_eq!(
            generic.get(1).and_then(|step| step.type_args),
            Some("int, Pet")
        );
        assert_eq!(generic.get(1).and_then(|step| step.call), Some("xs, f"));
        assert_eq!(generic.get(1).map(|step| step.element), Some(false));
    }

    #[test]
    fn rejects_what_is_not_a_chain() {
        assert_eq!(shape("a + b"), None);
        assert_eq!(shape("\"lit\".join"), None);
        assert_eq!(shape(""), None);
        assert_eq!(shape("f(a"), None);
    }

    #[test]
    fn peels_wrappers() {
        assert_eq!(peel(" (await client.get(url)) "), "client.get(url)");
        assert_eq!(peel("&mut *self.conn"), "self.conn");
        assert_eq!(peel("(a).b"), "(a).b");
    }
}
