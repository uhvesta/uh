//! Lowers a parsed Python CST into the language-agnostic [`hir::File`].
//!
//! Python-specific lowering rules:
//!
//! - Import paths are dotted module names (`a.b`, `.a.b`, `..`); the adapter resolves them
//!   to files relative to the importer. `from a import b` used as `b.f()` imports the
//!   submodule `a.b`.
//! - Decorator calls (`@app.get("/")`) are attributed to the decorated function, and
//!   calls inside parameter defaults and annotations (`Depends(dep)`) to the function.
//! - Nested `def`s become callables named `outer.inner`.
//! - Receivers are typed from annotations (unwrapping `Optional`, `Annotated`, `X | None`),
//!   `CamelCase(...)` constructor calls, `super()`, and `self.attr = ...` assignments.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::rc::Rc;
use core::mem;

use seated_tree::SeatedTree;
use uhdiff_hir::edge::PossibleReason;
use uhdiff_hir::hir::{
    self, Binding, BindingSource, CallSite, Callable, CallableKind, Field, Import, Param,
    ReturnedValue, TypeDecl, TypeKind, Visibility,
};
use uhdiff_hir::parse::treesitter::{ParseError, ParsedTree, Span};

use crate::ast::{
    AstNode, DefParts, TreeCursor, class_parts, collect_named_children,
    collect_non_comment_children, conditional_branches, def_parts, fields, for_each_named_child,
    for_each_named_child_cursor, kinds, parse_with, three_fields, two_fields,
};
use crate::builtins::is_object_method;
use crate::fx::{FxHashMap, FxHashSet};
use crate::{FIXTURE_MARKER, is_builtin_name, is_stdlib_module, redef};

/// Decorator names that only mark a callable and never call project code.
const MARKER_DECORATORS: &[&str] = &[
    "abstractmethod",
    "asynccontextmanager",
    "cached_property",
    "classmethod",
    "contextmanager",
    "dataclass",
    "deleter",
    "final",
    "getter",
    "overload",
    "override",
    "property",
    "setter",
    "staticmethod",
];

/// Decorator qualifier roots whose decorators are markers (`@pytest.fixture`, `@typing.final`).
const MARKER_DECORATOR_ROOTS: &[&str] = &[
    "abc",
    "contextlib",
    "dataclasses",
    "pytest",
    "pytest_asyncio",
    "typing",
    "typing_extensions",
    "unittest",
];

/// Name prefix of module-level [`Binding`]s recording exported function dispatch tables.
const FN_TABLE_PREFIX: &str = "#fn_table:";

/// Marker prefix on [`BindingSource::FieldAccess`] for reading an imported function table.
const FN_TABLE_READ_PREFIX: &str = "#fn_table_read:";

/// Name prefix of module-level [`Binding`]s recording `@singledispatch` implementations.
const DISPATCH_IMPL_PREFIX: &str = "#dispatch:";

/// Generic wrappers that annotate but do not change the receiver type.
const TRANSPARENT_WRAPPERS: &[&str] = &[
    "ClassVar",
    "Final",
    "NotRequired",
    "Optional",
    "ReadOnly",
    "Required",
    "Type",
    "Unpack",
    "type",
];

/// Generic containers whose first argument is the element type when iterated.
const ELEMENT_CONTAINERS: &[&str] = &[
    "AbstractSet",
    "AsyncIterable",
    "AsyncIterator",
    "Collection",
    "Deque",
    "FrozenSet",
    "Iterable",
    "Iterator",
    "List",
    "MutableSequence",
    "MutableSet",
    "Sequence",
    "Set",
    "WeakSet",
    "deque",
    "frozenset",
    "list",
    "set",
];

/// Generic mapping containers whose second argument is the value type (`Mapping[K, V]`).
const MAPPING_CONTAINERS: &[&str] = &[
    "DefaultDict",
    "Dict",
    "Mapping",
    "MutableMapping",
    "OrderedDict",
    "WeakKeyDictionary",
    "WeakValueDictionary",
    "defaultdict",
    "dict",
    "immutabledict",
];

/// Type text for `Callable[...]` annotations, recognized by the core as a function type.
const CALLABLE_TYPE: &str = "func(...)";

/// The special methods iterating a value runs, as [`Lowerer::emit_operator`] records them:
/// `__iter__` on the value, then `__next__` on what that returned (`a>b` in the core's
/// operator encoding), or the old sequence protocol (`__getitem__`).
const ITERATION: &str = "__iter__>__next__,__getitem__";

/// [`ITERATION`] for `async for`.
const ASYNC_ITERATION: &str = "__aiter__>__anext__";

/// The special methods `k in a` runs on `a`: `__contains__`, or else an iteration.
const MEMBERSHIP: &str = "__contains__,__iter__>__next__,__getitem__";

/// Most functions of one dispatch table a `table[key]()` call is linked to.
const MAX_TABLE_TARGETS: usize = 32;

/// Builtin type names that anchor a PEP 604 union alias (`HeaderValue = str | list[str]`).
const BUILTIN_TYPES: &[&str] = &[
    "bool",
    "bytearray",
    "bytes",
    "complex",
    "dict",
    "float",
    "frozenset",
    "int",
    "list",
    "object",
    "set",
    "str",
    "tuple",
    "type",
];

/// `typing` / `collections.abc` names that never denote project classes.
const TYPING_NAMES: &[&str] = &[
    "AbstractSet",
    "Annotated",
    "Any",
    "AsyncGenerator",
    "AsyncIterable",
    "AsyncIterator",
    "Awaitable",
    "Callable",
    "ChainMap",
    "ClassVar",
    "Collection",
    "Concatenate",
    "Coroutine",
    "Counter",
    "DefaultDict",
    "Deque",
    "Dict",
    "Final",
    "FrozenSet",
    "Generator",
    "Generic",
    "Iterable",
    "Iterator",
    "List",
    "Literal",
    "Mapping",
    "MutableMapping",
    "MutableSequence",
    "MutableSet",
    "Never",
    "NoReturn",
    "NotRequired",
    "Optional",
    "OrderedDict",
    "ParamSpec",
    "Protocol",
    "ReadOnly",
    "Required",
    "Self",
    "Sequence",
    "Set",
    "Tuple",
    "Type",
    "TypeAlias",
    "TypeGuard",
    "TypeVar",
    "Union",
    "Unpack",
];

/// Base classes that never contribute methods reachable through `super()`.
const NON_SUPER_BASES: &[&str] = &["ABC", "Generic", "Protocol", "object"];

/// Parses Python source text and lowers it directly into a [`hir::File`].
///
/// # Errors
///
/// Returns [`ParseError`] if the Python Tree-sitter parser cannot be initialized or
/// fails to return a syntax tree.
pub fn file(source: &str) -> Result<hir::File, ParseError> {
    parse_with(source, |parsed| tree_raw(parsed, source))
}

/// Lowers an already-parsed Python [`ParsedTree`] into a [`hir::File`].
#[must_use]
pub fn tree(_parsed: &ParsedTree, source: &str) -> hir::File {
    parse_with(source, |parsed| tree_raw(parsed, source)).unwrap_or_default()
}

/// Lowers a [`SeatedTree`] into a [`hir::File`] using cached integer kind/field IDs
/// and reusable cursor traversals.
fn tree_raw(parsed: &SeatedTree<'_>, source: &str) -> hir::File {
    let root = AstNode::new(parsed.root_node());
    let mut lowerer = Lowerer::new(source, root.span());
    lowerer.prescan_module(root);
    lowerer.block(root, None);
    lowerer.module_init_block(root, true);
    if let Some(idx) = lowerer.module_init {
        let owns_calls = lowerer
            .hir
            .calls
            .iter()
            .any(|call| call.enclosing_callable == Some(idx));
        if owns_calls {
            for (stmt, mut call) in mem::take(&mut lowerer.module_operators) {
                call.enclosing_callable = Some(idx);
                lowerer.hir.calls.push(call);
                lowerer.init_span = Some(lowerer.init_span.map_or(stmt, |span| {
                    Span::new(
                        span.start_line.min(stmt.start_line),
                        span.end_line.max(stmt.end_line),
                        span.start_byte.min(stmt.start_byte),
                        span.end_byte.max(stmt.end_byte),
                    )
                }));
            }
            if let (Some(span), Some(init)) =
                (lowerer.init_span, lowerer.hir.callables.get_mut(idx))
            {
                init.span = span;
            }
        } else if idx.saturating_add(1) == lowerer.hir.callables.len() {
            // Every module-level call it was made for turned out to be no call site.
            drop(lowerer.hir.callables.pop());
            lowerer
                .hir
                .bindings
                .retain(|binding| binding.enclosing_callable != Some(idx));
        } else {
            // A callable lowered after it keeps its index; the empty initializer stays.
        }
    }
    lowerer.type_method_attrs();
    lowerer.drop_rebound_imports(root);
    redef::mark_superseded(root, source, &mut lowerer.hir.callables);
    lowerer.hir.glob_exports = redef::glob_exports(root, source);
    // Returns that name no function tell the core nothing a missing record does not.
    for callable in &mut lowerer.hir.callables {
        if callable
            .returned_values
            .iter()
            .all(|returned| returned.name.is_none())
        {
            callable.returned_values.clear();
        }
    }
    lowerer.hir
}

/// A callable target assigned to an instance attribute (`self.attr = ...`).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum AttrCallableTarget {
    /// A method of the enclosing class (`self._add_method_dunders_safe`).
    SelfMethod(String),
    /// A module-level function declared in this file (`_helper`).
    ModuleFunction(String),
    /// An opaque value (parameter, lambda, call result) keeping known targets possible.
    Opaque,
}

/// What a function scope recorded for one name before a nested comprehension scope bound it.
struct SavedScopeName {
    /// The name.
    name: String,
    /// [`FnScope::locals`] entry.
    local: Option<bool>,
    /// [`FnScope::member_values`] entry.
    member_value: Option<bool>,
    /// [`FnScope::member_targets`] entry.
    member_targets: Option<Vec<String>>,
    /// [`FnScope::imported_fn_aliases`] entry (whose values are themselves optional).
    #[expect(
        clippy::option_option,
        reason = "absent entry vs. entry holding `None`, restored as they were"
    )]
    imported_fn_alias: Option<Option<String>>,
    /// [`FnScope::local_module_aliases`] entry.
    local_module_alias: Option<String>,
    /// [`FnScope::local_symbol_aliases`] entry.
    local_symbol_alias: Option<(String, String)>,
}

/// Puts `saved` back as `map`'s entry for `name` (removing the entry when there was none).
fn restore_entry<V>(map: &mut FxHashMap<String, V>, name: &str, saved: Option<V>) {
    if let Some(value) = saved {
        drop(map.insert(name.to_owned(), value));
    } else {
        drop(map.remove(name));
    }
}

/// The binding of a literal of the builtin type `name` (`"a"` is a `str`, `{}` a `dict`).
fn literal_type(name: &str) -> BindingSource {
    BindingSource::ExplicitType {
        type_name: name.to_owned(),
    }
}

/// Whether `body` has at least one `return <value>` and `returns` holds for every value
/// returned (nested functions, classes and lambdas excluded). When `allow_none` is `true`,
/// bare `return` and `return None` are ignored as long as at least one matching `return` runs.
fn body_returns_only(
    body: AstNode<'_>,
    src: &str,
    allow_none: bool,
    returns: &dyn Fn(AstNode<'_>) -> bool,
) -> bool {
    let mut found_return = false;
    let mut all_match = true;
    let mut cursor = body.walk();
    scan_returns(
        &mut cursor,
        src,
        allow_none,
        returns,
        &mut found_return,
        &mut all_match,
    );
    found_return && all_match
}

/// Recursive worker for [`body_returns_only`], skipping nested defs/classes.
fn scan_returns(
    cursor: &mut TreeCursor<'_>,
    src: &str,
    allow_none: bool,
    returns: &dyn Fn(AstNode<'_>) -> bool,
    found_return: &mut bool,
    all_construct: &mut bool,
) {
    if !*all_construct {
        return;
    }
    let node = AstNode::new(cursor.node());
    let ks = kinds();
    let kind_id = node.kind_id();
    if kind_id == ks.function_definition || kind_id == ks.class_definition || kind_id == ks.lambda {
        return;
    }
    if kind_id == ks.return_statement {
        let value = node.named_child(0);
        if allow_none && value.is_none_or(|ret| ret.text(src).trim() == "None") {
            return;
        }
        *found_return = true;
        if !value.is_some_and(returns) {
            *all_construct = false;
        }
        return;
    }
    for_each_named_child_cursor(cursor, |child_cursor| {
        let child = AstNode::new(child_cursor.node());
        if child.kind_id() == ks.return_statement || ks.is_nested_def_container(child) {
            scan_returns(
                child_cursor,
                src,
                allow_none,
                returns,
                found_return,
                all_construct,
            );
        }
    });
}

/// The names the `for` clauses of the comprehension `node` bind (`x` and `k, v` in
/// `[.. for x in xs for k, v in d.items()]`).
fn comprehension_targets(node: AstNode<'_>, src: &str) -> Vec<String> {
    let ks = kinds();
    let mut names = Vec::new();
    for_each_named_child(node, |clause| {
        if clause.kind_id() == ks.for_in_clause
            && let Some(left) = clause.child_by_field_id(fields().left)
        {
            collect_target_names(left, src, &mut names);
        }
    });
    names
}

/// Collects the identifiers a `for` target binds (through tuple and list patterns).
fn collect_target_names(target: AstNode<'_>, src: &str, out: &mut Vec<String>) {
    let ks = kinds();
    if target.kind_id() == ks.identifier {
        let name = target.text(src).to_owned();
        if !out.contains(&name) {
            out.push(name);
        }
    } else if target.kind_id() != ks.attribute && target.kind_id() != ks.subscript {
        for_each_named_child(target, |child| collect_target_names(child, src, out));
    } else {
        // `for self.x in ..` / `for d[k] in ..` assign into an object, binding no name.
    }
}

/// Direct members collected in a single prescan of a class body.
#[derive(Default)]
struct ClassDirectMembers {
    /// Names of all methods defined directly in the class body.
    methods: FxHashSet<String>,
    /// Names of methods with a non-`@overload` implementation in the class body.
    implemented_methods: FxHashSet<String>,
    /// Names of classes nested directly in the class body.
    nested_classes: FxHashSet<String>,
    /// Names of `@property` / `@cached_property` getters defined directly in the class body.
    properties: FxHashSet<String>,
    /// Names of `@<prop>.setter` setters defined directly in the class body.
    setters: FxHashSet<String>,
    /// Names of `@classmethod` methods defined directly in the class body.
    classmethods: FxHashSet<String>,
    /// Names of `@staticmethod` methods defined directly in the class body.
    staticmethods: FxHashSet<String>,
}

/// The class whose body is being lowered.
struct ClassCtx {
    /// Class name.
    name: String,
    /// Index of the class in [`hir::File::types`].
    type_idx: usize,
    /// Base class (or synthetic multi-base super type) usable as the `super()` receiver type.
    super_base: Option<String>,
    /// Ordered non-builtin, non-stdlib base classes reachable through `super()`.
    super_bases: Vec<String>,
    /// The first builtin class the class lists as a base (`Exception`, `dict`), which
    /// `super()` reaches when no base before it declares the method.
    builtin_base: Option<String>,
    /// Names of the methods defined directly in the class body.
    methods: FxHashSet<String>,
    /// Names of methods with a non-`@overload` implementation in the class body.
    implemented_methods: FxHashSet<String>,
    /// Names of `@property` / `@cached_property` getters defined directly in the class body.
    properties: FxHashSet<String>,
    /// Names of `@<prop>.setter` setters defined directly in the class body.
    setters: FxHashSet<String>,
    /// Names of `@classmethod` methods defined directly in the class body.
    classmethods: FxHashSet<String>,
    /// Names of `@staticmethod` methods defined directly in the class body.
    staticmethods: FxHashSet<String>,
    /// Nested `def`s captured from enclosing function scopes when this class is defined inside a
    /// function (`short_name -> (owner_type, qualified_name)`).
    enclosing_nested: FxHashMap<String, (Option<String>, String)>,
    /// Whether the class is a `typing.Protocol` (a structural interface).
    is_protocol: bool,
    /// The class itself and the last segments of its bases (`Base` of `mod.Base[T]`).
    lineage: FxHashSet<String>,
    /// Names of the classes defined directly in the class body.
    nested_classes: FxHashSet<String>,
    /// Attributes some method stores through a receiver (`self.x = ...`, `cls.x = ...`).
    stored_attrs: FxHashSet<String>,
    /// Instance attributes assigned known callables (`self.fn = self.m1` / `self.m2`),
    /// each retaining all assigned targets whenever at least one is a known callable.
    callable_attrs: FxHashMap<String, BTreeSet<AttrCallableTarget>>,
    /// Scope span covering this class body (used to scope class-method pytest fixtures).
    scope_span: Span,
    /// Exposed names of `@pytest.fixture` methods declared directly on this class.
    class_fixture_names: FxHashSet<String>,
    /// `@pytest.mark.parametrize` and `@pytest.mark.usefixtures` inherited from class decorators
    /// and class-level `pytestmark`.
    pytest_marks: PytestMarks,
}

/// Pytest `@pytest.mark.parametrize` and `@pytest.mark.usefixtures` metadata collected
/// from module/class `pytestmark`, class decorators, or function decorators.
#[derive(Clone, Default)]
struct PytestMarks {
    /// Parameter names supplied by `@pytest.mark.parametrize` without `indirect`.
    parametrized: FxHashSet<String>,
    /// Fixture names and mark spans requested by `@pytest.mark.usefixtures`.
    usefixtures: Vec<(String, Span)>,
}

/// Signature facts used to seed a callable's scope bindings.
struct Signature<'sig> {
    /// Owner class name, for methods.
    owner: Option<&'sig str>,
    /// Receiver parameter name (`self` / `cls`).
    receiver: Option<&'sig str>,
    /// Base class targeted by `super()`.
    super_base: Option<&'sig str>,
    /// Declared parameters (receiver excluded).
    params: &'sig [Param],
    /// Typed variadic parameters (`*args: T` -> `list[T]`, `**kwargs: T` -> `dict[str, T]`),
    /// bound in scope without inflating fixed-arity parameter counts.
    variadic_params: &'sig [(String, String)],
    /// Span of the `def` itself.
    decl_span: Span,
}

/// Per-callable lowering scope.
struct FnScope {
    /// Index of the callable in [`hir::File::callables`].
    callable: usize,
    /// Qualified callable name (`outer.inner` for nested functions).
    path: String,
    /// Enclosing class of a method body (only for direct methods, not nested defs).
    class_ctx: Option<Rc<ClassCtx>>,
    /// Name of the receiver parameter (`self` / `cls`), if any.
    receiver: Option<String>,
    /// The class a `@classmethod` receiver names, so `cls(...)` constructs it.
    class_receiver: Option<String>,
    /// Whether a `super()` binding was emitted for this scope.
    has_super: bool,
    /// Nested `def`s declared directly in this body: short name -> qualified name.
    nested: BTreeMap<String, String>,
    /// Nested `def`s with a non-`@overload` implementation in this body.
    implemented_nested: FxHashSet<String>,
    /// Local names (params and assignments) -> whether the name holds a function value or a
    /// call's result, which the core resolves a call through.
    locals: FxHashMap<String, bool>,
    /// Locals bound by assignment -> whether every assignment reads an attribute
    /// (`advance = self.advance`) and the name was not a parameter, so calling it calls
    /// the bound member.
    member_values: FxHashMap<String, bool>,
    /// Distinct attribute paths assigned to each member-valued local (`remove_reader` ->
    /// `["selector.remove_reader", "loop.remove_reader"]`), used when multiple branches bind
    /// different methods to the same local or closure variable.
    member_targets: FxHashMap<String, Vec<String>>,
    /// Cleaned annotation of each parameter, for `self.attr = param` field typing.
    param_types: FxHashMap<String, String>,
    /// Element/value [`BindingSource`] of untyped comprehensions (`xs = [obj.make(x) for ...]`,
    /// `m = {k: v for v in xs}`), propagated to `for x in xs`, `m[k]`, and `for k, v in m.items()`.
    comp_elem_sources: FxHashMap<String, BindingSource>,
    /// Per-slot [`BindingSource`] of untyped tuple-valued comprehensions
    /// (`pairs = [(k, d[k], v) for k, v in m.items()]`), propagated to `for a, b, c in pairs`.
    comp_tuple_elem_sources: FxHashMap<String, Vec<Option<BindingSource>>>,
    /// Parameters annotated as class objects (`type[T]`), whose call constructs `T`.
    class_objects: FxHashSet<String>,
    /// `**kw: Unpack[TD]` parameters whose string-key subscripts read fields of `TD`.
    unpacked_params: FxHashSet<String>,
    /// Dotted attribute paths narrowed by `isinstance(self.attr, Cls)` within a block span.
    narrowed_attrs: Vec<(String, String, Span)>,
    /// Receiver attributes tested for truthiness or `is not None` in this scope
    /// (`if self.adapter:`, `assert self.adapter is not None`), indicating a nullable
    /// field or `@property` whose call (`self.adapter(x)`) invokes `__call__`.
    nullable_attrs: FxHashSet<String>,
    /// Boolean locals assigned an `isinstance(x, Cls)` test (`flag = isinstance(x, Cls)`),
    /// expanded when `flag` is later tested in `if flag:`.
    isinstance_flags: FxHashMap<String, Vec<(String, String)>>,
    /// Locals bound unambiguously to one imported function (`_cell_len = cell_len`):
    /// `Some(target)` when every assignment in the scope binds that one imported function,
    /// `None` once reassigned to anything else.
    imported_fn_aliases: FxHashMap<String, Option<String>>,
    /// Locals bound to a multi-hop imported module chain (`base = util.preloaded.orm_base`):
    /// maps the local name to a dotless synthetic import alias (`__mod_0`).
    local_module_aliases: FxHashMap<String, String>,
    /// Locals bound to a symbol accessed through a multi-hop imported module chain
    /// (`Cls = util.preloaded.pkg.Cls`): maps the local name to `(synthetic_mod_alias, symbol)`.
    local_symbol_aliases: FxHashMap<String, (String, String)>,
    /// Span of the whole definition (including decorators), used as binding scope.
    span: Span,
    /// Start byte of the body: decorators, defaults and annotations before it are evaluated
    /// in the enclosing scope, where the parameters are not bound.
    body_start: u32,
}

impl FnScope {
    /// Creates an empty scope for a callable.
    #[expect(clippy::too_many_arguments, reason = "initializes FnScope fields")]
    fn new(
        callable: usize,
        path: String,
        class_ctx: Option<Rc<ClassCtx>>,
        receiver: Option<String>,
        class_receiver: Option<String>,
        class_objects: FxHashSet<String>,
        unpacked_params: FxHashSet<String>,
        span: Span,
        body_start: u32,
    ) -> Self {
        Self {
            callable,
            path,
            class_ctx,
            receiver,
            class_receiver,
            has_super: false,
            nested: BTreeMap::new(),
            implemented_nested: FxHashSet::default(),
            locals: FxHashMap::default(),
            member_values: FxHashMap::default(),
            member_targets: FxHashMap::default(),
            param_types: FxHashMap::default(),
            comp_elem_sources: FxHashMap::default(),
            comp_tuple_elem_sources: FxHashMap::default(),
            class_objects,
            unpacked_params,
            narrowed_attrs: Vec::new(),
            nullable_attrs: FxHashSet::default(),
            isinstance_flags: FxHashMap::default(),
            imported_fn_aliases: FxHashMap::default(),
            local_module_aliases: FxHashMap::default(),
            local_symbol_aliases: FxHashMap::default(),
            span,
            body_start,
        }
    }
}

/// Mutable lowering state for one file.
struct Lowerer<'src> {
    /// Source text.
    src: &'src str,
    /// HIR under construction.
    hir: hir::File,
    /// Names of top-level functions and classes declared in this file.
    module_defs: FxHashSet<String>,
    /// Names of top-level functions with a non-`@overload` implementation in this file.
    implemented_module_fns: FxHashSet<String>,
    /// Module-level functions under a decorator that is not a marker (`@cli.command`):
    /// calling the name runs the decorator's wrapper, which may or may not call the function.
    wrapped_defs: FxHashSet<String>,
    /// Names of top-level classes declared in this file (passing one as a value, as in
    /// `isinstance(url, URL)`, constructs nothing).
    module_classes: FxHashSet<String>,
    /// Names of classes declared in this file that define `__new__` directly.
    classes_with_new: FxHashSet<String>,
    /// Names of `TypedDict` classes declared in this file (string-key subscripts read fields).
    typed_dict_classes: FxHashSet<String>,
    /// Method/function names in this file annotated to return a same-file `TypedDict`.
    typed_dict_returning_methods: FxHashMap<String, String>,
    /// Module-level `TypeGuard[T]` / `TypeIs[T]` functions in this file: name -> narrowed type `T`.
    type_guards: FxHashMap<String, String>,
    /// Local aliases imported for `typing.Tuple` (`from typing import Tuple as typing_Tuple`).
    typing_tuple_aliases: FxHashSet<String>,
    /// Names of `Protocol` classes declared in this file that define `__call__`.
    callable_protocols: FxHashSet<String>,
    /// Field names in this file typed as a same-file callable `Protocol` (`obj.field(...)`
    /// invokes `obj.field.__call__(...)`).
    protocol_callable_fields: FxHashSet<String>,
    /// Qualified names of nested classes declared in this file (`Outer.Inner`).
    nested_class_names: FxHashSet<String>,
    /// Local names of imported `CamelCase` symbols (classes).
    imported_classes: FxHashSet<String>,
    /// All local names bound by imports.
    imported_names: FxHashSet<String>,
    /// Local names imported from non-stdlib, non-marker-root modules (including relative imports).
    project_imported_names: FxHashSet<String>,
    /// Workspace module imports: local name -> import path (`"util"` -> `"..util"`).
    imported_module_paths: FxHashMap<String, String>,
    /// Deduplicated synthetic dotless imports for multi-hop module attribute chains:
    /// `(path, symbol)` -> synthetic alias (`"__mod_0"`).
    synthetic_module_imports: FxHashMap<(String, Option<String>), String>,
    /// Stack of enclosing callable scopes, innermost last.
    scopes: Vec<FnScope>,
    /// Dispatch tables (`HANDLERS = {"a": on_a}`) by `(enclosing callable, name)` (`None`
    /// for module level): the functions each holds ([`Self::record_function_table`]).
    function_tables: FxHashMap<(Option<usize>, String), Vec<BindingSource>>,
    /// Every module-level class with the bases it lists, in source order.
    class_base_lists: Vec<(String, Vec<String>)>,
    /// Whether the `with` statement whose items are being lowered is an `async with`.
    async_with: bool,
    /// Targets of the module-level comprehensions being lowered: names no global reaches.
    module_comprehension_names: Vec<String>,
    /// Index of the `module_init` callable that owns module-level and class-body call sites
    /// ([`Callable::is_initializer`]), once one was needed.
    module_init: Option<usize>,
    /// The module-level statement whose calls are being lowered into `module_init`.
    init_stmt: Option<Span>,
    /// First through last module-level statement holding a call `module_init` owns.
    init_span: Option<Span>,
    /// Whether the walk is inside an annotation, whose subscripts and `|` build types.
    in_annotation: bool,
    /// Depth counter of type-use positions (annotations, `isinstance`/`issubclass`, `cast` arg 0,
    /// `except`, `TypeVar`/`ParamSpec`/`NewType`, `type X = ...`, type aliases) where class and
    /// function names must not emit `function_ref` edges.
    in_type_use: u32,
    /// Whether `block` is currently inside an `if TYPE_CHECKING:` branch.
    in_type_checking: bool,
    /// The special method a subscript store target runs: `__setitem__`, or `__delitem__`
    /// inside a `del` statement.
    store_method: &'static str,
    /// The operators of module-level statements, each with its statement: `module_init`'s
    /// when the module has one (an operator alone makes no initializer).
    module_operators: Vec<(Span, CallSite)>,
    /// Generic functions (`@functools.singledispatch def show(x)` /
    /// `@functools.singledispatchmethod def fmt(self, x)`), keyed by `(owner_type, short_name)`
    /// -> decorator type name (`"functools.singledispatch"` / `"functools.singledispatchmethod"`).
    dispatch_fns: FxHashMap<(Option<String>, String), String>,
    /// Local aliases of `pytest` / `pytest_asyncio` modules (`import pytest as pt`).
    pytest_module_aliases: FxHashSet<String>,
    /// Local aliases of `pytest.fixture` / `pytest_asyncio.fixture` (`from pytest import fixture as fx`).
    pytest_fixture_aliases: FxHashSet<String>,
    /// Local aliases of `pytest.mark` (`from pytest import mark as m`).
    pytest_mark_aliases: FxHashSet<String>,
    /// Local aliases of `pytest.mark.{parametrize,usefixtures}`.
    pytest_direct_marks: FxHashMap<String, &'static str>,
    /// Local aliases of `functools.{singledispatch,singledispatchmethod}` and `functools` module.
    singledispatch_aliases: FxHashMap<String, &'static str>,
    /// Local aliases of the `functools` module (`import functools as ft`).
    functools_module_aliases: FxHashSet<String>,
    /// Module-level `pytestmark = ...` metadata applied to tests in this module.
    module_pytest_marks: PytestMarks,
    /// Module-level pytest fixtures of this file (`@pytest.fixture def db()`).
    fixture_fns: FxHashSet<String>,
    /// The callables pytest calls with fixtures: tests (named `test..`) and fixtures.
    fixture_requesters: FxHashSet<usize>,
    /// Span of the whole file (scope of module-level bindings).
    file_span: Span,
    /// Module-level type aliases (`SessionDep = Annotated[Session, ...]`) to their cleaned target.
    type_aliases: FxHashMap<String, String>,
    /// Instance attributes assigned through the receiver (`self.x = ...`), per class type index.
    instance_attrs: FxHashMap<usize, FxHashSet<String>>,
    /// Fields holding class objects (`attr: type[T]`), keyed by type index: calling one
    /// constructs `T` rather than running `T.__call__`.
    class_object_fields: FxHashSet<(usize, String)>,
    /// Class attributes assigned one class in the class body (`session_class = Session`) and
    /// never stored through a receiver, keyed by type index; `None` when assigned more than once.
    class_values: FxHashMap<(usize, String), Option<String>>,
    /// `self.attr = self.method(...)` assignments, typed by the method's declared return
    /// type once the whole file is lowered: `(type index, attr, method, span)`.
    method_typed_attrs: Vec<(usize, String, String, Span)>,
    /// `(type index, attr)` of the fields typed only by the values `self.attr = ..`
    /// assignments give (no annotation declares them), which each further such assignment of
    /// another type widens into a union ([`Lowerer::add_or_widen_field`]).
    inferred_fields: FxHashSet<(usize, String)>,
    /// `self.attr = make()` assignments whose call the core types (`Field::value`), keyed by
    /// `(type index, attr)`: the one call text and its span, or `None` once the attribute is
    /// also assigned something else.
    value_attrs: BTreeMap<(usize, String), Option<(BindingSource, Span)>>,
    /// Module-level `T = TypeVar("T", bound=B)` declarations: name to cleaned bound.
    type_vars: FxHashMap<String, Option<String>>,
    /// Module-level annotated variable types (`_task_states: WeakKeyDictionary[K, V]` ->
    /// `"dict[K, V]"`), used for subscript indexing and tuple-loop unpacking.
    module_types: FxHashMap<String, String>,
    /// Comprehension assignments whose element expression calls a same-file function or
    /// classmethod (`own_attrs = [fca(...) for ...]`), typed once the whole file is lowered.
    deferred_comp_bindings: Vec<DeferredCompBinding>,
    /// Start (line, byte) of the innermost comprehension being walked: its `for` targets are
    /// declared from there, since the element written before the `for` reads them.
    comprehension_start: Option<(u32, u32)>,
    /// Return and parameter types collected from skipped `@overload` / `if TYPE_CHECKING:` stubs,
    /// keyed by `(owner_type, short_name)`, used to fill in unannotated runtime definitions.
    stub_signatures: FxHashMap<(Option<String>, String), StubSig>,
}

/// Type signature preserved from a skipped `@overload` or `if TYPE_CHECKING:` stub.
#[derive(Default)]
struct StubSig {
    /// Return type annotations from the stub.
    return_types: Vec<String>,
    /// Parameter name -> cleaned type annotation from the stub.
    param_types: FxHashMap<String, String>,
}

/// A deferred comprehension binding resolved once every callable in the file is lowered.
struct DeferredCompBinding {
    /// Callable index owning the local binding.
    callable_idx: usize,
    /// Bound local variable name.
    name: String,
    /// Scope span of the binding.
    scope_span: Span,
    /// Declaration span of the binding.
    span: Span,
    /// Owner class name for `Class.method` calls, or `None` for module-level functions.
    owner: Option<String>,
    /// Called function or method name.
    callee: String,
}

impl<'src_text> Lowerer<'src_text> {
    /// Initializes an empty lowering state for `source` spanning `file_span`.
    fn new(src: &'src_text str, file_span: Span) -> Self {
        Self {
            src,
            hir: hir::File::default(),
            module_defs: FxHashSet::default(),
            implemented_module_fns: FxHashSet::default(),
            wrapped_defs: FxHashSet::default(),
            module_classes: FxHashSet::default(),
            classes_with_new: FxHashSet::default(),
            typed_dict_classes: FxHashSet::default(),
            typed_dict_returning_methods: FxHashMap::default(),
            type_guards: FxHashMap::default(),
            typing_tuple_aliases: FxHashSet::default(),
            callable_protocols: FxHashSet::default(),
            protocol_callable_fields: FxHashSet::default(),
            nested_class_names: FxHashSet::default(),
            imported_classes: FxHashSet::default(),
            imported_names: FxHashSet::default(),
            project_imported_names: FxHashSet::default(),
            imported_module_paths: FxHashMap::default(),
            synthetic_module_imports: FxHashMap::default(),
            scopes: Vec::new(),
            function_tables: FxHashMap::default(),
            class_base_lists: Vec::new(),
            async_with: false,
            module_comprehension_names: Vec::new(),
            module_init: None,
            init_stmt: None,
            init_span: None,
            in_annotation: false,
            in_type_use: 0,
            in_type_checking: false,
            store_method: "__setitem__",
            module_operators: Vec::new(),
            dispatch_fns: FxHashMap::default(),
            pytest_module_aliases: FxHashSet::from_iter([
                "pytest".to_owned(),
                "pytest_asyncio".to_owned(),
            ]),
            pytest_fixture_aliases: FxHashSet::default(),
            pytest_mark_aliases: FxHashSet::default(),
            pytest_direct_marks: FxHashMap::default(),
            singledispatch_aliases: FxHashMap::default(),
            functools_module_aliases: FxHashSet::from_iter(["functools".to_owned()]),
            module_pytest_marks: PytestMarks::default(),
            fixture_fns: FxHashSet::default(),
            fixture_requesters: FxHashSet::default(),
            file_span,
            instance_attrs: FxHashMap::default(),
            class_object_fields: FxHashSet::default(),
            class_values: FxHashMap::default(),
            type_aliases: FxHashMap::default(),
            method_typed_attrs: Vec::new(),
            inferred_fields: FxHashSet::default(),
            value_attrs: BTreeMap::new(),
            type_vars: FxHashMap::default(),
            module_types: FxHashMap::default(),
            deferred_comp_bindings: Vec::new(),
            comprehension_start: None,
            stub_signatures: FxHashMap::default(),
        }
    }

    /// Runs `visit` with `in_type_use` incremented when `active` is `true`.
    fn with_type_use<R>(&mut self, active: bool, visit: impl FnOnce(&mut Self) -> R) -> R {
        let outer = self.in_type_use;
        if active {
            self.in_type_use = outer.saturating_add(1);
        }
        let out = visit(self);
        self.in_type_use = outer;
        out
    }

    /// Returns the source text of `node`.
    fn text(&self, node: AstNode<'_>) -> &str {
        node.text(self.src)
    }

    /// Returns the text of the cached field `field_id` of `node`, if present.
    fn field_text(&self, node: AstNode<'_>, field_id: u16) -> Option<String> {
        node.child_by_field_id(field_id)
            .map(|child| self.text(child).to_owned())
    }

    /// The bases a `class` statement lists, as written (`Base`, `mod.Base`), keyword
    /// arguments (`metaclass=..`) left out.
    fn class_base_names(&self, def: AstNode<'_>) -> Vec<String> {
        let ks = kinds();
        let mut bases = Vec::new();
        if let Some(list) = def.child_by_field_id(fields().superclasses) {
            for_each_named_child(list, |base| {
                if base.kind_id() == ks.identifier || base.kind_id() == ks.attribute {
                    bases.push(self.text(base).to_owned());
                } else if base.kind_id() == ks.subscript
                    && let Some(head) = base.child_by_field_id(fields().value)
                {
                    // `Generic[T]`, `Base[int]`.
                    bases.push(self.text(head).to_owned());
                } else {
                    // `metaclass=..` and other keyword arguments.
                }
            });
        }
        bases
    }

    /// The classes that may follow `mixin` in the method resolution order of the classes
    /// of this file that list it as a base: the base each lists after it (`Model` for
    /// `class Post(AuditMixin, Model)`), `object` and typing markers skipped.
    fn mixin_next_bases(&self, mixin: &str) -> Vec<String> {
        let mut next: Vec<String> = Vec::new();
        for (_, bases) in &self.class_base_lists {
            let Some(pos) = bases.iter().position(|base| last_segment(base) == mixin) else {
                continue;
            };
            if let Some(base) = bases
                .iter()
                .skip(pos.saturating_add(1))
                .find(|base| !NON_SUPER_BASES.contains(&last_segment(base)))
                && !next.contains(base)
            {
                next.push(base.clone());
            }
        }
        next
    }

    /// Records the name of the module-level function or class definition `def`.
    fn prescan_def(&mut self, def: AstNode<'_>) {
        let Some(name) = self.field_text(def, fields().name) else {
            return;
        };
        if def.kind_id() == kinds().class_definition {
            let _: bool = self.module_classes.insert(name.clone());
            let bases = self.class_base_names(def);
            self.class_base_lists.push((name.clone(), bases));
            if let Some(body) = def.child_by_field_id(fields().body) {
                if self.class_body_defines_method(body, "__new__") {
                    let _: bool = self.classes_with_new.insert(name.clone());
                }
                if self.class_superclasses_contain(def, "TypedDict")
                    || self.class_inherits_typed_dict(def)
                {
                    let _: bool = self.typed_dict_classes.insert(name.clone());
                }
                if self.class_superclasses_contain(def, "Protocol")
                    && self.class_body_defines_method(body, "__call__")
                {
                    let _: bool = self.callable_protocols.insert(name.clone());
                }
                self.prescan_protocol_fields(body);
                self.prescan_typed_dict_methods(body);
                self.prescan_nested_classes(&name, body);
                let ks = kinds();
                let fs = fields();
                for_each_named_child(body, |member| {
                    if member.kind_id() == ks.decorated_definition
                        && let Some(mdef) = member.child_by_field_id(fs.definition)
                        && mdef.kind_id() == ks.function_definition
                    {
                        self.prescan_dispatch_fn(member, mdef, Some(&name));
                    }
                });
            }
        } else if def.kind_id() == kinds().function_definition
            && let Some(ret_node) = def.child_by_field_id(fields().return_type)
            && let Some(guarded) = type_guard_target(self.text(ret_node))
        {
            drop(self.type_guards.insert(name.clone(), guarded));
        } else {
            // Other definitions need no extra prescan metadata.
        }
        let _: bool = self.module_defs.insert(name);
    }

    /// Returns `true` if a class `def` lists a superclass already known to be a `TypedDict`.
    fn class_inherits_typed_dict(&self, def: AstNode<'_>) -> bool {
        let Some(supers) = def.child_by_field_id(fields().superclasses) else {
            return false;
        };
        let mut found = false;
        for_each_named_child(supers, |base| {
            if found {
                return;
            }
            let text = self.text(base);
            let head = text.split('[').next().unwrap_or(text).trim();
            if self.typed_dict_classes.contains(last_segment(head)) {
                found = true;
            }
        });
        found
    }

    /// Records methods in `body` whose return annotation names a same-file `TypedDict`.
    fn prescan_typed_dict_methods(&mut self, body: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        for_each_named_child(body, |child| {
            let kind_id = child.kind_id();
            let fn_node = if kind_id == ks.function_definition {
                Some(child)
            } else if kind_id == ks.decorated_definition {
                child
                    .child_by_field_id(fs.definition)
                    .filter(|def| def.kind_id() == ks.function_definition)
            } else {
                None
            };
            if let Some(func) = fn_node
                && let (Some(name_node), Some(ret_node)) = two_fields(func, fs.name, fs.return_type)
            {
                let raw = self.text(ret_node);
                let cleaned = clean_annotation(raw).unwrap_or_else(|| raw.trim().to_owned());
                let head = type_head(&cleaned);
                if self.typed_dict_classes.contains(head) {
                    drop(
                        self.typed_dict_returning_methods
                            .insert(self.text(name_node).to_owned(), head.to_owned()),
                    );
                }
            }
        });
    }

    /// Records class-body annotated fields whose type is a same-file callable `Protocol` so
    /// earlier classes in the file can lower `obj.field(...)` to `obj.field.__call__(...)`.
    fn prescan_protocol_fields(&mut self, body: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        for_each_named_child(body, |child| {
            if child.kind_id() != ks.expression_statement {
                return;
            }
            let Some(assign) = child
                .named_child(0)
                .filter(|n| n.kind_id() == ks.assignment)
            else {
                return;
            };
            let (Some(left), Some(ann)) = two_fields(assign, fs.left, fs.type_) else {
                return;
            };
            if left.kind_id() != ks.identifier {
                return;
            }
            let raw = self.text(ann);
            let cleaned = clean_annotation(raw).unwrap_or_else(|| raw.trim().to_owned());
            if self.callable_protocols.contains(type_head(&cleaned)) {
                let _: bool = self
                    .protocol_callable_fields
                    .insert(self.text(left).to_owned());
            }
        });
    }

    /// Returns `true` if a class `def` lists a superclass whose tail name equals `target`.
    fn class_superclasses_contain(&self, def: AstNode<'_>, target: &str) -> bool {
        let Some(supers) = def.child_by_field_id(fields().superclasses) else {
            return false;
        };
        let mut found = false;
        for_each_named_child(supers, |base| {
            if found {
                return;
            }
            let text = self.text(base);
            let head = text.split('[').next().unwrap_or(text).trim();
            if last_segment(head) == target {
                found = true;
            }
        });
        found
    }

    /// Returns `true` if a class `body` directly defines `def <method>(...)`.
    fn class_body_defines_method(&self, body: AstNode<'_>, method: &str) -> bool {
        let ks = kinds();
        let fs = fields();
        let mut found = false;
        for_each_named_child(body, |child| {
            if found {
                return;
            }
            let kind_id = child.kind_id();
            let fn_node = if kind_id == ks.function_definition {
                Some(child)
            } else if kind_id == ks.decorated_definition {
                child
                    .child_by_field_id(fs.definition)
                    .filter(|def| def.kind_id() == ks.function_definition)
            } else {
                None
            };
            if let Some(func) = fn_node
                && func
                    .child_by_field_id(fs.name)
                    .is_some_and(|n| self.text(n) == method)
            {
                found = true;
            }
        });
        found
    }

    /// Recursively records qualified names of classes nested inside `owner` (`Outer.Inner`).
    fn prescan_nested_classes(&mut self, owner: &str, body: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        for_each_named_child(body, |child| {
            let kind_id = child.kind_id();
            let class_node = if kind_id == ks.class_definition {
                Some(child)
            } else if kind_id == ks.decorated_definition {
                child
                    .child_by_field_id(fs.definition)
                    .filter(|def| def.kind_id() == ks.class_definition)
            } else {
                None
            };
            if let Some(cls) = class_node
                && let Some(short) = self.field_text(cls, fs.name)
            {
                let qualified = format!("{owner}.{short}");
                let _: bool = self.nested_class_names.insert(qualified.clone());
                if let Some(inner_body) = cls.child_by_field_id(fs.body) {
                    self.prescan_nested_classes(&qualified, inner_body);
                }
            }
        });
    }

    /// Records a module-level `T = TypeVar("T", bound="B")` declaration.
    fn prescan_type_var(&mut self, statement: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let Some(assignment) = statement
            .named_child(0)
            .filter(|child| child.kind_id() == ks.assignment)
        else {
            return;
        };
        let (Some(left), Some(right)) = two_fields(assignment, fs.left, fs.right) else {
            return;
        };
        if left.kind_id() != ks.identifier || right.kind_id() != ks.call {
            return;
        }
        let (func_opt, args_opt) = two_fields(right, fs.function, fs.arguments);
        let is_type_var = func_opt.is_some_and(|func| last_segment(self.text(func)) == "TypeVar");
        if !is_type_var {
            return;
        }
        let mut bound = None;
        if let Some(args) = args_opt {
            for_each_named_child(args, |arg| {
                if bound.is_none() && arg.kind_id() == ks.keyword_argument {
                    let (name_opt, val_opt) = two_fields(arg, fs.name, fs.value);
                    if name_opt.is_some_and(|name| self.text(name) == "bound") {
                        bound = val_opt
                            .and_then(|value| clean_annotation(self.text(value)))
                            .filter(|clean| !is_dynamic_annotation(clean));
                    }
                }
            });
        }
        drop(self.type_vars.insert(self.text(left).to_owned(), bound));
    }

    /// Returns the module `TypeVar`s a signature mentions: the callable's type parameters.
    fn signature_type_vars(&self, params: &[Param], return_types: &[String]) -> Vec<String> {
        let mut out: Vec<String> = Vec::new();
        let texts = params
            .iter()
            .map(|param| param.type_name.as_str())
            .chain(return_types.iter().map(String::as_str));
        for text in texts {
            for word in text.split(|ch: char| !(ch.is_alphanumeric() || ch == '_')) {
                if self.type_vars.contains_key(word) && !out.iter().any(|seen| seen == word) {
                    out.push(word.to_owned());
                }
            }
        }
        out
    }

    /// Records the names of module-level definitions and imported names.
    fn prescan_module(&mut self, block: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        for_each_named_child(block, |child| {
            let kind_id = child.kind_id();
            if kind_id == ks.import_statement || kind_id == ks.import_from_statement {
                self.prescan_import_aliases(child);
            } else if kind_id == ks.function_definition || kind_id == ks.class_definition {
                self.prescan_def(child);
                if kind_id == ks.function_definition
                    && !child
                        .child_by_field_id(fs.body)
                        .is_some_and(|body| self.is_stub_body(body))
                    && let Some(name) = self.field_text(child, fs.name)
                {
                    let _: bool = self.implemented_module_fns.insert(name);
                }
            } else if kind_id == ks.decorated_definition {
                if let Some(def) = child.child_by_field_id(fs.definition) {
                    self.prescan_def(def);
                    if def.kind_id() == ks.function_definition {
                        if let Some(short_name) = self.field_text(def, fs.name)
                            && let Some(exposed) =
                                self.decorated_fixture_exposed_name(child, &short_name)
                        {
                            let _: bool = self.fixture_fns.insert(exposed);
                        }
                        self.prescan_dispatch_fn(child, def, None);
                    }
                    let mut wrapped = false;
                    let mut overload_stub = false;
                    if def.kind_id() == ks.function_definition {
                        for_each_named_child(child, |deco| {
                            if deco.kind_id() == ks.decorator {
                                if !overload_stub
                                    && let Some(expr) = deco.named_child(0)
                                    && self.decorator_name(expr) == "overload"
                                {
                                    overload_stub = true;
                                }
                                if !wrapped && self.decorator_target(deco).is_some() {
                                    wrapped = true;
                                }
                            }
                        });
                        if !overload_stub
                            && !def
                                .child_by_field_id(fs.body)
                                .is_some_and(|body| self.is_stub_body(body))
                            && let Some(name) = self.field_text(def, fs.name)
                        {
                            let _: bool = self.implemented_module_fns.insert(name);
                        }
                    }
                    if let (true, Some(name)) = (wrapped, self.field_text(def, fs.name)) {
                        let _: bool = self.wrapped_defs.insert(name);
                    }
                }
            } else if kind_id == ks.expression_statement {
                self.prescan_type_var(child);
                self.prescan_pytestmark(child);
            } else if kind_id == ks.block {
                // The body of an `else:` / `except:` / `finally:` clause.
                self.prescan_module(child);
            } else if ks.is_compound_statement(kind_id) {
                for_each_named_child(child, |inner| {
                    if ks.is_compound_statement(inner.kind_id()) {
                        self.prescan_module(inner);
                    }
                });
            } else {
                // Other module-level statement.
            }
        });
    }

    /// Pre-scans `pytest`, `pytest_asyncio`, and `functools` import aliases so prescanning
    /// recognizes aliased decorators and `pytestmark` before `block()` lowers imports.
    fn prescan_import_aliases(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        if node.kind_id() == ks.import_statement {
            for_each_named_child(node, |child| {
                let (dotted, local) = if child.kind_id() == ks.dotted_name {
                    let text = self.text(child);
                    (text, text.split('.').next().unwrap_or(text))
                } else if child.kind_id() == ks.aliased_import
                    && let (Some(name_node), Some(alias_node)) =
                        two_fields(child, fs.name, fs.alias)
                {
                    (self.text(name_node), self.text(alias_node))
                } else {
                    return;
                };
                match dotted {
                    "pytest" | "pytest_asyncio" => {
                        let _: bool = self.pytest_module_aliases.insert(local.to_owned());
                    }
                    "pytest.mark" => {
                        let _: bool = self.pytest_mark_aliases.insert(local.to_owned());
                    }
                    "functools" => {
                        let _: bool = self.functools_module_aliases.insert(local.to_owned());
                    }
                    _ => {}
                }
            });
            return;
        }
        if node.kind_id() != ks.import_from_statement {
            return;
        }
        let Some(module_node) = node.child_by_field_id(fs.module_name) else {
            return;
        };
        let module_text: String = self
            .text(module_node)
            .chars()
            .filter(|ch| !ch.is_whitespace())
            .collect();
        for_each_named_child(node, |child| {
            if child.same_range(module_node) {
                return;
            }
            let (sym, local) = if child.kind_id() == ks.dotted_name {
                let text = self.text(child);
                (text, text)
            } else if child.kind_id() == ks.aliased_import
                && let (Some(name_node), Some(alias_node)) = two_fields(child, fs.name, fs.alias)
            {
                (self.text(name_node), self.text(alias_node))
            } else {
                return;
            };
            match (module_text.as_str(), sym) {
                ("pytest" | "pytest_asyncio", "fixture") => {
                    let _: bool = self.pytest_fixture_aliases.insert(local.to_owned());
                }
                ("pytest", "mark") => {
                    let _: bool = self.pytest_mark_aliases.insert(local.to_owned());
                }
                ("pytest.mark", "parametrize") => {
                    let _: Option<&'static str> = self
                        .pytest_direct_marks
                        .insert(local.to_owned(), "parametrize");
                }
                ("pytest.mark", "usefixtures") => {
                    let _: Option<&'static str> = self
                        .pytest_direct_marks
                        .insert(local.to_owned(), "usefixtures");
                }
                ("functools", "singledispatch") => {
                    let _: Option<&'static str> = self
                        .singledispatch_aliases
                        .insert(local.to_owned(), "functools.singledispatch");
                }
                ("functools", "singledispatchmethod") => {
                    let _: Option<&'static str> = self
                        .singledispatch_aliases
                        .insert(local.to_owned(), "functools.singledispatchmethod");
                }
                _ => {}
            }
        });
    }

    /// Pre-scans a module-level `pytestmark = ...` assignment into `self.module_pytest_marks`.
    fn prescan_pytestmark(&mut self, expr_stmt: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let Some(assign) = expr_stmt
            .named_child(0)
            .filter(|node| node.kind_id() == ks.assignment)
        else {
            return;
        };
        let (Some(left), Some(right)) = two_fields(assign, fs.left, fs.right) else {
            return;
        };
        if left.kind_id() == ks.identifier && self.text(left) == "pytestmark" {
            let mut marks = mem::take(&mut self.module_pytest_marks);
            self.parse_pytest_mark_expr(unwrap_chained_assignment(right), &mut marks);
            self.module_pytest_marks = marks;
        }
    }

    /// Scans a block (e.g. a class body) for `pytestmark = ...` assignments.
    fn collect_pytestmark_from_block(&self, block: AstNode<'_>, marks: &mut PytestMarks) {
        let ks = kinds();
        let fs = fields();
        for_each_named_child(block, |child| {
            if child.kind_id() != ks.expression_statement {
                return;
            }
            let Some(assign) = child
                .named_child(0)
                .filter(|node| node.kind_id() == ks.assignment)
            else {
                return;
            };
            let (Some(left), Some(right)) = two_fields(assign, fs.left, fs.right) else {
                return;
            };
            if left.kind_id() == ks.identifier && self.text(left) == "pytestmark" {
                self.parse_pytest_mark_expr(unwrap_chained_assignment(right), marks);
            }
        });
    }

    /// Collects `@pytest.mark.parametrize` and `@pytest.mark.usefixtures` marks from a
    /// `decorated_definition`'s decorators.
    fn collect_marks_from_decorated(&self, decorated: AstNode<'_>, marks: &mut PytestMarks) {
        let ks = kinds();
        for_each_named_child(decorated, |child| {
            if child.kind_id() == ks.decorator
                && let Some(expr) = child.named_child(0)
            {
                self.parse_pytest_mark_expr(expr, marks);
            }
        });
    }

    /// Parses a `pytest.mark.*` expression (single mark call or list/tuple/set of marks).
    fn parse_pytest_mark_expr(&self, expr: AstNode<'_>, marks: &mut PytestMarks) {
        let ks = kinds();
        let fs = fields();
        let node = unwrap_parens(expr);
        let kind_id = node.kind_id();
        if kind_id == ks.list || kind_id == ks.tuple || kind_id == ks.set {
            for_each_named_child(node, |elem| self.parse_pytest_mark_expr(elem, marks));
            return;
        }
        if kind_id != ks.call {
            return;
        }
        let (Some(func), Some(args)) = two_fields(node, fs.function, fs.arguments) else {
            return;
        };
        match self.classify_pytest_mark(func) {
            Some("parametrize") => self.parse_parametrize_mark(args, marks),
            Some("usefixtures") => {
                for_each_named_child(args, |arg| {
                    if arg.kind_id() == ks.comment
                        || arg.kind_id() == ks.keyword_argument
                        || arg.kind_id() == ks.list_splat
                        || arg.kind_id() == ks.dictionary_splat
                    {
                        return;
                    }
                    if let Some(name) = self.string_literal_value(arg)
                        && !name.is_empty()
                    {
                        marks.usefixtures.push((name, node.span()));
                    }
                });
            }
            _ => {}
        }
    }

    /// Parses `@pytest.mark.parametrize(argnames, argvalues, ..., indirect=...)` into `marks`.
    fn parse_parametrize_mark(&self, args: AstNode<'_>, marks: &mut PytestMarks) {
        let ks = kinds();
        let fs = fields();
        let mut positional = Vec::new();
        let mut argnames_kw = None;
        let mut indirect_kw = None;
        for_each_named_child(args, |arg| {
            let kind_id = arg.kind_id();
            if kind_id == ks.comment {
                return;
            }
            if kind_id == ks.keyword_argument {
                if let (Some(name_node), Some(val)) = two_fields(arg, fs.name, fs.value) {
                    match self.text(name_node) {
                        "argnames" => argnames_kw = Some(val),
                        "indirect" => indirect_kw = Some(val),
                        _ => {}
                    }
                }
            } else if kind_id != ks.list_splat && kind_id != ks.dictionary_splat {
                positional.push(arg);
            } else {
                // Splat argument.
            }
        });
        let Some(argnames_node) = argnames_kw.or_else(|| positional.first().copied()) else {
            return;
        };
        let names = self.extract_parametrize_argnames(argnames_node);
        if names.is_empty() {
            return;
        }
        let indirect_node = indirect_kw.or_else(|| positional.get(2).copied());
        if let Some(ind) = indirect_node.map(unwrap_parens) {
            if ind.kind_id() == ks.true_kw {
                return;
            }
            if matches!(ind.kind_id(), id if id == ks.list || id == ks.tuple || id == ks.set) {
                let mut indirect_names = FxHashSet::default();
                for_each_named_child(ind, |item| {
                    if let Some(name) = self.string_literal_value(item) {
                        let _: bool = indirect_names.insert(name);
                    }
                });
                for name in names {
                    if !indirect_names.contains(&name) {
                        let _: bool = marks.parametrized.insert(name);
                    }
                }
                return;
            }
        }
        for name in names {
            let _: bool = marks.parametrized.insert(name);
        }
    }

    /// Extracts parameter names from `parametrize`'s `argnames` (`"a, b"` or `["a", "b"]`).
    fn extract_parametrize_argnames(&self, node: AstNode<'_>) -> Vec<String> {
        let ks = kinds();
        let inner = unwrap_parens(node);
        if let Some(raw) = self.string_literal_value(inner) {
            return raw
                .split(',')
                .map(str::trim)
                .filter(|part| !part.is_empty())
                .map(str::to_owned)
                .collect();
        }
        if inner.kind_id() == ks.list || inner.kind_id() == ks.tuple {
            let mut out = Vec::new();
            for_each_named_child(inner, |item| {
                if let Some(name) = self.string_literal_value(item)
                    && !name.is_empty()
                {
                    out.push(name);
                }
            });
            return out;
        }
        Vec::new()
    }

    /// Returns `"parametrize"` or `"usefixtures"` if `func` names a pytest mark helper.
    fn classify_pytest_mark(&self, func: AstNode<'_>) -> Option<&'static str> {
        let text = self.text(unwrap_parens(func));
        if let Some(canonical) = self.imported_name(text) {
            if canonical == "pytest.mark.parametrize" || canonical.ends_with(".mark.parametrize") {
                return Some("parametrize");
            }
            if canonical == "pytest.mark.usefixtures" || canonical.ends_with(".mark.usefixtures") {
                return Some("usefixtures");
            }
        }
        if let Some(kind) = self.pytest_direct_marks.get(text).copied() {
            return Some(kind);
        }
        if let Some((root, rest)) = text.split_once('.') {
            if self.pytest_module_aliases.contains(root) {
                if rest == "mark.parametrize" {
                    return Some("parametrize");
                }
                if rest == "mark.usefixtures" {
                    return Some("usefixtures");
                }
            }
            if self.pytest_mark_aliases.contains(root) {
                if rest == "parametrize" {
                    return Some("parametrize");
                }
                if rest == "usefixtures" {
                    return Some("usefixtures");
                }
            }
        }
        if text == "pytest.mark.parametrize" || text.ends_with(".mark.parametrize") {
            return Some("parametrize");
        }
        if text == "pytest.mark.usefixtures" || text.ends_with(".mark.usefixtures") {
            return Some("usefixtures");
        }
        None
    }

    /// Returns the unquoted string when `node` is a plain string literal (not an f-string).
    fn string_literal_value(&self, node: AstNode<'_>) -> Option<String> {
        let inner = unwrap_parens(node);
        if inner.kind_id() != kinds().string {
            return None;
        }
        let text = self.text(inner).trim();
        if !text.starts_with(['"', '\'']) {
            return None;
        }
        let unquoted = unquote(text);
        (unquoted != text).then(|| unquoted.to_owned())
    }

    /// Returns the exposed fixture name if `decorated` carries `@pytest.fixture` /
    /// `@pytest_asyncio.fixture` / imported `@fixture` (`name=` or positional arg 0 supported).
    fn decorated_fixture_exposed_name(
        &self,
        decorated: AstNode<'_>,
        short_name: &str,
    ) -> Option<String> {
        let ks = kinds();
        let mut found = None;
        for_each_named_child(decorated, |child| {
            if found.is_none() && child.kind_id() == ks.decorator {
                found = self.decorator_fixture_exposed_name(child, short_name);
            }
        });
        found
    }

    /// Parses one decorator node for `@pytest.fixture` / `@pytest_asyncio.fixture` / `@fixture`.
    fn decorator_fixture_exposed_name(
        &self,
        deco: AstNode<'_>,
        short_name: &str,
    ) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let expr = deco.named_child(0)?;
        let (target_node, args_opt) = if expr.kind_id() == ks.call {
            let (func_opt, args_opt) = two_fields(expr, fs.function, fs.arguments);
            (func_opt?, args_opt)
        } else {
            (expr, None)
        };
        let target_text = self.text(unwrap_parens(target_node));
        let imported = self.imported_name(target_text);
        let is_pytest_fixture = matches!(
            imported.as_deref(),
            Some("pytest.fixture" | "pytest_asyncio.fixture")
        ) || self.pytest_fixture_aliases.contains(target_text)
            || target_text.split_once('.').is_some_and(|(root, attr)| {
                attr == "fixture" && self.pytest_module_aliases.contains(root)
            })
            || matches!(target_text, "pytest.fixture" | "pytest_asyncio.fixture");
        if !is_pytest_fixture {
            return None;
        }
        let mut explicit_name: Option<String> = None;
        if let Some(args) = args_opt {
            let mut positional_idx = 0_usize;
            for_each_named_child(args, |arg| {
                if arg.kind_id() == ks.comment {
                    return;
                }
                if arg.kind_id() == ks.keyword_argument {
                    if let (Some(name_node), Some(val)) = two_fields(arg, fs.name, fs.value)
                        && self.text(name_node) == "name"
                        && let Some(lit) = self.string_literal_value(val)
                        && !lit.is_empty()
                    {
                        explicit_name = Some(lit);
                    }
                } else if arg.kind_id() != ks.list_splat && arg.kind_id() != ks.dictionary_splat {
                    if positional_idx == 0
                        && explicit_name.is_none()
                        && let Some(lit) = self.string_literal_value(arg)
                        && !lit.is_empty()
                    {
                        explicit_name = Some(lit);
                    }
                    positional_idx = positional_idx.saturating_add(1);
                } else {
                    // Splat argument.
                }
            });
        }
        Some(explicit_name.unwrap_or_else(|| short_name.to_owned()))
    }

    /// Returns `"functools.singledispatch"` or `"functools.singledispatchmethod"` when `expr`
    /// names the corresponding `functools` decorator.
    fn dispatch_deco_kind(&self, expr: AstNode<'_>) -> Option<&'static str> {
        if expr.kind_id() == kinds().call {
            return None;
        }
        let text = self.text(unwrap_parens(expr));
        if let Some(canonical) = self.imported_name(text) {
            return match canonical.as_str() {
                "functools.singledispatch" => Some("functools.singledispatch"),
                "functools.singledispatchmethod" => Some("functools.singledispatchmethod"),
                _ => None,
            };
        }
        if let Some(kind) = self.singledispatch_aliases.get(text).copied() {
            return Some(kind);
        }
        if let Some((root, attr)) = text.split_once('.')
            && self.functools_module_aliases.contains(root)
        {
            return match attr {
                "singledispatch" => Some("functools.singledispatch"),
                "singledispatchmethod" => Some("functools.singledispatchmethod"),
                _ => None,
            };
        }
        match text {
            "functools.singledispatch" => Some("functools.singledispatch"),
            "functools.singledispatchmethod" => Some("functools.singledispatchmethod"),
            _ => None,
        }
    }

    /// Pre-scans `@singledispatch` / `@singledispatchmethod` declarations into `self.dispatch_fns`.
    fn prescan_dispatch_fn(
        &mut self,
        decorated: AstNode<'_>,
        def: AstNode<'_>,
        owner: Option<&str>,
    ) {
        let ks = kinds();
        let Some(short_name) = self.field_text(def, fields().name) else {
            return;
        };
        for_each_named_child(decorated, |child| {
            if child.kind_id() == ks.decorator
                && let Some(expr) = child.named_child(0)
                && let Some(made_by) = self.dispatch_deco_kind(expr)
            {
                let valid = (owner.is_none() && made_by == "functools.singledispatch")
                    || (owner.is_some() && made_by == "functools.singledispatchmethod");
                if valid {
                    drop(self.dispatch_fns.insert(
                        (owner.map(str::to_owned), short_name.clone()),
                        made_by.to_owned(),
                    ));
                }
            }
        });
    }

    /// Lowers module-level or class-level statements.
    fn block(&mut self, block: AstNode<'_>, class_ctx: Option<&Rc<ClassCtx>>) {
        let ks = kinds();
        for_each_named_child(block, |child| {
            let kind_id = child.kind_id();
            if kind_id == ks.import_statement {
                self.import(child);
            } else if kind_id == ks.import_from_statement {
                self.import_from(child);
            } else if kind_id == ks.class_definition {
                self.class_def(child, None, class_ctx.map(Rc::as_ref));
            } else if kind_id == ks.function_definition {
                let _: Option<usize> = self.function(child, None, class_ctx);
            } else if kind_id == ks.decorated_definition {
                self.decorated(child, class_ctx);
            } else if kind_id == ks.type_alias_statement {
                self.type_alias(child);
            } else if kind_id == ks.expression_statement {
                if let Some(expr) = child.named_child(0)
                    && expr.kind_id() == ks.assignment
                {
                    match class_ctx {
                        Some(ctx) => self.class_attribute(expr, ctx),
                        None => self.module_assignment(expr),
                    }
                }
            } else if kind_id == ks.block {
                // The body of an `else:` / `except:` / `finally:` clause.
                self.block(child, class_ctx);
            } else if kind_id == ks.if_statement {
                let is_tc = child
                    .child_by_field_id(fields().condition)
                    .is_some_and(|cond| self.is_type_checking_cond(cond));
                let consequence = child.child_by_field_id(fields().consequence);
                let outer_tc = self.in_type_checking;
                for_each_named_child(child, |inner| {
                    let inner_kind = inner.kind_id();
                    if consequence.is_some_and(|cons| inner.same_range(cons)) {
                        self.in_type_checking = outer_tc || is_tc;
                        self.block(inner, class_ctx);
                        self.in_type_checking = outer_tc;
                    } else if inner_kind == ks.elif_clause {
                        let elif_tc = inner
                            .child_by_field_id(fields().condition)
                            .is_some_and(|cond| self.is_type_checking_cond(cond));
                        self.in_type_checking = elif_tc;
                        self.block(inner, class_ctx);
                        self.in_type_checking = outer_tc;
                    } else if inner_kind == ks.else_clause {
                        // A runtime `else:` branch is never inside `TYPE_CHECKING`.
                        self.in_type_checking = false;
                        self.block(inner, class_ctx);
                        self.in_type_checking = outer_tc;
                    } else if ks.is_compound_statement(inner_kind) {
                        self.block(inner, class_ctx);
                    } else {
                        // Condition or other non-block child.
                    }
                });
            } else if ks.is_compound_statement(kind_id) {
                for_each_named_child(child, |inner| {
                    if ks.is_compound_statement(inner.kind_id()) {
                        self.block(inner, class_ctx);
                    }
                });
            } else {
                // Other statement.
            }
        });
    }

    /// Lowers `import a.b.c` and `import a.b as m`.
    ///
    /// Import paths are dotted module names (`a.b.c`), resolved to files by
    /// [`crate::import_candidates`].
    fn import(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        for_each_named_child(node, |child| {
            let kind_id = child.kind_id();
            let (name_node, alias) = if kind_id == ks.dotted_name {
                (child, None)
            } else if kind_id == ks.aliased_import {
                let (name_opt, alias_opt) = two_fields(child, fs.name, fs.alias);
                let Some(name) = name_opt else {
                    return;
                };
                (name, alias_opt.map(|node_a| self.text(node_a).to_owned()))
            } else {
                return;
            };
            let dotted = self.text(name_node).to_owned();
            let child_span = child.span();
            if let Some(local) = alias {
                let _: bool = self.imported_names.insert(local.clone());
                let mod_root = dotted.split('.').next().unwrap_or(&dotted);
                if !is_stdlib_module(mod_root) {
                    drop(
                        self.imported_module_paths
                            .insert(local.clone(), dotted.clone()),
                    );
                }
                self.hir
                    .imports
                    .push(Import::new(dotted, None, Some(local), false, child_span));
                return;
            }
            let root = dotted.split('.').next().unwrap_or(&dotted).to_owned();
            let _: bool = self.imported_names.insert(root.clone());
            if !is_stdlib_module(&root) {
                drop(
                    self.imported_module_paths
                        .insert(root.clone(), root.clone()),
                );
            }
            self.hir
                .imports
                .push(Import::new(root, None, None, false, child_span));
            if dotted.contains('.') {
                // `import a.b.c` is referenced as the `a.b.c` qualifier.
                self.hir.imports.push(Import::new(
                    dotted.clone(),
                    None,
                    Some(dotted),
                    false,
                    child_span,
                ));
            }
        });
    }

    /// Drops a top-level `from m import name` that a later top-level `def name` (or another
    /// top-level `from n import name`) rebinds unconditionally, when nothing written between
    /// the two uses the name: every use of `name` then reads the later binding, never the
    /// import. Imports and definitions in the branches of an `if` / `try` are never dropped:
    /// those are the name's alternatives.
    fn drop_rebound_imports(&mut self, root: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let mut imported: Vec<(String, Span)> = Vec::new();
        let mut dropped: Vec<(String, Span)> = Vec::new();
        for_each_named_child(root, |stmt| {
            let kind_id = stmt.kind_id();
            if kind_id == ks.import_from_statement {
                let module = stmt.child_by_field_id(fs.module_name);
                for_each_named_child(stmt, |name| {
                    if module.is_some_and(|node| node.same_range(name)) {
                        return;
                    }
                    let bound = if name.kind_id() == ks.aliased_import {
                        name.child_by_field_id(fs.alias)
                    } else if name.kind_id() == ks.dotted_name {
                        Some(name)
                    } else {
                        None
                    };
                    if let Some(node) = bound {
                        let local = self.text(node).to_owned();
                        // A later top-level import of the name rebinds it the same way.
                        if let Some(at) = imported
                            .iter()
                            .position(|(seen, span)| *seen == local && *span != stmt.span())
                        {
                            let (seen, import_span) = imported.swap_remove(at);
                            let from = usize::try_from(import_span.end_byte).unwrap_or(usize::MAX);
                            let between = self.src.get(from..stmt.start_byte()).unwrap_or_default();
                            if !contains_word(between, &seen) {
                                dropped.push((seen, import_span));
                            }
                        }
                        imported.push((local, stmt.span()));
                    }
                });
            } else if kind_id == ks.function_definition
                && let Some(name) = self.field_text(stmt, fs.name)
                && let Some(at) = imported.iter().position(|(bound, _)| *bound == name)
            {
                let (bound, import_span) = imported.swap_remove(at);
                let from = usize::try_from(import_span.end_byte).unwrap_or(usize::MAX);
                let between = self.src.get(from..stmt.start_byte()).unwrap_or_default();
                if !contains_word(between, &bound) {
                    dropped.push((bound, import_span));
                }
            } else {
                // Any other statement neither imports nor rebinds.
            }
        });
        if dropped.is_empty() {
            return;
        }
        self.hir.imports.retain(|import| {
            let bound = import.alias.as_deref().or(import.symbol.as_deref());
            !dropped.iter().any(|(name, stmt)| {
                bound == Some(name.as_str())
                    && import.span.start_byte >= stmt.start_byte
                    && import.span.end_byte <= stmt.end_byte
            })
        });
    }

    /// Lowers `from pkg.mod import Foo as F`, `from . import mod`, and `from pkg import *`.
    fn import_from(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let Some(module_node) = node.child_by_field_id(fs.module_name) else {
            return;
        };
        let module_text: String = self
            .text(module_node)
            .chars()
            .filter(|ch| !ch.is_whitespace())
            .collect();
        let is_relative = module_node.kind_id() == ks.relative_import;
        for_each_named_child(node, |child| {
            if child.same_range(module_node) {
                return;
            }
            let kind_id = child.kind_id();
            let (symbol, alias) = if kind_id == ks.wildcard_import {
                let path = if is_relative {
                    module_text.clone()
                } else {
                    slash_path(&module_text)
                };
                self.hir
                    .imports
                    .push(Import::new(path, None, None, true, child.span()));
                return;
            } else if kind_id == ks.dotted_name {
                (self.text(child).to_owned(), None)
            } else if kind_id == ks.aliased_import {
                let (Some(name), alias_opt) = two_fields(child, fs.name, fs.alias) else {
                    return;
                };
                (
                    self.text(name).to_owned(),
                    alias_opt.map(|node_a| self.text(node_a).to_owned()),
                )
            } else {
                return;
            };
            let local = alias.clone().unwrap_or_else(|| symbol.clone());
            let _: bool = self.imported_names.insert(local.clone());
            let mod_root = module_text.split('.').next().unwrap_or(&module_text);
            if matches!(mod_root, "typing" | "typing_extensions")
                && symbol == "Tuple"
                && local != "Tuple"
            {
                let _: bool = self.typing_tuple_aliases.insert(local.clone());
            }
            if is_relative
                || (!is_stdlib_module(mod_root) && !MARKER_DECORATOR_ROOTS.contains(&mod_root))
            {
                let _: bool = self.project_imported_names.insert(local.clone());
            }
            let is_class = is_camel_case(&symbol) || is_acronym_class(&symbol);
            if is_class {
                let _: bool = self.imported_classes.insert(local.clone());
            }
            let child_span = child.span();
            if self.should_record_submodule_import(
                is_class,
                is_relative,
                mod_root,
                &module_text,
                &symbol,
                &local,
                alias.as_deref(),
            ) {
                self.record_submodule_import(
                    is_relative,
                    mod_root,
                    &module_text,
                    &symbol,
                    local,
                    child_span,
                );
                return;
            }
            self.hir.imports.push(Import::new(
                module_text.clone(),
                Some(symbol),
                alias,
                false,
                child_span,
            ));
            if self
                .scopes
                .last()
                .is_some_and(|scope| scope.locals.contains_key(&local))
            {
                self.bind_local(
                    &local,
                    Some(BindingSource::FunctionValue {
                        target: local.clone(),
                    }),
                    child_span,
                );
            }
        });
    }

    /// Returns `true` when `from pkg import sym` should be lowered as a submodule import.
    #[expect(
        clippy::too_many_arguments,
        reason = "checks parsed import_from fields without extra allocation"
    )]
    fn should_record_submodule_import(
        &self,
        is_class: bool,
        is_relative: bool,
        mod_root: &str,
        module_text: &str,
        symbol: &str,
        local: &str,
        alias: Option<&str>,
    ) -> bool {
        !is_class
            && !is_all_caps_constant(symbol)
            && (is_relative
                || !is_stdlib_module(mod_root)
                || crate::is_stdlib_submodule(&join_module_path(module_text, symbol)))
            && !self.used_as_type(local)
            && !self.used_as_subscript(local)
            && (self.used_as_module(local)
                || self.is_reexported_submodule(is_relative, module_text, symbol, local, alias))
    }

    /// Returns `true` if `name` appears as a subscripted value (`name[...]`) in the file,
    /// indicating a container/mapping rather than an imported submodule.
    fn used_as_subscript(&self, name: &str) -> bool {
        self.src.match_indices(name).any(|(idx, _)| {
            let before = self
                .src
                .get(..idx)
                .and_then(|head| head.chars().next_back());
            let after = self
                .src
                .get(idx.saturating_add(name.len())..)
                .unwrap_or_default();
            !before.is_some_and(|ch| ch.is_alphanumeric() || ch == '_' || ch == '.')
                && after.trim_start_matches([' ', '\t']).starts_with('[')
        })
    }

    /// Returns `true` if `name` appears as an attribute qualifier (`name.attr`) in the file.
    fn used_as_module(&self, name: &str) -> bool {
        self.src.match_indices(name).any(|(idx, _)| {
            let before = self
                .src
                .get(..idx)
                .and_then(|head| head.chars().next_back());
            let after = self
                .src
                .get(idx.saturating_add(name.len())..)
                .and_then(|tail| tail.chars().next());
            after == Some('.')
                && !before.is_some_and(|ch| ch.is_alphanumeric() || ch == '_' || ch == '.')
        })
    }

    /// Records a `from pkg import sub` submodule import and caches its dotted path.
    fn record_submodule_import(
        &mut self,
        is_relative: bool,
        mod_root: &str,
        module_text: &str,
        symbol: &str,
        local: String,
        span: Span,
    ) {
        let submodule = join_module_path(module_text, symbol);
        if is_relative || !is_stdlib_module(mod_root) {
            drop(
                self.imported_module_paths
                    .insert(local.clone(), submodule.clone()),
            );
        }
        self.hir
            .imports
            .push(Import::new(submodule, None, Some(local), false, span));
    }

    /// Returns `true` when `from . import sym as alias` re-exports a sibling submodule.
    fn is_reexported_submodule(
        &self,
        is_relative: bool,
        module_text: &str,
        symbol: &str,
        local: &str,
        alias: Option<&str>,
    ) -> bool {
        is_relative
            && module_text == "."
            && alias.is_some()
            && !self.src.contains(&format!("{local}("))
            && (alias == Some(symbol)
                || self.src.contains(&format!("from .{symbol} "))
                || self.src.contains(&format!("from .{symbol}.")))
    }

    /// Returns `true` if `name` appears as a bare type argument or return annotation
    /// (`Set[name]`, `Optional[name]`, `-> name`), distinguishing lowercase classes from modules.
    fn used_as_type(&self, name: &str) -> bool {
        self.src.match_indices(name).any(|(idx, _)| {
            let head = self.src.get(..idx).unwrap_or_default();
            let tail = self
                .src
                .get(idx.saturating_add(name.len())..)
                .unwrap_or_default();
            let prev = head.chars().next_back();
            let next = tail.chars().next();
            if prev.is_some_and(|ch| ch.is_alphanumeric() || ch == '_' || ch == '.')
                || next
                    .is_some_and(|ch| ch.is_alphanumeric() || ch == '_' || ch == '(' || ch == '.')
            {
                return false;
            }
            let trimmed_head = head.trim_end();
            let trimmed_tail = tail.trim_start();
            // `list[name]` is a subscript; `f(arg=[name])` / `= [name]` a list literal.
            let subscripted = trimmed_head.strip_suffix('[').is_some_and(|before| {
                before
                    .chars()
                    .next_back()
                    .is_some_and(|ch| ch.is_alphanumeric() || ch == '_' || ch == ']')
            });
            trimmed_head.ends_with("->")
                || (subscripted && trimmed_tail.starts_with([']', ',', '[']))
                || (trimmed_head.ends_with(',') && trimmed_tail.starts_with(']'))
        })
    }

    /// Collects direct method, implemented method, nested class, property getter, and property
    /// setter names from a class body in one pass (recursing into `if` / `else` / `try` blocks
    /// such as `if TYPE_CHECKING:`).
    fn class_direct_members(&self, body: AstNode<'_>) -> ClassDirectMembers {
        let mut out = ClassDirectMembers::default();
        self.collect_class_direct_members(body, &mut out);
        out
    }

    /// Recursive worker for [`Self::class_direct_members`].
    fn collect_class_direct_members(&self, body: AstNode<'_>, out: &mut ClassDirectMembers) {
        let ks = kinds();
        let fs = fields();
        for_each_named_child(body, |child| {
            let kind_id = child.kind_id();
            if kind_id == ks.function_definition {
                if let Some(name) = self.field_text(child, fs.name) {
                    let _: bool = out.implemented_methods.insert(name.clone());
                    let _: bool = out.methods.insert(name);
                }
            } else if kind_id == ks.class_definition {
                if let Some(name) = self.field_text(child, fs.name) {
                    let _: bool = out.nested_classes.insert(name);
                }
            } else if kind_id == ks.decorated_definition {
                if let Some(def) = child.child_by_field_id(fs.definition) {
                    let def_kind = def.kind_id();
                    if def_kind == ks.function_definition {
                        if let Some(name) = self.field_text(def, fs.name) {
                            let mut is_prop_getter = false;
                            let mut has_setter = false;
                            let mut is_classmethod = false;
                            let mut is_staticmethod = false;
                            let mut overload_stub = false;
                            for_each_named_child(child, |deco| {
                                if deco.kind_id() == ks.decorator
                                    && let Some(expr) = deco.named_child(0)
                                {
                                    let dname = self.decorator_name(expr);
                                    if is_property_getter_decorator(&dname) {
                                        is_prop_getter = true;
                                    }
                                    if dname == "setter" {
                                        has_setter = true;
                                    }
                                    if dname == "classmethod" {
                                        is_classmethod = true;
                                    }
                                    if dname == "staticmethod" {
                                        is_staticmethod = true;
                                    }
                                    if dname == "overload" {
                                        overload_stub = true;
                                    }
                                }
                            });
                            if is_prop_getter {
                                let _: bool = out.properties.insert(name.clone());
                            }
                            if has_setter {
                                let _: bool = out.setters.insert(name.clone());
                            }
                            if is_classmethod {
                                let _: bool = out.classmethods.insert(name.clone());
                            }
                            if is_staticmethod {
                                let _: bool = out.staticmethods.insert(name.clone());
                            }
                            if !overload_stub {
                                let _: bool = out.implemented_methods.insert(name.clone());
                            }
                            let _: bool = out.methods.insert(name);
                        }
                    } else if def_kind == ks.class_definition {
                        if let Some(name) = self.field_text(def, fs.name) {
                            let _: bool = out.nested_classes.insert(name);
                        }
                    } else {
                        // Other decorated definition.
                    }
                }
            } else if kind_id == ks.block {
                self.collect_class_direct_members(child, out);
            } else if ks.is_compound_statement(kind_id) {
                for_each_named_child(child, |inner| {
                    if ks.is_compound_statement(inner.kind_id()) {
                        self.collect_class_direct_members(inner, out);
                    }
                });
            } else {
                // Other class-body statement.
            }
        });
    }

    /// Returns `true` if `receiver.attr()` calls a callable stored in an instance field
    /// (`self.app = app; self.app()`) rather than a method of the enclosing class.
    fn is_stored_callable(&self, receiver: &str, attr: &str) -> bool {
        let Some(scope) = self.scope() else {
            return false;
        };
        if scope.receiver.as_deref() != Some(receiver) {
            return false;
        }
        let Some(ctx) = self
            .scopes
            .iter()
            .rev()
            .find_map(|outer| outer.class_ctx.as_ref())
        else {
            return false;
        };
        !ctx.methods.contains(attr)
            && (self
                .instance_attrs
                .get(&ctx.type_idx)
                .is_some_and(|attrs| attrs.contains(attr))
                || self.hir.types.get(ctx.type_idx).is_some_and(|decl| {
                    decl.fields
                        .iter()
                        .any(|field| field.name.as_deref() == Some(attr))
                }))
    }

    /// Returns the declared type of field `attr` of the enclosing class (or a same-file base
    /// class), if known yet.
    fn field_type(&self, attr: &str) -> Option<String> {
        let ctx = self
            .scopes
            .iter()
            .rev()
            .find_map(|outer| outer.class_ctx.as_ref())?;
        if self
            .class_object_fields
            .contains(&(ctx.type_idx, attr.to_owned()))
        {
            return None;
        }
        if let Some(found) = self
            .hir
            .types
            .get(ctx.type_idx)?
            .fields
            .iter()
            .find(|field| field.name.as_deref() == Some(attr))
            .map(|field| field.type_name.clone())
        {
            return Some(found);
        }
        // Search same-file base classes transitively starting from `ctx.lineage`.
        let mut seen: FxHashSet<String> = ctx.lineage.clone();
        let mut queue: Vec<String> = ctx.lineage.iter().cloned().collect();
        while let Some(base_name) = queue.pop() {
            for decl in &self.hir.types {
                if decl.name == base_name {
                    if let Some(found) = decl
                        .fields
                        .iter()
                        .find(|field| field.name.as_deref() == Some(attr))
                        .map(|field| field.type_name.clone())
                    {
                        return Some(found);
                    }
                    for field in &decl.fields {
                        if field.name.is_none() {
                            let head = type_head(&field.type_name);
                            if seen.insert(head.to_owned()) {
                                queue.push(head.to_owned());
                            }
                        }
                    }
                }
            }
        }
        None
    }

    /// The builtin class among a class's written bases (`class Bag(dict)`), unless an import
    /// rebinds that name; `object` is every class's base and names nothing.
    fn builtin_base(&self, raw_bases: &[String]) -> Option<String> {
        raw_bases
            .iter()
            .map(|base| type_head(base))
            .find(|head| {
                *head != "object"
                    && crate::is_builtin_type_name(head)
                    && self.imported_name(head).is_none()
            })
            .map(str::to_owned)
    }

    /// Lowers a `class_definition`, its bases, annotated fields, and methods.
    ///
    /// A class nested in a class body is named through its outer class (`BaseSettings.Config`),
    /// as code outside the body reaches it, so same-named nested classes stay distinct.
    fn class_def(
        &mut self,
        node: AstNode<'_>,
        decorated: Option<AstNode<'_>>,
        outer: Option<&ClassCtx>,
    ) {
        let parts = class_parts(node);
        let Some(short_name) = parts.name.map(|n| self.text(n).to_owned()) else {
            return;
        };
        let enclosing_fn_path = outer.is_none().then(|| self.enclosing_fn_path()).flatten();
        let name = outer.map_or_else(
            || {
                enclosing_fn_path.as_ref().map_or_else(
                    || short_name.clone(),
                    |fn_path| format!("{fn_path}.{short_name}"),
                )
            },
            |ctx| format!("{}.{short_name}", ctx.name),
        );
        if enclosing_fn_path.is_some()
            && let Some(scope) = self.scopes.last_mut()
        {
            let _: Option<bool> = scope.locals.remove(&short_name);
            drop(scope.nested.insert(short_name.clone(), name.clone()));
        }
        let mut lineage = FxHashSet::default();
        let _: bool = lineage.insert(name.clone());
        let _: bool = lineage.insert(short_name);
        let (bases, raw_bases, super_bases, super_base_fields, is_protocol) =
            self.collect_class_bases(parts.superclasses, &mut lineage);
        let super_base =
            self.register_super_base(&name, &super_bases, super_base_fields, node.span());
        let type_params = self.class_type_params(parts.type_parameters, &raw_bases);
        let initial_fields = with_container_elem_field(bases, node.span());
        let kind = if is_protocol {
            TypeKind::Interface
        } else {
            TypeKind::Class
        };
        let type_idx = self.hir.types.len();
        self.hir.types.push(TypeDecl::new(
            name.clone(),
            kind,
            type_params,
            initial_fields,
            Vec::new(),
            None,
            node.span(),
        ));
        let class_body = parts.body;
        let ClassDirectMembers {
            methods,
            implemented_methods,
            nested_classes,
            properties,
            setters,
            classmethods,
            staticmethods,
        } = class_body.map_or_else(ClassDirectMembers::default, |body| {
            self.class_direct_members(body)
        });
        let (mut stored_attrs, mut callable_attrs) = (FxHashSet::default(), FxHashMap::default());
        if let Some(body) = class_body {
            self.receiver_stores(body, &mut stored_attrs);
            self.collect_callable_attrs(body, &methods, &mut callable_attrs);
        }
        let enclosing_nested = self.collect_enclosing_nested();
        let builtin_base = self.builtin_base(&raw_bases);
        let scope_span = class_body.map_or_else(|| node.span(), AstNode::span);
        let (class_fixture_names, pytest_marks) =
            self.collect_class_pytest_meta(decorated, class_body, outer);
        let ctx = Rc::new(ClassCtx {
            name,
            type_idx,
            super_base,
            super_bases,
            builtin_base,
            methods,
            implemented_methods,
            properties,
            setters,
            classmethods,
            staticmethods,
            enclosing_nested,
            is_protocol,
            lineage,
            nested_classes,
            stored_attrs,
            callable_attrs,
            scope_span,
            class_fixture_names,
            pytest_marks,
        });
        if let Some(body) = class_body {
            // Methods of a class nested in a function are not closures of that function.
            let saved = mem::take(&mut self.scopes);
            self.block(body, Some(&ctx));
            self.scopes = saved;
            if enclosing_fn_path.is_some() {
                // Class-body statements inside a function execute when the function runs.
                self.walk_nested_class_body_exprs(body, &ctx.name);
            }
        }
        if ctx.is_protocol {
            self.record_protocol_members(&ctx);
        }
    }

    /// Collects class-scoped fixture names and inherited/body pytest marks for a class.
    fn collect_class_pytest_meta(
        &self,
        decorated: Option<AstNode<'_>>,
        class_body: Option<AstNode<'_>>,
        outer: Option<&ClassCtx>,
    ) -> (FxHashSet<String>, PytestMarks) {
        let mut class_fixture_names = FxHashSet::default();
        let mut pytest_marks = outer.map_or_default(|ctx| ctx.pytest_marks.clone());
        if let Some(deco_node) = decorated {
            self.collect_marks_from_decorated(deco_node, &mut pytest_marks);
        }
        if let Some(body) = class_body {
            let ks = kinds();
            let fs = fields();
            self.collect_pytestmark_from_block(body, &mut pytest_marks);
            for_each_named_child(body, |member| {
                if member.kind_id() == ks.decorated_definition
                    && let Some(mdef) = member.child_by_field_id(fs.definition)
                    && mdef.kind_id() == ks.function_definition
                    && let Some(short) = self.field_text(mdef, fs.name)
                    && let Some(exposed) = self.decorated_fixture_exposed_name(member, &short)
                {
                    let _: bool = class_fixture_names.insert(exposed);
                }
            });
        }
        (class_fixture_names, pytest_marks)
    }

    /// Records a `typing.Protocol` class's members on its [`TypeDecl`] (`methods` and
    /// `method_sigs`, `self` excluded, the last `def` of a name winning), so classes that
    /// never subclass it are matched to it structurally by their method set.
    fn record_protocol_members(&mut self, ctx: &ClassCtx) {
        let mut sigs: Vec<hir::MethodSig> = Vec::new();
        for callable in &self.hir.callables {
            if callable.owner_type.as_deref() != Some(ctx.name.as_str())
                || !ctx.methods.contains(&callable.name)
            {
                continue;
            }
            let sig = hir::MethodSig::new(
                callable.name.clone(),
                callable
                    .params
                    .iter()
                    .map(|param| param.type_name.clone())
                    .collect(),
            )
            .with_return_types(callable.return_types.clone());
            if let Some(slot) = sigs.iter_mut().find(|prev| prev.name == sig.name) {
                *slot = sig;
            } else {
                sigs.push(sig);
            }
        }
        if let Some(decl) = self.hir.types.get_mut(ctx.type_idx) {
            decl.methods = sigs.iter().map(|sig| sig.name.clone()).collect();
            decl.method_sigs = sigs;
        }
    }

    /// Returns the qualified path of the innermost enclosing function, if any.
    fn enclosing_fn_path(&self) -> Option<String> {
        let scope = self.scopes.last()?;
        let owner = self
            .hir
            .callables
            .get(scope.callable)
            .and_then(|callable| callable.owner_type.as_deref());
        Some(owner.map_or_else(
            || scope.path.clone(),
            |owner_name| format!("{owner_name}.{}", scope.path),
        ))
    }

    /// Snapshots nested `def`s from enclosing function scopes for a class defined inside a
    /// function (`short_name -> (owner_type, qualified_name)`).
    fn collect_enclosing_nested(&self) -> FxHashMap<String, (Option<String>, String)> {
        let mut out = FxHashMap::default();
        for scope in &self.scopes {
            let owner = self
                .hir
                .callables
                .get(scope.callable)
                .and_then(|callable| callable.owner_type.clone());
            for (short, qualified) in &scope.nested {
                drop(out.insert(short.clone(), (owner.clone(), qualified.clone())));
            }
        }
        out
    }

    /// Extracts base class fields, project `super()` bases, and protocol status from `superclasses`.
    fn collect_class_bases(
        &self,
        superclasses: Option<AstNode<'_>>,
        lineage: &mut FxHashSet<String>,
    ) -> (Vec<Field>, Vec<String>, Vec<String>, Vec<Field>, bool) {
        let ks = kinds();
        let mut bases = Vec::new();
        let mut raw_bases = Vec::new();
        let mut super_bases = Vec::new();
        let mut super_base_fields = Vec::new();
        let mut is_protocol = false;
        if let Some(supers) = superclasses {
            for_each_named_child(supers, |base| {
                let base_kind = base.kind_id();
                if base_kind != ks.identifier
                    && base_kind != ks.attribute
                    && base_kind != ks.subscript
                {
                    return;
                }
                let text = self.text(base).to_owned();
                let head = text.split('[').next().unwrap_or(&text).trim().to_owned();
                let tail = last_segment(&head);
                is_protocol |= tail == "Protocol";
                let _: bool = lineage.insert(tail.to_owned());
                raw_bases.push(text.clone());
                let is_non_foreign_builtin = NON_SUPER_BASES.contains(&tail)
                    || (!text.contains('[')
                        && matches!(
                            head.as_str(),
                            "str"
                                | "int"
                                | "float"
                                | "bool"
                                | "bytes"
                                | "list"
                                | "dict"
                                | "set"
                                | "frozenset"
                                | "tuple"
                        ));
                if !NON_SUPER_BASES.contains(&tail)
                    && !is_builtin_name(&head)
                    && !is_stdlib_module(&head)
                {
                    super_bases.push(head);
                    super_base_fields.push(Field::new(None, text.clone(), base.span()));
                }
                if !is_non_foreign_builtin {
                    bases.push(Field::new(None, text, base.span()));
                }
            });
        }
        (
            bases,
            raw_bases,
            super_bases,
            super_base_fields,
            is_protocol,
        )
    }

    /// Registers a synthetic super-view type when a class has multiple project bases so
    /// `super().m()` searches mixins and subsequent bases in MRO order.
    fn register_super_base(
        &mut self,
        class_name: &str,
        super_bases: &[String],
        super_base_fields: Vec<Field>,
        span: Span,
    ) -> Option<String> {
        match super_bases.len() {
            0 => None,
            1 => super_bases.first().cloned(),
            _ => {
                let super_name = format!("{class_name}.__super__");
                self.hir.types.push(TypeDecl::new(
                    super_name.clone(),
                    TypeKind::Class,
                    Vec::new(),
                    super_base_fields,
                    Vec::new(),
                    None,
                    span,
                ));
                Some(super_name)
            }
        }
    }

    /// Walks non-definition expressions in a class body nested inside a function so calls made
    /// during class construction (e.g. `_meta = Options(table)`) are attributed to the enclosing
    /// function without leaking class attributes as locals.
    fn walk_nested_class_body_exprs(&mut self, body: AstNode<'_>, class: &str) {
        self.walk_class_body_exprs(body, Some(class));
    }

    /// The callable a call site being lowered belongs to: the innermost function, or, for
    /// module-level and class-body code, the file's `module_init` initializer
    /// ([`Callable::is_initializer`]), created on first use.
    fn call_owner(&mut self) -> Option<usize> {
        if let Some(scope) = self.scope() {
            return Some(scope.callable);
        }
        let stmt = self.init_stmt?;
        self.init_span = Some(self.init_span.map_or(stmt, |span| {
            Span::new(
                span.start_line.min(stmt.start_line),
                span.end_line.max(stmt.end_line),
                span.start_byte.min(stmt.start_byte),
                span.end_byte.max(stmt.end_byte),
            )
        }));
        Some(*self.module_init.get_or_insert_with(|| {
            let idx = self.hir.callables.len();
            self.hir.callables.push(Callable::module_init(stmt));
            idx
        }))
    }

    /// Lowers the calls of module-level code (statements outside any `def`, class bodies,
    /// class decorators, `if __name__ == "__main__":` blocks) into `module_init`
    /// ([`Self::call_owner`]). Declarations, imports and module-level bindings are lowered by
    /// [`Self::block`]; this walk only adds call sites. `top` marks the module's own
    /// statement list, whose statements delimit `module_init`'s span.
    fn module_init_block(&mut self, block: AstNode<'_>, top: bool) {
        for_each_named_child(block, |stmt| {
            if top {
                self.init_stmt = Some(stmt.span());
            }
            self.module_init_stmt(stmt);
        });
        if top {
            self.init_stmt = None;
        }
    }

    /// Lowers the calls of one module-level statement into `module_init`.
    fn module_init_stmt(&mut self, stmt: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let kind_id = stmt.kind_id();
        if kind_id == ks.function_definition {
            // A `def` statement evaluates its defaults (and annotations) when it runs; the
            // body runs only when called.
            self.definition_time_exprs(stmt, None, None);
        } else if kind_id == ks.import_statement
            || kind_id == ks.import_from_statement
            || kind_id == ks.type_alias_statement
            || kind_id == ks.comment
        {
            // Nothing runs that calls into the workspace.
        } else if kind_id == ks.decorated_definition {
            if let Some(def) = stmt.child_by_field_id(fs.definition) {
                // Decorators (and a function's defaults) run, and the decorators are applied
                // to what is defined, when the `def` or `class` statement does.
                self.definition_time_exprs(def, Some(stmt), None);
                if def.kind_id() == ks.class_definition {
                    self.module_init_stmt(def);
                }
            }
        } else if kind_id == ks.class_definition {
            if let Some(body) = stmt.child_by_field_id(fs.body) {
                let name = self.field_text(stmt, fs.name);
                self.walk_class_body_exprs(body, name.as_deref());
            }
        } else if kind_id == ks.expression_statement {
            if let Some(expr) = stmt.named_child(0) {
                self.walk_rhs(expr);
            }
        } else if ks.is_nested_def_container(stmt) {
            // `if`, `for`, `while`, `with`, `try` and their clauses: conditions, iterables and
            // context managers are expressions, bodies are statement lists.
            for_each_named_child(stmt, |child| {
                if ks.is_nested_def_container(child) || child.kind_id() == ks.block {
                    self.module_init_block(child, false);
                } else {
                    self.module_init_stmt(child);
                }
            });
        } else {
            self.walk(stmt);
        }
    }

    /// Walks the value side of a module-level or class-body expression statement: the right
    /// side of an assignment (chained `a = b = f()` included), whose names [`Self::block`]
    /// already bound, or the whole expression.
    fn walk_rhs(&mut self, expr: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let mut is_alias = false;
        let mut value = expr;
        while value.kind_id() == ks.assignment || value.kind_id() == ks.augmented_assignment {
            let (left_opt, type_opt, right_opt) = three_fields(value, fs.left, fs.type_, fs.right);
            let Some(right) = right_opt else {
                return;
            };
            if value.kind_id() == ks.assignment {
                let type_alias = type_opt.is_some_and(|ann| {
                    let text = self.text(ann);
                    text == "TypeAlias" || text.ends_with(".TypeAlias")
                });
                let lhs_alias = left_opt
                    .filter(|left| left.kind_id() == ks.identifier)
                    .is_some_and(|left| {
                        self.is_alias_expression(right)
                            && self.names_type_alias(self.text(left), right)
                    });
                is_alias |= type_alias || lhs_alias;
            }
            value = right;
        }
        self.with_type_use(is_alias, |lowerer| lowerer.walk(value));
    }

    /// Walks the statements of a class body that run when the class statement does: every
    /// one but nested `def`s and classes (lowered on their own). Assignments walk only their
    /// value: the class attribute they bind is recorded by [`Self::class_attribute`].
    fn walk_class_body_exprs(&mut self, body: AstNode<'_>, class: Option<&str>) {
        let ks = kinds();
        let fs = fields();
        let methods = self.class_body_def_names(body);
        let owner = class.map(|name| (name, &methods));
        for_each_named_child(body, |stmt| {
            let kind_id = stmt.kind_id();
            let defined = if kind_id == ks.decorated_definition {
                stmt.child_by_field_id(fs.definition)
            } else {
                Some(stmt)
            };
            let decorated = (kind_id == ks.decorated_definition).then_some(stmt);
            if let Some(def) = defined
                && (def.kind_id() == ks.function_definition || def.kind_id() == ks.class_definition)
            {
                // A method's decorators and defaults run with the class body; so does a
                // nested class's body.
                self.definition_time_exprs(def, decorated, owner);
                if def.kind_id() == ks.class_definition
                    && let Some(inner_body) = def.child_by_field_id(fs.body)
                {
                    let inner = self.field_text(def, fs.name).map(|inner| {
                        class.map_or_else(|| inner.clone(), |outer| format!("{outer}.{inner}"))
                    });
                    self.walk_class_body_exprs(inner_body, inner.as_deref());
                }
                return;
            }
            if kind_id == ks.expression_statement {
                if let Some(expr) = stmt.named_child(0) {
                    if expr.kind_id() == ks.assignment {
                        if let Some(rhs) = expr.child_by_field_id(fs.right) {
                            self.walk(rhs);
                        }
                    } else {
                        self.walk(expr);
                    }
                }
            } else {
                self.walk(stmt);
            }
        });
    }

    /// Extracts generic type parameters declared on a class via PEP 695 (`class Box[T]:`),
    /// `Generic[T]` / `Protocol[T]` bases, or `TypeVar` arguments in generic bases.
    fn class_type_params(
        &self,
        type_parameters: Option<AstNode<'_>>,
        raw_bases: &[String],
    ) -> Vec<String> {
        let mut out: Vec<String> = Vec::new();
        if let Some(params_node) = type_parameters {
            for_each_named_child(params_node, |child| {
                let raw = self.text(child).trim();
                let param_name = raw
                    .split([':', '='])
                    .next()
                    .unwrap_or(raw)
                    .trim()
                    .trim_start_matches('*');
                if !param_name.is_empty() && !out.iter().any(|seen| seen == param_name) {
                    out.push(param_name.to_owned());
                }
            });
        }
        for base in raw_bases {
            let Some((head, inner)) = split_generic(base) else {
                continue;
            };
            let explicit_generic = matches!(last_segment(head), "Generic" | "Protocol");
            for arg in split_top_level(inner, ',') {
                let trimmed = arg.trim().trim_start_matches('*');
                let param_name = split_generic(trimmed)
                    .filter(|(outer, _)| last_segment(outer) == "Unpack")
                    .map_or(trimmed, |(_, unpacked)| unpacked.trim());
                let include = explicit_generic
                    || self.type_vars.contains_key(param_name)
                    || (!self.module_classes.contains(param_name)
                        && is_likely_imported_type_var(param_name));
                if include
                    && !param_name.is_empty()
                    && !out.iter().any(|seen| {
                        seen.split_once(": ").map_or(seen.as_str(), |(n, _)| n) == param_name
                    })
                {
                    let entry = self
                        .type_vars
                        .get(param_name)
                        .and_then(Option::as_deref)
                        .map_or_else(
                            || param_name.to_owned(),
                            |bound| format!("{param_name}: {bound}"),
                        );
                    out.push(entry);
                }
            }
        }
        out
    }

    /// Lowers a class-body assignment (`name: T = ...` or `name = Cls(...)`) into a field.
    fn class_attribute(&mut self, node: AstNode<'_>, ctx: &ClassCtx) {
        let ks = kinds();
        let fs = fields();
        let (left_opt, written_type, raw_right) = three_fields(node, fs.left, fs.type_, fs.right);
        let type_opt = written_type.filter(|ann| !is_bare_qualifier(self.text(*ann)));
        let right_opt = raw_right.map(unwrap_chained_assignment);
        if let Some(chained) = raw_right.filter(|rhs| rhs.kind_id() == ks.assignment) {
            self.class_attribute(chained, ctx);
        }
        let Some(left) = left_opt else {
            return;
        };
        if left.kind_id() != ks.identifier {
            return;
        }
        let name = self.text(left).to_owned();
        self.record_class_value(ctx, &name, right_opt);
        let Some(annotation) = type_opt else {
            if let Some(rhs) = right_opt {
                if rhs.kind_id() == ks.call
                    && let Some(ctor_ty) = self.constructor_type(rhs)
                    && !is_dynamic_annotation(&ctor_ty)
                {
                    let qualified = qualify_nested(&ctor_ty, ctx);
                    // A class-level default is one of the values the attribute holds: a
                    // `self.name = Other()` anywhere in the class widens it.
                    self.add_or_widen_field(ctx.type_idx, &name, &qualified, left.span());
                    return;
                }
                if let Some(dict_ty) = self.dict_literal_field_type(rhs) {
                    self.add_field(ctx.type_idx, &name, &dict_ty, left.span());
                    return;
                }
            }
            self.class_value_reference(ctx.type_idx, &name, right_opt);
            return;
        };
        let annotation_text = qualify_nested(self.text(annotation), ctx);
        self.declare_field(ctx.type_idx, &name, &annotation_text, left.span());
    }

    /// Infers `dict[Any, V]` from a non-empty class-body dict literal whose values are
    /// constructor calls (e.g. `handlers = {"a": HandlerA(), "b": HandlerB()}`).
    fn dict_literal_field_type(&self, rhs: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let mut expr = unwrap_parens(rhs);
        // Also unwrap `immutabledict({...})` / `dict({...})` single-dict-arg wrapper calls.
        if expr.kind_id() == ks.call
            && let Some(args) = expr.child_by_field_id(fs.arguments)
        {
            let mut single = None;
            let mut count = 0_usize;
            for_each_named_child(args, |child| {
                if child.kind_id() != ks.comment {
                    count = count.saturating_add(1);
                    single = Some(child);
                }
            });
            if count == 1
                && let Some(arg) = single
                && arg.kind_id() == ks.dictionary
            {
                expr = arg;
            }
        }
        if expr.kind_id() != ks.dictionary {
            return None;
        }
        let mut value_types = Vec::new();
        let mut all_typed = true;
        for_each_named_child(expr, |child| {
            if child.kind_id() == ks.comment {
                return;
            }
            if let Some(val) = child.child_by_field_id(fs.value) {
                let ty = if val.kind_id() == ks.call {
                    self.constructor_type(val)
                        .filter(|ctor| !is_dynamic_annotation(ctor))
                } else {
                    None
                };
                if let Some(ctor_ty) = ty {
                    if !value_types.contains(&ctor_ty) {
                        value_types.push(ctor_ty);
                    }
                } else {
                    all_typed = false;
                }
            } else {
                all_typed = false;
            }
        });
        if !all_typed || value_types.is_empty() {
            return None;
        }
        Some(format!("dict[Any, {}]", value_types.join(" | ")))
    }

    /// Records the one class a class attribute is assigned in the class body
    /// (`session_class = Session`, `json_class: type[Base] = Default`); a second assignment, a
    /// receiver store or any other value leaves it with none.
    fn record_class_value(&mut self, ctx: &ClassCtx, name: &str, value: Option<AstNode<'_>>) {
        let ks = kinds();
        let class = value
            .filter(|right| {
                let kind_id = right.kind_id();
                kind_id == ks.identifier || kind_id == ks.attribute
            })
            .map(|right| self.text(right).to_owned())
            .filter(|text| {
                is_type_reference(text)
                    && !self.type_vars.contains_key(text)
                    && !ctx.nested_classes.contains(text)
                    && !ctx.stored_attrs.contains(name)
            });
        let key = (ctx.type_idx, name.to_owned());
        let recorded = if self.class_values.contains_key(&key) {
            None
        } else {
            class
        };
        drop(self.class_values.insert(key, recorded));
    }

    /// Collects the attributes stored through a receiver anywhere in a class body.
    fn receiver_stores(&self, node: AstNode<'_>, stored: &mut FxHashSet<String>) {
        let mut cursor = node.walk();
        self.receiver_stores_cursor(&mut cursor, stored);
    }

    /// Recursive cursor worker for [`Self::receiver_stores`].
    fn receiver_stores_cursor(&self, cursor: &mut TreeCursor<'_>, stored: &mut FxHashSet<String>) {
        let node = AstNode::new(cursor.node());
        let ks = kinds();
        let fs = fields();
        let kind_id = node.kind_id();
        if kind_id == ks.assignment || kind_id == ks.augmented_assignment {
            let (left_opt, right_opt) = two_fields(node, fs.left, fs.right);
            let attr = left_opt
                .filter(|left| left.kind_id() == ks.attribute)
                .and_then(|left| {
                    let (obj_opt, attr_opt) = two_fields(left, fs.object, fs.attribute);
                    obj_opt
                        .filter(|object| object.kind_id() == ks.identifier)
                        .and(attr_opt)
                })
                .map(|attr_node| self.text(attr_node));
            if let Some(stored_attr) = attr
                && !stored.contains(stored_attr)
            {
                let _: bool = stored.insert(stored_attr.to_owned());
            }
            if kind_id == ks.assignment
                && let Some(right) = right_opt
                && (right.kind_id() == ks.assignment || right.kind_id() == ks.augmented_assignment)
            {
                self.receiver_stores(right, stored);
            }
            return;
        }
        for_each_named_child_cursor(cursor, |child_cursor| {
            let child = AstNode::new(child_cursor.node());
            if ks.can_contain_assignment(child) {
                self.receiver_stores_cursor(child_cursor, stored);
            }
        });
    }

    /// Collects instance attributes assigned known callables across the methods of a class
    /// body (`self._fn = self._fn_safe` / `self._fn_unsafe`, or conditional expressions).
    fn collect_callable_attrs(
        &self,
        body: AstNode<'_>,
        methods: &FxHashSet<String>,
        out: &mut FxHashMap<String, BTreeSet<AttrCallableTarget>>,
    ) {
        self.collect_class_body_callable_attrs(body, methods, out);
        out.retain(|_, targets| {
            targets.iter().any(|target| match target {
                AttrCallableTarget::SelfMethod(_) | AttrCallableTarget::ModuleFunction(_) => true,
                AttrCallableTarget::Opaque => false,
            })
        });
    }

    /// Walks class-body statements (including `if` / `else` blocks, excluding nested classes)
    /// to scan every non-static method for callable attribute assignments.
    fn collect_class_body_callable_attrs(
        &self,
        block: AstNode<'_>,
        methods: &FxHashSet<String>,
        out: &mut FxHashMap<String, BTreeSet<AttrCallableTarget>>,
    ) {
        let ks = kinds();
        let fs = fields();
        for_each_named_child(block, |child| {
            let kind_id = child.kind_id();
            if kind_id == ks.function_definition {
                self.scan_method_def_callable_attrs(child, None, methods, out);
            } else if kind_id == ks.decorated_definition {
                if let Some(def) = child
                    .child_by_field_id(fs.definition)
                    .filter(|inner_def| inner_def.kind_id() == ks.function_definition)
                {
                    self.scan_method_def_callable_attrs(def, Some(child), methods, out);
                }
            } else if kind_id == ks.block {
                self.collect_class_body_callable_attrs(child, methods, out);
            } else if ks.is_compound_statement(kind_id) {
                for_each_named_child(child, |inner| {
                    if ks.is_compound_statement(inner.kind_id()) {
                        self.collect_class_body_callable_attrs(inner, methods, out);
                    }
                });
            } else {
                // Other class-body statement.
            }
        });
    }

    /// Scans one method definition for `self.<attr> = ...` callable assignments.
    fn scan_method_def_callable_attrs(
        &self,
        func: AstNode<'_>,
        decorated: Option<AstNode<'_>>,
        methods: &FxHashSet<String>,
        out: &mut FxHashMap<String, BTreeSet<AttrCallableTarget>>,
    ) {
        let ks = kinds();
        let fs = fields();
        let mut is_static = false;
        if let Some(deco) = decorated {
            for_each_named_child(deco, |child| {
                if !is_static
                    && child.kind_id() == ks.decorator
                    && let Some(expr) = child.named_child(0)
                    && self.decorator_name(expr) == "staticmethod"
                {
                    is_static = true;
                }
            });
        }
        if is_static {
            return;
        }
        let (param_opt, body_opt) = two_fields(func, fs.parameters, fs.body);
        let Some(param_list) = param_opt else {
            return;
        };
        let (Some(receiver), params, _) = self.params(param_list, true) else {
            return;
        };
        let param_names: FxHashSet<String> =
            params.into_iter().filter_map(|param| param.name).collect();
        if let Some(body) = body_opt {
            self.scan_method_callable_attrs(body, &receiver, methods, &param_names, out);
        }
    }

    /// Recursively scans a method body for assignments to `receiver.<attr>`.
    fn scan_method_callable_attrs(
        &self,
        node: AstNode<'_>,
        receiver: &str,
        methods: &FxHashSet<String>,
        params: &FxHashSet<String>,
        out: &mut FxHashMap<String, BTreeSet<AttrCallableTarget>>,
    ) {
        let mut cursor = node.walk();
        self.scan_method_callable_attrs_cursor(&mut cursor, receiver, methods, params, out);
    }

    /// Recursive cursor worker for [`Self::scan_method_callable_attrs`].
    fn scan_method_callable_attrs_cursor(
        &self,
        cursor: &mut TreeCursor<'_>,
        receiver: &str,
        methods: &FxHashSet<String>,
        params: &FxHashSet<String>,
        out: &mut FxHashMap<String, BTreeSet<AttrCallableTarget>>,
    ) {
        let node = AstNode::new(cursor.node());
        let ks = kinds();
        let fs = fields();
        let kind_id = node.kind_id();
        if kind_id == ks.class_definition {
            return;
        }
        if kind_id == ks.function_definition {
            let (param_opt, body_opt) = two_fields(node, fs.parameters, fs.body);
            let mut inner_params = params.clone();
            if let Some(param_list) = param_opt {
                let (_, nested_params, _) = self.params(param_list, false);
                inner_params.extend(nested_params.into_iter().filter_map(|param| param.name));
            }
            if let Some(body) = body_opt {
                self.scan_method_callable_attrs(body, receiver, methods, &inner_params, out);
            }
            return;
        }
        if kind_id == ks.assignment {
            let (left_opt, rhs) = two_fields(node, fs.left, fs.right);
            if let Some(left) = left_opt
                && let Some(attr) = self.receiver_assigned_attr_target(left, receiver, methods)
                && let Some(rhs_node) = rhs
            {
                self.collect_attr_callable_rhs(
                    rhs_node,
                    receiver,
                    methods,
                    params,
                    out.entry(attr).or_default(),
                );
            }
            if let Some(rhs_node) = rhs
                && (rhs_node.kind_id() == ks.assignment
                    || rhs_node.kind_id() == ks.augmented_assignment)
            {
                self.scan_method_callable_attrs(rhs_node, receiver, methods, params, out);
            }
            return;
        }
        if kind_id == ks.augmented_assignment {
            if let Some(left) = node.child_by_field_id(fs.left)
                && let Some(attr) = self.receiver_assigned_attr_target(left, receiver, methods)
            {
                let _: bool = out
                    .entry(attr)
                    .or_default()
                    .insert(AttrCallableTarget::Opaque);
            }
            return;
        }
        for_each_named_child_cursor(cursor, |child_cursor| {
            let child = AstNode::new(child_cursor.node());
            if ks.can_contain_assignment(child) {
                self.scan_method_callable_attrs_cursor(
                    child_cursor,
                    receiver,
                    methods,
                    params,
                    out,
                );
            }
        });
    }

    /// Returns `attr` when `target` is `receiver.attr` and `attr` is not a method defined
    /// directly on the class.
    fn receiver_assigned_attr_target(
        &self,
        target: AstNode<'_>,
        receiver: &str,
        methods: &FxHashSet<String>,
    ) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        if target.kind_id() != ks.attribute {
            return None;
        }
        let (obj_opt, attr_opt) = two_fields(target, fs.object, fs.attribute);
        let is_receiver = obj_opt.is_some_and(|object| {
            object.kind_id() == ks.identifier && self.text(object) == receiver
        });
        if !is_receiver {
            return None;
        }
        let attr = self.text(attr_opt?);
        (!methods.contains(attr)).then(|| attr.to_owned())
    }

    /// Classifies the right-hand side of `self.<attr> = rhs` into callable targets.
    fn collect_attr_callable_rhs(
        &self,
        rhs: AstNode<'_>,
        receiver: &str,
        methods: &FxHashSet<String>,
        params: &FxHashSet<String>,
        targets: &mut BTreeSet<AttrCallableTarget>,
    ) {
        let ks = kinds();
        let fs = fields();
        let kind_id = rhs.kind_id();
        if kind_id == ks.none_kw {
            // `None` adds no callable target.
        } else if kind_id == ks.parenthesized_expression {
            if let Some(inner) = rhs.named_child(0) {
                self.collect_attr_callable_rhs(inner, receiver, methods, params, targets);
            } else {
                let _: bool = targets.insert(AttrCallableTarget::Opaque);
            }
        } else if kind_id == ks.conditional_expression {
            if let Some((then_branch, else_branch)) = conditional_branches(rhs) {
                self.collect_attr_callable_rhs(then_branch, receiver, methods, params, targets);
                self.collect_attr_callable_rhs(else_branch, receiver, methods, params, targets);
            } else {
                let _: bool = targets.insert(AttrCallableTarget::Opaque);
            }
        } else if kind_id == ks.boolean_operator {
            let (op_opt, left_opt, right_opt) = three_fields(rhs, fs.operator, fs.left, fs.right);
            if op_opt.is_some_and(|op| self.text(op) == "or")
                && let (Some(left_arm), Some(right_arm)) = (left_opt, right_opt)
            {
                self.collect_attr_callable_rhs(left_arm, receiver, methods, params, targets);
                self.collect_attr_callable_rhs(right_arm, receiver, methods, params, targets);
            } else {
                let _: bool = targets.insert(AttrCallableTarget::Opaque);
            }
        } else if kind_id == ks.call {
            let (func_opt, args_opt) = two_fields(rhs, fs.function, fs.arguments);
            let callee = func_opt.map(|node| self.text(node));
            let args = args_opt.map_or_else(Vec::new, collect_named_children);
            if let (Some(callee_name), [_, value]) = (callee, args.as_slice())
                && last_segment(callee_name) == "cast"
                && value.kind_id() != ks.keyword_argument
            {
                self.collect_attr_callable_rhs(*value, receiver, methods, params, targets);
            } else {
                let _: bool = targets.insert(AttrCallableTarget::Opaque);
            }
        } else if kind_id == ks.attribute {
            let (obj_opt, attr_opt) = two_fields(rhs, fs.object, fs.attribute);
            if let (Some(object), Some(attr_node)) = (obj_opt, attr_opt)
                && object.kind_id() == ks.identifier
                && self.text(object) == receiver
            {
                let attr = self.text(attr_node);
                if methods.contains(attr) {
                    let _: bool = targets.insert(AttrCallableTarget::SelfMethod(attr.to_owned()));
                    return;
                }
            }
            let _: bool = targets.insert(AttrCallableTarget::Opaque);
        } else if kind_id == ks.identifier {
            let ident = self.text(rhs);
            let is_module_fn = !params.contains(ident)
                && self.module_defs.contains(ident)
                && !self.module_classes.contains(ident)
                && !is_camel_case(ident);
            if is_module_fn {
                let _: bool = targets.insert(AttrCallableTarget::ModuleFunction(ident.to_owned()));
            } else {
                let _: bool = targets.insert(AttrCallableTarget::Opaque);
            }
        } else {
            let _: bool = targets.insert(AttrCallableTarget::Opaque);
        }
    }

    /// The one class `receiver.attr()` constructs inside class `ctx`: a class nested directly
    /// in `ctx` (`self._CookieCompatResponse(...)`), else the class the class body assigns
    /// `attr`, else `T` of an `attr: type[T]` field. A method or an attribute with no such
    /// class has none.
    fn class_object_target(&self, ctx: &ClassCtx, attr: &str) -> Option<String> {
        if ctx.methods.contains(attr) {
            return None;
        }
        if ctx.nested_classes.contains(attr) && !ctx.stored_attrs.contains(attr) {
            return Some(format!("{}.{attr}", ctx.name));
        }
        let key = (ctx.type_idx, attr.to_owned());
        self.class_values
            .get(&key)
            .cloned()
            .flatten()
            .or_else(|| self.declared_class_object(&key))
    }

    /// The type `receiver.attr()` returns: a class nested directly in `ctx`, else `T` of an
    /// `attr: type[T]` field (a subclass the attribute holds is still a `T`), else the one
    /// class the class body assigns `attr`.
    fn class_object_result(&self, ctx: &ClassCtx, attr: &str) -> Option<String> {
        if ctx.methods.contains(attr) {
            return None;
        }
        if ctx.nested_classes.contains(attr) && !ctx.stored_attrs.contains(attr) {
            return Some(format!("{}.{attr}", ctx.name));
        }
        let key = (ctx.type_idx, attr.to_owned());
        self.declared_class_object(&key)
            .or_else(|| self.class_values.get(&key).cloned().flatten())
    }

    /// `T` of a class's `attr: type[T]` field or `@property -> type[T]`, when it names one class
    /// (resolving bounded `TypeVar`s to their bound).
    fn declared_class_object(&self, key: &(usize, String)) -> Option<String> {
        let (type_idx, attr) = key;
        if !self.class_object_fields.contains(key) {
            return None;
        }
        self.hir
            .types
            .get(*type_idx)?
            .fields
            .iter()
            .find(|field| field.name.as_deref() == Some(attr.as_str()))
            .and_then(|field| {
                let head = type_head(&field.type_name);
                match self.type_vars.get(head) {
                    Some(Some(bound)) => Some(type_head(bound).to_owned()),
                    Some(None) => None,
                    None => Some(head.to_owned()),
                }
            })
            .filter(|ty| self.constructible(ty))
    }

    /// `T` of `attr` when `ctx` (or a same-file base class) declares `attr: type[T]` or
    /// `@property def attr(self) -> type[T]`.
    fn class_object_field_target(&self, ctx: &ClassCtx, attr: &str) -> Option<String> {
        if let Some(found) = self.declared_class_object(&(ctx.type_idx, attr.to_owned())) {
            return Some(found);
        }
        let mut seen: FxHashSet<String> = ctx.lineage.clone();
        let mut queue: Vec<String> = ctx.lineage.iter().cloned().collect();
        while let Some(base_name) = queue.pop() {
            for (idx, decl) in self.hir.types.iter().enumerate() {
                if decl.name == base_name {
                    if let Some(found) = self.declared_class_object(&(idx, attr.to_owned())) {
                        return Some(found);
                    }
                    for field in &decl.fields {
                        if field.name.is_none() {
                            let head = type_head(&field.type_name);
                            if seen.insert(head.to_owned()) {
                                queue.push(head.to_owned());
                            }
                        }
                    }
                }
            }
        }
        None
    }

    /// Whether a `type[T]` names one class to construct: not an unbounded type variable or a
    /// dynamic or builtin type.
    fn constructible(&self, ty: &str) -> bool {
        is_instance_type(ty) && is_dotted_name(ty) && !self.type_vars.contains_key(ty)
    }

    /// Records the class an unannotated class attribute refers to: a class object
    /// (`session_class = SecureCookieSession`) or an instance (`testing = ConfigAttribute[bool](...)`).
    ///
    /// Only an unaddressable `name[Type]` entry is added: the attribute's runtime type is not
    /// known (a descriptor instance reads as its value, a class object is not an instance), so
    /// attribute lookups must not see it. It only feeds the type DAG.
    fn class_value_reference(&mut self, type_idx: usize, name: &str, value: Option<AstNode<'_>>) {
        let ks = kinds();
        let fs = fields();
        let Some(right) = value else {
            return;
        };
        let right_kind = right.kind_id();
        let target = if right_kind == ks.identifier || right_kind == ks.attribute {
            right
        } else if right_kind == ks.call {
            let Some(func) = right.child_by_field_id(fs.function) else {
                return;
            };
            if func.kind_id() == ks.subscript {
                let Some(generic) = func.child_by_field_id(fs.value) else {
                    return;
                };
                generic
            } else {
                func
            }
        } else {
            return;
        };
        let target_kind = target.kind_id();
        if target_kind != ks.identifier && target_kind != ks.attribute {
            return;
        }
        let reference = self.text(target).to_owned();
        if !is_type_reference(&reference) {
            return;
        }
        let Some(decl) = self.hir.types.get_mut(type_idx) else {
            return;
        };
        let synthetic = format!("{name}[{reference}]");
        if decl
            .fields
            .iter()
            .any(|field| field.name.as_deref() == Some(synthetic.as_str()))
        {
            return;
        }
        decl.fields
            .push(Field::new(Some(synthetic), reference, right.span()));
    }

    /// Adds a named field (plus synthetic entries for nested type references) to a class.
    fn add_field(&mut self, type_idx: usize, name: &str, annotation: &str, span: Span) {
        let Some(decl) = self.hir.types.get_mut(type_idx) else {
            return;
        };
        if decl
            .fields
            .iter()
            .any(|field| field.name.as_deref() == Some(name))
        {
            return;
        }
        let primary = clean_annotation(annotation).unwrap_or_else(|| annotation.trim().to_owned());
        let primary_head = type_head(&primary).to_owned();
        if self.callable_protocols.contains(&primary_head) {
            let _: bool = self.protocol_callable_fields.insert(name.to_owned());
        }
        decl.fields
            .push(Field::new(Some(name.to_owned()), primary, span));
        if is_class_object_annotation(annotation) {
            let _: bool = self.class_object_fields.insert((type_idx, name.to_owned()));
        }
        let mut seen = BTreeSet::from([primary_head]);
        for reference in type_references(annotation) {
            let head = type_head(&reference).to_owned();
            if is_annotation_type_name(&head) && seen.insert(head) {
                // Bracketed names never collide with attribute lookups; they only feed
                // type-DAG edges for `Optional[List[Foo]]`-style nested references.
                let synthetic = format!("{name}[{reference}]");
                decl.fields
                    .push(Field::new(Some(synthetic), reference, span));
            }
        }
    }

    /// Returns a function's cleaned return annotation.
    ///
    /// A `@property`'s annotated type is also recorded as a field of its class: reading
    /// `obj.prop` yields that type, so `obj.prop.method()` dispatches on it.
    fn return_types(
        &mut self,
        return_type: Option<AstNode<'_>>,
        short_name: &str,
        decl_span: Span,
        class: Option<&ClassCtx>,
        decorator_names: &[String],
        is_fixture_fn: bool,
    ) -> Vec<String> {
        let return_types = return_type.map_or_else(Vec::new, |ret| {
            let text = self.text(ret);
            let stripped = unquote(strip_outer_parens(unquote(text)));
            if stripped.is_empty() || matches!(stripped, "None" | "NoReturn" | "Never") {
                return Vec::new();
            }
            if let Some(guarded) = type_guard_target(text) {
                return vec!["bool".to_owned(), guarded];
            }
            let written = clean_annotation(text).unwrap_or_else(|| text.trim().to_owned());
            let tuple_check = if self
                .typing_tuple_aliases
                .iter()
                .any(|alias| written.starts_with(alias.as_str()))
            {
                split_generic(&written)
                    .filter(|(head, _)| self.typing_tuple_aliases.contains(*head))
                    .map_or_else(|| written.clone(), |(_, inner)| format!("Tuple[{inner}]"))
            } else {
                written.clone()
            };
            if let Some(elems) = tuple_elements(&tuple_check)
                && elems.iter().any(Option::is_some)
            {
                return elems
                    .into_iter()
                    .map(|elem| {
                        let Some(ty) = elem.filter(|ty| !is_dynamic_annotation(ty)) else {
                            return String::new();
                        };
                        if class.is_some() && is_self_annotation(&ty) {
                            "Self".to_owned()
                        } else {
                            ty
                        }
                    })
                    .collect();
            }
            if is_dynamic_annotation(&written) {
                return Vec::new();
            }
            // `-> Self` (or `te.Self`, `typing.Self`) normalizes to `"Self"` so the core
            // substitutes the concrete receiver subclass on inherited calls.
            let cleaned = if class.is_some() && is_self_annotation(&written) {
                "Self".to_owned()
            } else {
                written
            };
            vec![
                context_manager_return(decorator_names, is_fixture_fn, &cleaned).unwrap_or(cleaned),
            ]
        });
        if let (true, Some(ctx), [ret]) =
            (is_property(decorator_names), class, return_types.as_slice())
        {
            self.property_field(ctx.type_idx, short_name, ret, decl_span);
            if return_type.is_some_and(|ret_node| is_class_object_annotation(self.text(ret_node))) {
                let _: bool = self
                    .class_object_fields
                    .insert((ctx.type_idx, short_name.to_owned()));
            }
        }
        return_types
    }

    /// Adds `name: ret` to the fields of the class at `type_idx` unless it has `name` already.
    fn property_field(&mut self, type_idx: usize, name: &str, ret: &str, span: Span) {
        if is_dynamic_annotation(ret) {
            return;
        }
        let effective = match self.type_vars.get(type_head(ret)) {
            Some(Some(bound)) => bound.as_str(),
            Some(None) => return,
            None => ret,
        };
        let Some(decl) = self.hir.types.get_mut(type_idx) else {
            return;
        };
        if decl
            .fields
            .iter()
            .all(|field| field.name.as_deref() != Some(name))
        {
            decl.fields.push(Field::new(
                Some(name.to_owned()),
                effective.to_owned(),
                span,
            ));
        }
    }

    /// Lowers a module-level assignment into a global binding.
    fn module_assignment(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let (left_opt, written_type, raw_right) = three_fields(node, fs.left, fs.type_, fs.right);
        let type_opt = written_type.filter(|ann| !is_bare_qualifier(self.text(*ann)));
        let right_opt = raw_right.map(unwrap_chained_assignment);
        if let Some(chained) = raw_right.filter(|rhs| rhs.kind_id() == ks.assignment) {
            self.module_assignment(chained);
        }
        let Some(left) = left_opt else {
            return;
        };
        if left.kind_id() != ks.identifier {
            return;
        }
        let name = self.text(left).to_owned();
        if name == "_" {
            return;
        }
        self.record_function_table(&name, right_opt, node.span());
        // `T = TypeVar("T", bound=B)` is a type parameter, not a runtime value bound to
        // `ext::typing.TypeVar`: record a `TypeDecl::Alias` to its bound for cross-module
        // importers without adding to `self.type_aliases` (so same-file generic signatures
        // still see `T` as a type parameter), and skip unbounded `TypeVar`s so references do
        // not leak into `ext::typing`.
        if let Some(bound_opt) = self.type_vars.get(&name).cloned() {
            if let Some(bound) = bound_opt {
                self.hir.types.push(TypeDecl::new(
                    name,
                    TypeKind::Alias,
                    Vec::new(),
                    Vec::new(),
                    Vec::new(),
                    Some(bound),
                    node.span(),
                ));
            }
            return;
        }
        // Post-hoc class decorators (`Factory = _add_hash(Factory)`) or runtime fallbacks for
        // `if TYPE_CHECKING: def f(...)` stubs (`f = operator.attrgetter(...)`) rebind a name
        // already declared as a class or function in this module; emitting a global binding would
        // shadow that definition.
        if type_opt.is_none() && self.module_defs.contains(&name) {
            return;
        }
        if type_opt.is_none()
            && let Some(right) = right_opt
            && self.try_module_reexport_import(&name, right, node.span())
        {
            return;
        }
        let source = if let Some(annotation) = type_opt {
            let text = self.text(annotation).to_owned();
            if text == "TypeAlias" || text.ends_with(".TypeAlias") {
                if let Some(right) = right_opt {
                    let target = self.text(unwrap_parens(right)).to_owned();
                    self.push_alias(&name, &target, Some(right), node.span());
                }
                return;
            }
            (!is_dynamic_annotation(&text)).then(|| {
                let cleaned = clean_annotation(&text).unwrap_or_else(|| text.trim().to_owned());
                drop(self.module_types.insert(name.clone(), cleaned));
                annotation_binding(&text)
            })
        } else if let Some(right) = right_opt.filter(|right| {
            self.is_alias_expression(*right) && self.names_type_alias(&name, *right)
        }) {
            let target = self.text(unwrap_parens(right)).to_owned();
            self.push_alias(&name, &target, Some(right), node.span());
            return;
        } else if let Some(target) = right_opt.and_then(|right| self.new_type_target(right)) {
            // `UserId = NewType("UserId", Base)`: a value of it has every method of `Base`.
            self.push_alias(&name, &target, None, node.span());
            return;
        } else {
            let alternatives =
                right_opt.map_or_else(Vec::new, |value| self.function_alternatives(value));
            if !alternatives.is_empty() {
                let node_span = node.span();
                for alt_source in alternatives {
                    self.hir.bindings.push(Binding::new(
                        name.clone(),
                        alt_source,
                        None,
                        self.file_span,
                        node_span,
                    ));
                }
                return;
            }
            if let Some(right) = right_opt {
                self.emit_module_imported_table_read(&name, right, node.span());
            }
            right_opt.and_then(|right| self.classify_rhs(right))
        };
        if let Some(binding_source) = source {
            if let BindingSource::ExplicitType { type_name } = &binding_source
                && is_instance_type(type_name)
            {
                drop(self.module_types.insert(name.clone(), type_name.clone()));
            }
            self.hir.bindings.push(Binding::new(
                name,
                binding_source,
                None,
                self.file_span,
                node.span(),
            ));
        }
    }

    /// Emits module-level `#fn_table_read:` marker bindings when `right` reads an imported
    /// workspace function table.
    fn emit_module_imported_table_read(&mut self, name: &str, right: AstNode<'_>, span: Span) {
        if let Some((table_expr, default_extra)) = self.imported_table_read(right) {
            self.hir.bindings.push(Binding::new(
                name.to_owned(),
                BindingSource::FieldAccess {
                    expr: format!("{FN_TABLE_READ_PREFIX}{table_expr}"),
                },
                None,
                self.file_span,
                span,
            ));
            if let Some(extra) = default_extra {
                self.hir.bindings.push(
                    Binding::new(name.to_owned(), extra, None, self.file_span, span)
                        .with_possible(Some(PossibleReason::ReassignableBinding)),
                );
            }
        }
    }

    /// Lowers a module-level re-export alias (`sql_util = _sql_util` after `from pkg import util
    /// as _sql_util`) into an [`Import`] binding `name` to the imported module or submodule.
    fn try_module_reexport_import(&mut self, name: &str, right: AstNode<'_>, span: Span) -> bool {
        if right.kind_id() != kinds().identifier {
            return false;
        }
        let rhs_name = self.text(right);
        if rhs_name == name {
            return false;
        }
        let Some(imp) = self
            .hir
            .imports
            .iter()
            .rev()
            .find(|imp| {
                !imp.is_glob && imp.alias.as_deref().or(imp.symbol.as_deref()) == Some(rhs_name)
            })
            .cloned()
        else {
            return false;
        };
        if imp.symbol.is_none() {
            let mod_root = imp.path.split('.').next().unwrap_or(&imp.path);
            if imp.path.starts_with('.') || !is_stdlib_module(mod_root) {
                drop(
                    self.imported_module_paths
                        .insert(name.to_owned(), imp.path.clone()),
                );
            }
            self.hir.imports.push(Import::new(
                imp.path,
                None,
                Some(name.to_owned()),
                false,
                span,
            ));
            return true;
        }
        if let Some(sym) = imp.symbol.as_deref()
            && !is_camel_case(sym)
            && !is_acronym_class(sym)
            && !self.used_as_type(rhs_name)
            && !self.used_as_type(name)
        {
            let submodule = if imp.path.ends_with('.') {
                format!("{}{sym}", imp.path)
            } else {
                format!("{}.{sym}", imp.path)
            };
            let mod_root = imp.path.split('.').next().unwrap_or(&imp.path);
            if imp.path.starts_with('.') || !is_stdlib_module(mod_root) {
                drop(
                    self.imported_module_paths
                        .insert(name.to_owned(), submodule.clone()),
                );
            }
            self.hir.imports.push(Import::new(
                submodule,
                None,
                Some(name.to_owned()),
                false,
                span,
            ));
            return true;
        }
        false
    }

    /// Classifies an optional right-hand side.
    fn classify_opt(&self, right: Option<AstNode<'_>>) -> Option<BindingSource> {
        self.classify_rhs(right?)
    }

    /// Lowers `type X = Y` into an alias type.
    fn type_alias(&mut self, node: AstNode<'_>) {
        let fs = fields();
        let (left_opt, right_opt) = two_fields(node, fs.left, fs.right);
        let Some(name_node) = left_opt else {
            return;
        };
        let Some(target_node) = right_opt else {
            return;
        };
        let name = self.text(name_node);
        let target = self.text(unwrap_parens(target_node)).to_owned();
        let head = name.split('[').next().unwrap_or(name).trim().to_owned();
        self.push_alias(&head, &target, Some(target_node), node.span());
    }

    /// Whether `name = right`, `right` a type expression ([`Self::is_alias_expression`]), is
    /// a type alias by its name: a `CamelCase` name, any name of a `typing` union/`Annotated`, or an
    /// upper-case name bound to a bare class (`URL = Url`, marshmallow `fields.URL`).
    fn names_type_alias(&self, name: &str, right: AstNode<'_>) -> bool {
        let trimmed = name.trim_start_matches('_');
        let inner = unwrap_parens(right);
        is_camel_case(trimmed)
            || self.is_typing_union(inner)
            || (inner.kind_id() == kinds().identifier
                && trimmed.chars().next().is_some_and(char::is_uppercase))
    }

    /// Returns `true` if a module-level right-hand side is a typing alias expression
    /// (`Annotated[...]`, `Optional[...]`, `Union[...]`).
    fn is_alias_expression(&self, right: AstNode<'_>) -> bool {
        let ks = kinds();
        let expr = unwrap_parens(right);
        let kind_id = expr.kind_id();
        if kind_id == ks.identifier {
            let text = self.text(expr);
            return self.module_classes.contains(text)
                || self.imported_classes.contains(text)
                || self.type_aliases.contains_key(text);
        }
        if kind_id == ks.binary_operator {
            return self.is_union_expression(expr);
        }
        if kind_id != ks.subscript {
            return false;
        }
        let text = self.text(expr);
        split_generic(text).is_some_and(|(head, _)| {
            let name = last_segment(head);
            // A typing construct or builtin container (`set[TypeModelOrEnum]`,
            // `Literal["a", "b"]`) is a type expression, and so is a parametrized class of
            // the file (`IntBox = Box[int]`); `Rows = table["rows"]` is not.
            TYPING_NAMES.contains(&name)
                || BUILTIN_TYPES.contains(&name)
                || self.std_container_class(head)
                || (head == name
                    && (self.module_classes.contains(name) || self.imported_classes.contains(name)))
                || (head.contains('.')
                    && (is_camel_case(name) || is_acronym_class(name))
                    && self.local(head.split('.').next().unwrap_or("")).is_none())
        })
    }

    /// Returns `true` for `Union[...]` / `Optional[...]` / `Annotated[...]`, a type whatever its
    /// name's case (e.g. `LN = Union[Leaf, Node]`, `session_dep = Annotated[Session, ...]`).
    fn is_typing_union(&self, right: AstNode<'_>) -> bool {
        let inner = unwrap_parens(right);
        inner.kind_id() == kinds().subscript
            && split_generic(self.text(inner)).is_some_and(|(head, _)| {
                matches!(last_segment(head), "Union" | "Optional" | "Annotated")
            })
    }

    /// Returns `true` for a PEP 604 union of types (`str | list[str] | APIKey | OAuth2`): every
    /// operand is a type expression (a builtin, a generic, a forward reference or a `CamelCase`
    /// name), so `Perm.READ | Perm.WRITE` flag values are not aliases.
    fn is_union_expression(&self, node: AstNode<'_>) -> bool {
        let ks = kinds();
        let fs = fields();
        let mut operands = Vec::new();
        let mut stack = vec![node];
        while let Some(current) = stack.pop() {
            if current.kind_id() == ks.binary_operator {
                let (op_opt, lhs_opt, rhs_opt) =
                    three_fields(current, fs.operator, fs.left, fs.right);
                let is_pipe = op_opt.is_some_and(|op| self.text(op) == "|");
                let (Some(lhs), Some(rhs)) = (lhs_opt, rhs_opt) else {
                    return false;
                };
                if !is_pipe {
                    return false;
                }
                stack.push(lhs);
                stack.push(rhs);
            } else {
                operands.push(current);
            }
        }
        operands.iter().all(|operand| {
            let text = self.text(*operand);
            let kind_id = operand.kind_id();
            if kind_id == ks.subscript {
                // `Converter[Any, Any]`, `_ValidatorType[_T]`: a project generic.
                self.is_alias_expression(*operand)
                    || split_generic(text).is_some_and(|(head, _)| is_type_reference(head))
            } else if kind_id == ks.string || kind_id == ks.none_kw {
                true
            } else if kind_id == ks.identifier {
                BUILTIN_TYPES.contains(&text) || is_type_reference(text)
            } else if kind_id == ks.attribute {
                is_type_reference(text)
            } else {
                false
            }
        })
    }

    /// Cleans a parameter annotation and expands same-file type aliases.
    fn param_type(&self, raw: &str) -> String {
        let cleaned = clean_annotation(raw).unwrap_or_else(|| raw.trim().to_owned());
        self.type_aliases.get(&cleaned).cloned().unwrap_or(cleaned)
    }

    /// The base type of a `NewType("Name", Base)` call (`typing.NewType`, however imported),
    /// as written.
    fn new_type_target(&self, value: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        if value.kind_id() != ks.call {
            return None;
        }
        let (func_opt, args_opt) = two_fields(value, fs.function, fs.arguments);
        let written = self.text(func_opt?);
        let canonical = self.imported_name(written)?;
        if !matches!(
            canonical.as_str(),
            "typing.NewType" | "typing_extensions.NewType"
        ) {
            return None;
        }
        let args = collect_non_comment_children(args_opt?);
        let [_, base] = args.as_slice() else {
            return None;
        };
        (base.kind_id() != ks.keyword_argument).then(|| self.text(*base).to_owned())
    }

    /// Pushes an alias [`TypeDecl`] plus fields for every type referenced by `target` and
    /// `#dep:` marker fields for `Annotated[..., Depends(fn) / Security(fn)]` dependencies.
    fn push_alias(
        &mut self,
        name: &str,
        target: &str,
        target_node: Option<AstNode<'_>>,
        span: Span,
    ) {
        let primary = clean_annotation(target).unwrap_or_else(|| target.trim().to_owned());
        drop(self.type_aliases.insert(name.to_owned(), primary.clone()));
        let primary_head = type_head(&primary).to_owned();
        let mut fields = Vec::new();
        let mut seen = BTreeSet::from([primary_head]);
        for reference in type_references(target) {
            let head = type_head(&reference).to_owned();
            if is_annotation_type_name(&head) && seen.insert(head) {
                fields.push(Field::new(Some(format!("[{reference}]")), reference, span));
            }
        }
        if let Some(node) = target_node {
            let mut deps = Vec::new();
            self.collect_annotated_deps(node, &mut deps);
            for (idx, (dep_expr, dep_span)) in deps.into_iter().enumerate() {
                fields.push(Field::new(
                    Some(format!("{}{idx}", hir::ANNOTATED_DEP_PREFIX)),
                    dep_expr,
                    dep_span,
                ));
            }
        }
        // `X = Y` names `Y` itself (PY4-3): an importer of `X` gets `Y`, external or not.
        fields.push(Field::new(
            Some(hir::TRANSPARENT_ALIAS_FIELD.to_owned()),
            String::new(),
            span,
        ));
        self.hir.types.push(TypeDecl::new(
            name.to_owned(),
            TypeKind::Alias,
            Vec::new(),
            fields,
            Vec::new(),
            Some(primary),
            span,
        ));
    }

    /// Lowers a `decorated_definition` (class or function plus its decorators).
    fn decorated(&mut self, node: AstNode<'_>, class_ctx: Option<&Rc<ClassCtx>>) {
        let ks = kinds();
        let Some(def) = node.child_by_field_id(fields().definition) else {
            return;
        };
        let def_kind = def.kind_id();
        if def_kind == ks.class_definition {
            self.class_def(def, Some(node), class_ctx.map(Rc::as_ref));
        } else if def_kind == ks.function_definition {
            let _: Option<usize> = self.function(def, Some(node), class_ctx);
        } else {
            // Other decorated definition.
        }
    }

    /// Lowers a `function_definition` (free function, method, or nested `def`).
    ///
    /// Returns the index of the new callable.
    fn function(
        &mut self,
        node: AstNode<'_>,
        decorated: Option<AstNode<'_>>,
        class_ctx: Option<&Rc<ClassCtx>>,
    ) -> Option<usize> {
        let parts = def_parts(node);
        let short_name = self.text(parts.name?).to_owned();
        let decorator_names = self.collect_decorators(decorated);
        let is_static = decorator_names.iter().any(|name| name == "staticmethod");

        let (name, owner, direct_class, kind) = self.fn_identity(&short_name, class_ctx);
        if self.should_skip_stub_fn(
            &short_name,
            &decorator_names,
            parts.body,
            direct_class.as_deref(),
        ) {
            self.record_stub_signature(
                &parts,
                owner,
                &short_name,
                node.span(),
                direct_class.as_deref(),
                &decorator_names,
                is_static,
            );
            return None;
        }
        let has_receiver = direct_class.is_some() && !is_static;
        let (receiver, mut params, arity) = parts.parameters.map_or_else(
            || (None, Vec::new(), Arity::default()),
            |list| self.params(list, has_receiver),
        );
        let decl_span = decorated.map_or_else(|| node.span(), AstNode::span);
        let is_fixture_fn = self.record_function_decorators_meta(
            decorated,
            node,
            &short_name,
            &name,
            owner.as_deref(),
            direct_class.as_deref(),
            decl_span,
            &mut params,
        );
        let (class_receiver, return_types) = self.infer_function_returns(
            &parts,
            owner.as_deref(),
            &short_name,
            decl_span,
            direct_class.as_deref(),
            &decorator_names,
            is_fixture_fn,
            receiver.as_deref(),
            has_receiver,
            &mut params,
        );
        let is_callable_prop_getter = is_callable_property_getter(
            &decorator_names,
            &return_types,
            direct_class.as_deref(),
            &short_name,
        );
        self.maybe_record_getitem_elem(
            &short_name,
            direct_class.as_deref(),
            &return_types,
            decl_span,
        );
        let callable_idx = self.push_callable(
            &name,
            kind,
            owner.as_deref(),
            &params,
            return_types,
            decl_span,
            &decorator_names,
            is_fixture_fn,
            direct_class.as_deref(),
            parts.body,
            arity.is_variadic || is_callable_prop_getter,
            arity.optional,
            &short_name,
        );
        let span = decorated.map_or(decl_span, AstNode::span);
        let has_nested_defs = self.enter_fn_scope(
            callable_idx,
            name,
            owner.as_deref(),
            direct_class,
            receiver.as_deref(),
            class_receiver,
            arity.class_objects,
            arity.unpacked_params,
            &params,
            &arity.variadic_params,
            is_static,
            span,
            decl_span,
            parts.body,
        );
        self.maybe_emit_param_dependency_refs(&parts, callable_idx);
        self.walk_body(&parts, decorated, has_nested_defs, callable_idx);
        drop(self.scopes.pop());
        Some(callable_idx)
    }

    /// Records module/class-scoped fixture definition and `@singledispatch` implementation
    /// metadata from a function's decorators, returning whether the function is a pytest fixture.
    #[expect(
        clippy::too_many_arguments,
        reason = "forwards declaration metadata for decorator inspection"
    )]
    fn record_function_decorators_meta(
        &mut self,
        decorated: Option<AstNode<'_>>,
        node: AstNode<'_>,
        short_name: &str,
        name: &str,
        owner: Option<&str>,
        direct_class: Option<&ClassCtx>,
        decl_span: Span,
        params: &mut [Param],
    ) -> bool {
        let fixture_exposed =
            decorated.and_then(|deco| self.decorated_fixture_exposed_name(deco, short_name));
        if self.scopes.is_empty() {
            if let Some(exposed_name) = &fixture_exposed {
                self.record_module_fixture_binding(
                    exposed_name,
                    name,
                    owner,
                    direct_class,
                    decl_span,
                );
            }
            if let Some(deco_node) = decorated {
                self.record_dispatch_impls(deco_node, node, decl_span, owner, params);
            }
        }
        fixture_exposed.is_some()
    }

    /// Emits a module- or class-scoped [`hir::FIXTURE_DEF_PREFIX`] binding for a `@pytest.fixture`.
    fn record_module_fixture_binding(
        &mut self,
        exposed_name: &str,
        name: &str,
        owner: Option<&str>,
        direct_class: Option<&ClassCtx>,
        decl_span: Span,
    ) {
        let scope_span = direct_class.map_or(self.file_span, |ctx| ctx.scope_span);
        let target = owner.map_or_else(|| name.to_owned(), |cls| format!("{cls}.{name}"));
        self.hir.bindings.push(Binding::new(
            format!("{}{exposed_name}", hir::FIXTURE_DEF_PREFIX),
            BindingSource::FunctionValue { target },
            None,
            scope_span,
            decl_span,
        ));
    }

    /// Computes `class_receiver` and the inferred/annotated return types for a callable.
    #[expect(
        clippy::too_many_arguments,
        reason = "forwards function declaration parts for return type inference"
    )]
    fn infer_function_returns(
        &mut self,
        parts: &DefParts<'_>,
        owner: Option<&str>,
        short_name: &str,
        decl_span: Span,
        direct_class: Option<&ClassCtx>,
        decorator_names: &[String],
        is_fixture_fn: bool,
        receiver: Option<&str>,
        has_receiver: bool,
        params: &mut [Param],
    ) -> (Option<String>, Vec<String>) {
        let mut return_types = self.return_types(
            parts.return_type,
            short_name,
            decl_span,
            direct_class,
            decorator_names,
            is_fixture_fn,
        );
        self.apply_stub_signature(owner, short_name, &mut return_types, params);
        let class_receiver = owner.map(str::to_owned).filter(|_| {
            short_name == "__new__" || decorator_names.iter().any(|deco| deco == "classmethod")
        });
        self.infer_classmethod_return(
            parts.body,
            class_receiver.as_deref(),
            receiver,
            &mut return_types,
        );
        let instance_receiver = receiver
            .filter(|_| has_receiver && class_receiver.is_none() && !is_property(decorator_names));
        self.infer_returns_self(parts.body, instance_receiver, &mut return_types);
        self.infer_yielded_return(parts, decorator_names, is_fixture_fn, &mut return_types);
        (class_receiver, return_types)
    }

    /// Emits `function_ref` edges from `callable_idx` for `Depends`/`Security` parameters when
    /// the callable has a body.
    fn maybe_emit_param_dependency_refs(&mut self, parts: &DefParts<'_>, callable_idx: usize) {
        if self
            .hir
            .callables
            .get(callable_idx)
            .is_some_and(|callable| callable.has_body)
            && let Some(param_list) = parts.parameters
        {
            self.emit_param_dependency_refs(param_list, callable_idx);
        }
    }

    /// Emits `function_ref` edges from `callable_idx` for FastAPI/Starlette/Litestar
    /// dependency markers (`Depends(fn)`, `Security(fn)`) inside parameter annotations and
    /// defaults.
    fn emit_param_dependency_refs(&mut self, params: AstNode<'_>, callable_idx: usize) {
        let fs = fields();
        for_each_named_child(params, |param| {
            let (val_opt, type_opt) = two_fields(param, fs.value, fs.type_);
            if let Some(ty) = type_opt {
                self.scan_dependency_calls(ty, callable_idx);
            }
            if let Some(value) = val_opt {
                self.scan_dependency_calls(value, callable_idx);
            }
        });
    }

    /// Extracts the dependency target node from a `Depends(arg)` or `Security(arg)` call.
    fn dependency_marker_target<'tree>(&self, call: AstNode<'tree>) -> Option<AstNode<'tree>> {
        let ks = kinds();
        let fs = fields();
        if call.kind_id() != ks.call {
            return None;
        }
        let (func_opt, args_opt) = two_fields(call, fs.function, fs.arguments);
        let func = func_opt?;
        if !self.is_dependency_marker(func) {
            return None;
        }
        let args = args_opt?;
        let mut dep_arg = None;
        let mut kw_dep = None;
        for_each_named_child(args, |arg| {
            if arg.kind_id() == ks.comment {
                return;
            }
            if arg.kind_id() == ks.keyword_argument {
                if kw_dep.is_none()
                    && let (Some(name_node), Some(val)) = two_fields(arg, fs.name, fs.value)
                    && self.text(name_node) == "dependency"
                {
                    kw_dep = Some(val);
                }
            } else if dep_arg.is_none()
                && arg.kind_id() != ks.list_splat
                && arg.kind_id() != ks.dictionary_splat
            {
                dep_arg = Some(arg);
            } else {
                // Additional positional arguments.
            }
        });
        dep_arg.or(kw_dep)
    }

    /// Collects `(target_expr, span)` for every `Depends(arg)` / `Security(arg)` inside
    /// `Annotated[Base, <meta>...]` metadata of a type alias RHS.
    fn collect_annotated_deps(&self, node: AstNode<'_>, out: &mut Vec<(String, Span)>) {
        let ks = kinds();
        let fs = fields();
        let inner = unwrap_parens(node);
        let kind_id = inner.kind_id();
        if kind_id == ks.function_definition
            || kind_id == ks.class_definition
            || kind_id == ks.lambda
        {
            return;
        }
        let annotated_args: Option<Vec<AstNode<'_>>> = if kind_id == ks.subscript
            && let Some(value) = inner.child_by_field_id(fs.value)
            && last_segment(self.text(unwrap_parens(value))) == "Annotated"
        {
            let mut args = Vec::new();
            for_each_named_child(inner, |child| {
                if !child.same_range(value) && child.kind_id() != ks.comment {
                    args.push(child);
                }
            });
            if args.len() == 1
                && let Some(only) = args.first().copied()
                && (only.kind_id() == ks.expression_list || only.kind_id() == ks.tuple)
            {
                args = collect_non_comment_children(only);
            }
            Some(args)
        } else if kind_id != ks.subscript
            && inner.named_child_count() == 2
            && let (Some(head_node), Some(params_node)) =
                (inner.named_child(0), inner.named_child(1))
            && last_segment(self.text(unwrap_parens(head_node))) == "Annotated"
            && self.text(params_node).trim_start().starts_with('[')
        {
            Some(collect_non_comment_children(params_node))
        } else {
            None
        };
        if let Some(arg_nodes) = annotated_args {
            for (idx, arg) in arg_nodes.into_iter().enumerate() {
                if idx == 0 {
                    self.collect_annotated_deps(arg, out);
                } else {
                    self.scan_annotated_meta_deps(arg, out);
                }
            }
            return;
        }
        for_each_named_child(inner, |child| {
            self.collect_annotated_deps(child, out);
        });
    }

    /// Scans an `Annotated` metadata argument subtree for `Depends(target)` / `Security(target)`.
    fn scan_annotated_meta_deps(&self, node: AstNode<'_>, out: &mut Vec<(String, Span)>) {
        let ks = kinds();
        let kind_id = node.kind_id();
        if kind_id == ks.function_definition
            || kind_id == ks.class_definition
            || kind_id == ks.lambda
        {
            return;
        }
        if let Some(target) = self.dependency_marker_target(node) {
            let val = unwrap_parens(target);
            let expr_text = self.text(val).trim().to_owned();
            if !expr_text.is_empty() {
                out.push((expr_text, val.span()));
            }
        }
        for_each_named_child(node, |child| {
            self.scan_annotated_meta_deps(child, out);
        });
    }

    /// Recursively scans an expression or annotation subtree for `Depends(arg)` / `Security(arg)`
    /// calls and emits a `function_ref` [`CallSite`] from `callable_idx` for their target.
    fn scan_dependency_calls(&mut self, node: AstNode<'_>, callable_idx: usize) {
        let ks = kinds();
        let kind_id = node.kind_id();
        if kind_id == ks.function_definition
            || kind_id == ks.class_definition
            || kind_id == ks.lambda
        {
            return;
        }
        if let Some(target) = self.dependency_marker_target(node) {
            self.emit_value_ref_for(target, callable_idx, true);
        }
        for_each_named_child(node, |child| {
            self.scan_dependency_calls(child, callable_idx);
        });
    }

    /// Returns `true` when `func` names `Depends` or `Security` (bare, qualified, or imported).
    fn is_dependency_marker(&self, func: AstNode<'_>) -> bool {
        let text = self.text(unwrap_parens(func));
        if matches!(last_segment(text), "Depends" | "Security") {
            return true;
        }
        self.imported_name(text)
            .is_some_and(|resolved| matches!(last_segment(&resolved), "Depends" | "Security"))
    }

    /// Walks the body of the function whose scope was just pushed, after binding the pytest
    /// fixtures its parameters request: those of a test (a function or method named
    /// `test..`) and of a fixture.
    fn walk_body(
        &mut self,
        parts: &DefParts<'_>,
        decorated: Option<AstNode<'_>>,
        has_nested_defs: bool,
        callable_idx: usize,
    ) {
        if self.fixture_requesters.contains(&callable_idx) {
            self.request_fixtures(parts, decorated, callable_idx);
        }
        self.walk_function(parts.body, has_nested_defs);
    }

    /// Lowers what pytest does with the parameters and marks of a test function or fixture:
    /// a parameter without a default (not shadowed by `@pytest.mark.parametrize` without
    /// `indirect`) names a fixture, and `@pytest.mark.usefixtures` (including module/class
    /// `pytestmark`) requests named fixtures. Each requested fixture is a `function_ref`
    /// ([`FIXTURE_MARKER`]), and an unannotated parameter holds what the fixture returns or
    /// yields.
    ///
    /// Note: `autouse=True` fixtures do not emit automatic per-test `function_ref` edges when
    /// unrequested, avoiding `O(tests * autouse_fixtures)` noise without call-site source
    /// evidence.
    fn request_fixtures(
        &mut self,
        parts: &DefParts<'_>,
        decorated: Option<AstNode<'_>>,
        callable_idx: usize,
    ) {
        let ks = kinds();
        let is_test_fn = self
            .hir
            .callables
            .get(callable_idx)
            .is_some_and(|callable| callable.name.starts_with("test"));
        let mut marks = if is_test_fn {
            let mut inherited = self.module_pytest_marks.clone();
            if let Some(ctx) = self.scope().and_then(|scope| scope.class_ctx.as_ref()) {
                inherited
                    .parametrized
                    .extend(ctx.pytest_marks.parametrized.iter().cloned());
                inherited
                    .usefixtures
                    .extend(ctx.pytest_marks.usefixtures.iter().cloned());
            }
            inherited
        } else {
            PytestMarks::default()
        };
        if let Some(deco_node) = decorated {
            self.collect_marks_from_decorated(deco_node, &mut marks);
        }
        for (name, mark_span) in marks.usefixtures {
            if marks.parametrized.contains(&name) {
                continue;
            }
            self.hir.calls.push(
                CallSite::new(
                    name,
                    Some(FIXTURE_MARKER.to_owned()),
                    Vec::new(),
                    Some(callable_idx),
                    mark_span,
                )
                .with_function_reference(true),
            );
        }
        let (Some(list), Some(body)) = (parts.parameters, parts.body) else {
            return;
        };
        let receiver = self.scope().and_then(|scope| scope.receiver.clone());
        let class_fixtures = self
            .scope()
            .and_then(|scope| scope.class_ctx.as_ref())
            .map_or_default(|ctx| ctx.class_fixture_names.clone());
        let mut requested: Vec<(String, bool, Span)> = Vec::new();
        for_each_named_child(list, |param| {
            let untyped = param.kind_id() == ks.identifier;
            let name_node = if untyped {
                Some(param)
            } else if param.kind_id() == ks.typed_parameter {
                param
                    .named_child(0)
                    .filter(|inner| inner.kind_id() == ks.identifier)
            } else {
                None
            };
            if let Some(node) = name_node {
                requested.push((self.text(node).to_owned(), untyped, param.span()));
            }
        });
        for (name, untyped, span) in requested {
            // A plain function of this file that shares the name is no fixture: the name is
            // then a parametrized argument or a plugin's fixture.
            if receiver.as_deref() == Some(name.as_str())
                || name == "request"
                || marks.parametrized.contains(&name)
                || (self.module_defs.contains(&name)
                    && !self.fixture_fns.contains(&name)
                    && !class_fixtures.contains(&name))
            {
                continue;
            }
            let marker = Some(FIXTURE_MARKER.to_owned());
            self.hir.calls.push(
                CallSite::new(name.clone(), marker, Vec::new(), Some(callable_idx), span)
                    .with_function_reference(true),
            );
            if untyped {
                self.hir.bindings.push(Binding::new(
                    name.clone(),
                    BindingSource::CallReturn {
                        expr: format!("{FIXTURE_MARKER}.{name}()"),
                        return_index: 0,
                    },
                    Some(callable_idx),
                    body.span(),
                    span,
                ));
            }
        }
    }

    /// Creates, seeds, and pushes a [`FnScope`] for a callable, returning whether it has nested defs.
    #[expect(clippy::too_many_arguments, reason = "forwards callable scope fields")]
    fn enter_fn_scope(
        &mut self,
        callable_idx: usize,
        name: String,
        owner: Option<&str>,
        direct_class: Option<Rc<ClassCtx>>,
        receiver: Option<&str>,
        class_receiver: Option<String>,
        class_objects: FxHashSet<String>,
        unpacked_params: FxHashSet<String>,
        params: &[Param],
        variadic_params: &[(String, String)],
        is_static: bool,
        span: Span,
        decl_span: Span,
        body: Option<AstNode<'_>>,
    ) -> bool {
        let body_start = body.map_or(span.end_byte, AstNode::start_byte_u32);
        let super_base = direct_class
            .as_ref()
            .and_then(|ctx| ctx.super_base.clone())
            .filter(|_| !is_static);
        let mut scope = FnScope::new(
            callable_idx,
            name,
            direct_class,
            receiver.map(str::to_owned),
            class_receiver,
            class_objects,
            unpacked_params,
            span,
            body_start,
        );
        let sig = Signature {
            owner,
            receiver,
            super_base: super_base.as_deref(),
            params,
            variadic_params,
            decl_span,
        };
        self.bind_signature(&mut scope, &sig);
        if let Some(body_node) = body {
            self.prescan_nested(body_node, &mut scope);
        }
        let has_nested_defs = !scope.nested.is_empty();
        self.scopes.push(scope);
        has_nested_defs
    }

    /// Pushes a lowered [`Callable`] into `self.hir.callables` and returns its index.
    #[expect(
        clippy::too_many_arguments,
        reason = "forwards callable metadata fields"
    )]
    fn push_callable(
        &mut self,
        name: &str,
        kind: CallableKind,
        owner: Option<&str>,
        params: &[Param],
        return_types: Vec<String>,
        decl_span: Span,
        decorator_names: &[String],
        is_fixture_fn: bool,
        direct_class: Option<&ClassCtx>,
        body: Option<AstNode<'_>>,
        is_variadic: bool,
        optional_params: u32,
        short_name: &str,
    ) -> usize {
        let callable_idx = self.hir.callables.len();
        let stub_body = body.is_some_and(|body_node| self.is_stub_body(body_node));
        let in_protocol = direct_class.is_some_and(|ctx| ctx.is_protocol);
        self.hir.callables.push(
            Callable::new(
                name.to_owned(),
                kind,
                owner.map(str::to_owned),
                self.signature_type_vars(params, &return_types),
                params.to_vec(),
                return_types,
                decl_span,
            )
            .with_property(is_property(decorator_names))
            .with_body(!is_declaration_only(
                decorator_names,
                in_protocol,
                stub_body,
            ))
            .with_overload_signature(is_overload(decorator_names))
            .with_arity(is_variadic, optional_params)
            .with_visibility(name_visibility(short_name)),
        );
        if short_name.starts_with("test") || is_fixture_fn {
            let _: bool = self.fixture_requesters.insert(callable_idx);
        }
        callable_idx
    }

    /// Saves return and parameter types from a skipped `@overload` or `if TYPE_CHECKING:` stub
    /// so an unannotated runtime definition in the same scope inherits them.
    #[expect(
        clippy::too_many_arguments,
        reason = "forwards function declaration parts"
    )]
    fn record_stub_signature(
        &mut self,
        parts: &DefParts<'_>,
        owner: Option<String>,
        short_name: &str,
        decl_span: Span,
        direct_class: Option<&ClassCtx>,
        decorator_names: &[String],
        is_static: bool,
    ) {
        let stub_rets = self.return_types(
            parts.return_type,
            short_name,
            decl_span,
            direct_class,
            decorator_names,
            false,
        );
        let has_receiver = direct_class.is_some() && !is_static;
        let (_, stub_params, _) = parts.parameters.map_or_else(
            || (None, Vec::new(), Arity::default()),
            |list| self.params(list, has_receiver),
        );
        if stub_rets.is_empty() && stub_params.iter().all(|param| param.type_name.is_empty()) {
            return;
        }
        let entry = self
            .stub_signatures
            .entry((owner, short_name.to_owned()))
            .or_default();
        if entry.return_types.is_empty() && !stub_rets.is_empty() {
            entry.return_types = stub_rets;
        }
        for param in stub_params {
            if let Some(pname) = param.name
                && !param.type_name.is_empty()
            {
                let _: &mut String = entry.param_types.entry(pname).or_insert(param.type_name);
            }
        }
    }

    /// Fills in missing return and parameter types on a runtime definition from a previously
    /// skipped `@overload` / `if TYPE_CHECKING:` stub of the same `(owner, short_name)`.
    ///
    /// For `__getitem__`, a runtime implementation annotated with `Union[Self/Container, T]`
    /// collapses to the container arm under single-type cleaning, whereas the first `@overload`
    /// (`key: int | str -> T`) gives the element type expected by iteration and indexing.
    fn apply_stub_signature(
        &self,
        owner: Option<&str>,
        short_name: &str,
        return_types: &mut Vec<String>,
        params: &mut [Param],
    ) {
        let Some(stub) = self
            .stub_signatures
            .get(&(owner.map(str::to_owned), short_name.to_owned()))
        else {
            return;
        };
        if (return_types.is_empty() || short_name == "__getitem__") && !stub.return_types.is_empty()
        {
            return_types.clone_from(&stub.return_types);
        }
        for param in params {
            if param.type_name.is_empty()
                && let Some(pname) = param.name.as_deref()
                && let Some(ty) = stub.param_types.get(pname)
            {
                param.type_name.clone_from(ty);
            }
        }
    }

    /// Synthesizes `#elem` on a class defining `def __getitem__(self, key) -> V` or
    /// `def __iter__(self) -> Iterator[V]` when no container base already declared it.
    fn maybe_record_getitem_elem(
        &mut self,
        short_name: &str,
        direct_class: Option<&ClassCtx>,
        return_types: &[String],
        decl_span: Span,
    ) {
        let elem_opt = if short_name == "__getitem__" {
            return_types
                .first()
                .filter(|ty| !is_dynamic_annotation(ty) && !is_self_annotation(ty))
                .cloned()
        } else if short_name == "__iter__" {
            return_types
                .first()
                .and_then(|ty| element_type(ty))
                .filter(|ty| !is_dynamic_annotation(ty) && !is_self_annotation(ty))
        } else {
            None
        };
        if let Some(elem_ty) = elem_opt
            && let Some(ctx) = direct_class
            && let Some(decl) = self.hir.types.get_mut(ctx.type_idx)
            && !decl
                .fields
                .iter()
                .any(|field| field.name.as_deref() == Some("#elem"))
        {
            decl.fields
                .push(Field::new(Some("#elem".to_owned()), elem_ty, decl_span));
        }
    }

    /// Collects the normalized names of the decorators of a decorated definition.
    fn collect_decorators(&self, decorated: Option<AstNode<'_>>) -> Vec<String> {
        let ks = kinds();
        let mut names = Vec::new();
        if let Some(deco) = decorated {
            for_each_named_child(deco, |child| {
                if child.kind_id() == ks.decorator
                    && let Some(expr) = child.named_child(0)
                {
                    names.push(self.decorator_name(expr));
                }
            });
        }
        names
    }

    /// Returns `true` when `cond` tests `TYPE_CHECKING` (`TYPE_CHECKING` or `t.TYPE_CHECKING`).
    fn is_type_checking_cond(&self, cond: AstNode<'_>) -> bool {
        let inner = unwrap_parens(cond);
        let ks = kinds();
        (inner.kind_id() == ks.identifier || inner.kind_id() == ks.attribute)
            && last_segment(self.text(inner)) == "TYPE_CHECKING"
    }

    /// Whether a `@overload` stub or `if TYPE_CHECKING:` typing stub (`if TYPE_CHECKING: def f(): ...`)
    /// should be skipped because a non-overload implementation of `short_name` exists in the same
    /// scope.
    fn should_skip_stub_fn(
        &self,
        short_name: &str,
        decorator_names: &[String],
        body: Option<AstNode<'_>>,
        direct_class: Option<&ClassCtx>,
    ) -> bool {
        let is_stub = body.is_some_and(|body_node| self.is_stub_body(body_node));
        let skippable = is_overload(decorator_names)
            || (is_stub && self.in_type_checking && self.scopes.is_empty());
        if !skippable {
            return false;
        }
        direct_class.map_or_else(
            || {
                self.scopes.last().map_or_else(
                    || self.implemented_module_fns.contains(short_name),
                    |scope| scope.implemented_nested.contains(short_name),
                )
            },
            |ctx| ctx.implemented_methods.contains(short_name),
        )
    }

    /// Resolves a function's qualified name, owner class, direct enclosing class, and kind.
    fn fn_identity(
        &self,
        short_name: &str,
        class_ctx: Option<&Rc<ClassCtx>>,
    ) -> (String, Option<String>, Option<Rc<ClassCtx>>, CallableKind) {
        let (name, owner, direct_class) = self.scopes.last().map_or_else(
            || {
                (
                    short_name.to_owned(),
                    class_ctx.map(|ctx| ctx.name.clone()),
                    class_ctx.cloned(),
                )
            },
            |scope| {
                (
                    format!("{}.{short_name}", scope.path),
                    self.hir
                        .callables
                        .get(scope.callable)
                        .and_then(|callable| callable.owner_type.clone()),
                    None,
                )
            },
        );
        let kind = match (&direct_class, owner.is_some()) {
            (Some(ctx), _) if short_name == "__init__" => {
                // When a subclass defines `__init__` while inheriting a same-file base's
                // `__new__`, keeping `__init__` as a `Method` lets constructor resolution
                // emit both the subclass `__init__` and the inherited `__new__`.
                let inherits_same_file_new = !ctx.methods.contains("__new__")
                    && ctx
                        .lineage
                        .iter()
                        .any(|base| self.classes_with_new.contains(base));
                if inherits_same_file_new {
                    CallableKind::Method
                } else {
                    CallableKind::Constructor
                }
            }
            (Some(ctx), _)
                if short_name == "__new__"
                    && !ctx.lineage.iter().any(|base| {
                        matches!(
                            base.as_str(),
                            "Enum" | "IntEnum" | "StrEnum" | "Flag" | "IntFlag" | "ReprEnum"
                        )
                    }) =>
            {
                CallableKind::Constructor
            }
            (_, true) => CallableKind::Method,
            (_, false) => CallableKind::Function,
        };
        (name, owner, direct_class, kind)
    }

    /// Walks a function's decorators, parameter defaults and annotations, and body inside its
    /// (already pushed) scope.
    ///
    /// A declaration-only stub (`@overload`, protocol or abstract requirement) is not a graph
    /// node, so it owns no calls: its decorators, defaults and stub body are skipped.
    fn walk_function(&mut self, body: Option<AstNode<'_>>, has_nested_defs: bool) {
        let bodyless = self.scopes.last().is_some_and(|scope| {
            self.hir
                .callables
                .get(scope.callable)
                .is_some_and(|callable| !callable.has_body)
        });
        if bodyless {
            return;
        }
        if let Some(body_node) = body {
            self.walk(body_node);
            // Lower direct nested functions after the enclosing body so closures inherit
            // outer-scope bindings declared after the `def` statement.
            if has_nested_defs {
                self.walk_nested_functions(body_node);
            }
        }
    }

    /// Lowers direct nested `def` statements inside `node`, skipping nested classes and
    /// stopping at each nested function (which lowers its own nested functions).
    fn walk_nested_functions(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        for_each_named_child(node, |child| {
            let kind_id = child.kind_id();
            if kind_id == ks.class_definition {
                // Skip nested classes.
            } else if kind_id == ks.function_definition {
                // Its defaults run in this function, when the `def` statement does.
                self.definition_time_exprs(child, None, None);
                let _: Option<usize> = self.function(child, None, None);
            } else if kind_id == ks.decorated_definition {
                if let Some(def) = child.child_by_field_id(fs.definition)
                    && def.kind_id() == ks.function_definition
                {
                    self.definition_time_exprs(def, Some(child), None);
                    let _: Option<usize> = self.function(def, Some(child), None);
                }
            } else if ks.is_nested_def_container(child) {
                self.walk_nested_functions(child);
            } else {
                // Other statement.
            }
        });
    }

    /// Appends `"Self"` to `return_types` when an unannotated `@classmethod` body returns `cls(...)`
    /// (directly or via a single-hop local) on every non-`None` return path.
    fn infer_classmethod_return(
        &self,
        body: Option<AstNode<'_>>,
        class_receiver: Option<&str>,
        receiver: Option<&str>,
        return_types: &mut Vec<String>,
    ) {
        if return_types.is_empty()
            && class_receiver.is_some()
            && let (Some(recv_name), Some(body_node)) = (receiver, body)
            && self.classmethod_returns_cls(body_node, recv_name)
        {
            return_types.push("Self".to_owned());
        }
    }

    /// Returns `true` if an unannotated `@classmethod` body has at least one `return`
    /// statement and every non-`None` returned expression constructs `receiver(...)` (directly or
    /// through a local bound only to `receiver(...)`).
    fn classmethod_returns_cls(&self, body: AstNode<'_>, receiver: &str) -> bool {
        let ks = kinds();
        let fs = fields();
        let is_cls_call = |expr: AstNode<'_>| {
            unwrap_call_expr(expr)
                .and_then(|call| call.child_by_field_id(fs.function))
                .is_some_and(|func| func.kind_id() == ks.identifier && self.text(func) == receiver)
        };
        let mut cls_locals: FxHashMap<&str, bool> = FxHashMap::default();
        self.collect_cls_locals(body, receiver, &mut cls_locals);
        body_returns_only(body, self.src, true, &|expr| {
            let value = unwrap_parens(expr);
            is_cls_call(value)
                || (value.kind_id() == ks.identifier
                    && cls_locals.get(self.text(value)) == Some(&true))
        })
    }

    /// Records locals in `body` (skipping nested defs/classes/lambdas) whose every assignment
    /// constructs `receiver(...)`.
    fn collect_cls_locals<'src_ast>(
        &'src_ast self,
        node: AstNode<'src_ast>,
        receiver: &str,
        cls_locals: &mut FxHashMap<&'src_ast str, bool>,
    ) {
        let ks = kinds();
        let fs = fields();
        for_each_named_child(node, |child| {
            let kind_id = child.kind_id();
            if kind_id == ks.function_definition
                || kind_id == ks.class_definition
                || kind_id == ks.lambda
            {
                return;
            }
            if kind_id == ks.assignment {
                let (left_opt, _, right_opt) = three_fields(child, fs.left, fs.type_, fs.right);
                if let Some(left) = left_opt
                    && left.kind_id() == ks.identifier
                {
                    let name = self.text(left);
                    let is_cls = right_opt.and_then(unwrap_call_expr).is_some_and(|call| {
                        call.child_by_field_id(fs.function).is_some_and(|callee| {
                            callee.kind_id() == ks.identifier && self.text(callee) == receiver
                        })
                    });
                    let _: &mut bool = cls_locals
                        .entry(name)
                        .and_modify(|ok| *ok &= is_cls)
                        .or_insert(is_cls);
                }
            }
            self.collect_cls_locals(child, receiver, cls_locals);
        });
    }

    /// Types an unannotated instance method (of instance receiver `receiver`) whose every
    /// non-`None` `return` returns `self`, `self.__class__(...)`, or `type(self)(...)` as
    /// returning `Self`.
    fn infer_returns_self(
        &self,
        body: Option<AstNode<'_>>,
        receiver: Option<&str>,
        return_types: &mut Vec<String>,
    ) {
        let ks = kinds();
        let fs = fields();
        if return_types.is_empty()
            && let (Some(recv_name), Some(body_node)) = (receiver, body)
            && body_returns_only(body_node, self.src, true, &|expr| {
                let value = unwrap_parens(expr);
                if value.kind_id() == ks.identifier && self.text(value) == recv_name {
                    return true;
                }
                let Some(call) = unwrap_call_expr(value) else {
                    return false;
                };
                let Some(func) = call.child_by_field_id(fs.function).map(unwrap_parens) else {
                    return false;
                };
                if func.kind_id() == ks.attribute
                    && let (Some(obj), Some(attr)) = two_fields(func, fs.object, fs.attribute)
                {
                    let obj_unwrapped = unwrap_parens(obj);
                    return obj_unwrapped.kind_id() == ks.identifier
                        && self.text(obj_unwrapped) == recv_name
                        && self.text(attr) == "__class__";
                }
                if func.kind_id() == ks.call
                    && let Some(arg) = self.type_of_arg(func)
                {
                    let arg_unwrapped = unwrap_parens(arg);
                    return arg_unwrapped.kind_id() == ks.identifier
                        && self.text(arg_unwrapped) == recv_name;
                }
                false
            })
        {
            return_types.push("Self".to_owned());
        }
    }

    /// Types an unannotated generator by what it yields, as `-> Iterator[T]` would (through
    /// `@contextmanager`, the context manager of that value).
    fn infer_yielded_return(
        &self,
        parts: &DefParts<'_>,
        decorator_names: &[String],
        is_fixture_fn: bool,
        return_types: &mut Vec<String>,
    ) {
        if !return_types.is_empty() || parts.return_type.is_some() {
            return;
        }
        let Some(body) = parts.body else {
            return;
        };
        let ks = kinds();
        let (yielded, yields_known) = self.constructed(body, ks.yield_expr);
        if !yielded.is_empty() || !yields_known {
            if yields_known {
                let declared = format!("Iterator[{}]", yielded.join(" | "));
                return_types.push(
                    context_manager_return(decorator_names, is_fixture_fn, &declared)
                        .unwrap_or(declared),
                );
            }
            return;
        }
        // No generator: the class every `return` constructs (`return Client()`), a bare
        // `return` or `return None` aside, as an assignment of the same call is typed.
        let (returned, returns_known) = self.constructed(body, ks.return_statement);
        if returns_known && !returned.is_empty() {
            return_types.push(returned.join(" | "));
        }
    }

    /// The classes the `yield` expressions or `return` statements (`wanted`) of `body`
    /// construct (`yield Foo()`), and whether every one of them constructs a class: `false`
    /// when one delegates (`yield from xs`) or hands out any value that is no constructor
    /// call.
    fn constructed(&self, body: AstNode<'_>, wanted: u16) -> (Vec<String>, bool) {
        let mut made: Vec<String> = Vec::new();
        let mut known = true;
        let mut cursor = body.walk();
        self.scan_constructed(&mut cursor, wanted, &mut made, &mut known);
        (made, known)
    }

    /// Recursive worker for [`Self::constructed`], skipping nested defs, classes and lambdas.
    fn scan_constructed(
        &self,
        cursor: &mut TreeCursor<'_>,
        wanted: u16,
        made: &mut Vec<String>,
        known: &mut bool,
    ) {
        if !*known {
            return;
        }
        let node = AstNode::new(cursor.node());
        let ks = kinds();
        let kind_id = node.kind_id();
        if kind_id == ks.function_definition
            || kind_id == ks.class_definition
            || kind_id == ks.lambda
        {
            return;
        }
        if kind_id == wanted {
            let value = node.named_child(0).map(unwrap_parens);
            if wanted == ks.return_statement
                && value.is_none_or(|returned| self.text(returned) == "None")
            {
                return;
            }
            let class = value
                .filter(|handed| {
                    handed.kind_id() == ks.call && !self.text(node).starts_with("yield from")
                })
                .and_then(|handed| self.constructor_type(handed));
            match class {
                Some(name) if !made.contains(&name) => made.push(name),
                Some(_) => {}
                None => *known = false,
            }
            return;
        }
        for_each_named_child_cursor(cursor, |child_cursor| {
            self.scan_constructed(child_cursor, wanted, made, known);
        });
    }

    /// Seeds a new callable scope with inherited closure bindings, the receiver, `super()`,
    /// and typed parameters.
    fn bind_signature(&mut self, scope: &mut FnScope, sig: &Signature<'_>) {
        let callable_idx = scope.callable;
        let span = scope.span;
        let param_names: BTreeSet<&str> = sig
            .params
            .iter()
            .filter_map(|param| param.name.as_deref())
            .collect();
        self.inherit_parent_scope(scope, &param_names, sig.receiver);

        if let (Some(owner_name), Some(receiver_name)) = (sig.owner, sig.receiver) {
            self.push_local(
                callable_idx,
                receiver_name.to_owned(),
                BindingSource::ExplicitType {
                    type_name: owner_name.to_owned(),
                },
                span,
                sig.decl_span,
            );
        }
        if let Some(base) = sig.super_base {
            self.push_local(
                callable_idx,
                "super()".to_owned(),
                BindingSource::ExplicitType {
                    type_name: base.to_owned(),
                },
                span,
                sig.decl_span,
            );
            scope.has_super = true;
        }
        for param in sig.params {
            let Some(param_name) = param.name.clone() else {
                continue;
            };
            // `x: Any` (or `object`) types nothing: like an untyped parameter it only shadows.
            // Its binding has no type (`""`), so the resolver sees the local and never takes a
            // module global or import of the same name for it.
            if param.type_name.is_empty() || is_dynamic_annotation(&param.type_name) {
                let _: Option<bool> = scope.locals.insert(param_name.clone(), false);
                self.push_untyped_param(callable_idx, param_name, span, sig.decl_span);
                continue;
            }
            // A `TypeVar` parameter is typed by its bound; an unbounded one by nothing.
            let type_name = match self.type_vars.get(param.type_name.as_str()) {
                Some(Some(bound)) => bound.clone(),
                Some(None) => {
                    let _: Option<bool> = scope.locals.insert(param_name.clone(), false);
                    self.push_untyped_param(callable_idx, param_name, span, sig.decl_span);
                    continue;
                }
                None => param.type_name.clone(),
            };
            let _: Option<bool> = scope.locals.remove(&param_name);
            drop(
                scope
                    .param_types
                    .insert(param_name.clone(), type_name.clone()),
            );
            self.push_local(
                callable_idx,
                param_name,
                annotation_binding(&type_name),
                span,
                sig.decl_span,
            );
        }
        for (vname, vty) in sig.variadic_params {
            let _: Option<bool> = scope.locals.remove(vname);
            drop(scope.param_types.insert(vname.clone(), vty.clone()));
            self.push_local(
                callable_idx,
                vname.clone(),
                annotation_binding(vty),
                span,
                sig.decl_span,
            );
        }
    }

    /// Inherits enclosing-function bindings and scope maps into a nested function `scope`,
    /// excluding names shadowed by `param_names`.
    fn inherit_parent_scope(
        &mut self,
        scope: &mut FnScope,
        param_names: &BTreeSet<&str>,
        child_receiver: Option<&str>,
    ) {
        let Some(parent_scope) = self.scopes.last() else {
            return;
        };
        let callable_idx = scope.callable;
        let span = scope.span;
        let parent_owner = parent_scope.class_ctx.as_ref().map(|ctx| ctx.name.clone());
        let parent_recv = parent_scope.receiver.as_deref();
        let inherited: Vec<Binding> = self
            .hir
            .bindings
            .iter()
            .filter(|binding| {
                binding.enclosing_callable == Some(parent_scope.callable)
                    && !param_names.contains(binding.name.as_str())
                    && binding.scope_span.start_byte <= span.start_byte
                    && span.end_byte <= binding.scope_span.end_byte
                    && !(binding.scope_span == binding.span
                        && binding.span.start_byte >= parent_scope.body_start)
            })
            .map(|binding| {
                let decl_span = if binding.span.start_byte < span.start_byte {
                    binding.span
                } else {
                    Span::new(
                        span.start_line,
                        span.start_line,
                        span.start_byte,
                        span.start_byte,
                    )
                };
                let inherited_scope_span = Span::new(
                    parent_scope.span.start_line.min(span.start_line),
                    span.end_line,
                    parent_scope.span.start_byte.min(span.start_byte),
                    span.end_byte,
                );
                let source = match (&binding.source, parent_recv, parent_owner.as_ref()) {
                    (BindingSource::Alias { target }, Some(recv), Some(owner))
                        if target == recv
                            && (param_names.contains(recv) || child_receiver == Some(recv)) =>
                    {
                        BindingSource::ExplicitType {
                            type_name: owner.clone(),
                        }
                    }
                    _ => binding.source.clone(),
                };
                let mut cloned = Binding::new(
                    binding.name.clone(),
                    source,
                    Some(callable_idx),
                    inherited_scope_span,
                    decl_span,
                );
                cloned.exclusive_with.clone_from(&binding.exclusive_with);
                cloned
            })
            .collect();
        for binding in &inherited {
            if binding.name == "super()" {
                scope.has_super = true;
            }
        }
        self.hir.bindings.extend(inherited);
        inherit_scope_maps(scope, parent_scope, param_names);
    }

    /// Returns the trailing name of a decorator expression (`app.get(...)` -> `get`).
    fn decorator_name(&self, expr: AstNode<'_>) -> String {
        let target = if expr.kind_id() == kinds().call {
            expr.child_by_field_id(fields().function).unwrap_or(expr)
        } else {
            expr
        };
        let text = self.text(target);
        text.rsplit('.').next().unwrap_or(text).trim().to_owned()
    }

    /// Returns `true` for a body that does nothing: `...`, `pass`, a docstring, or
    /// `raise NotImplementedError`.
    fn is_stub_body(&self, body: AstNode<'_>) -> bool {
        let ks = kinds();
        let mut all_stub = true;
        for_each_named_child(body, |stmt| {
            if !all_stub {
                return;
            }
            let kind_id = stmt.kind_id();
            if kind_id == ks.pass_statement || kind_id == ks.comment {
                // Stub statement.
            } else if kind_id == ks.expression_statement {
                for_each_named_child(stmt, |expr| {
                    let expr_kind = expr.kind_id();
                    if expr_kind != ks.ellipsis && expr_kind != ks.string {
                        all_stub = false;
                    }
                });
            } else if kind_id == ks.raise_statement {
                if !self
                    .text(stmt)
                    .trim_start_matches("raise")
                    .trim()
                    .starts_with("NotImplementedError")
                {
                    all_stub = false;
                }
            } else {
                all_stub = false;
            }
        });
        all_stub
    }

    /// Returns a decorator's expression and the callable it names (`cli.command` of
    /// `@cli.command(...)`), or `None` for a marker decorator that leaves the function as is.
    fn decorator_target<'tree>(
        &self,
        deco: AstNode<'tree>,
    ) -> Option<(AstNode<'tree>, AstNode<'tree>)> {
        let expr = deco.named_child(0)?;
        let target_node = if expr.kind_id() == kinds().call {
            expr.child_by_field_id(fields().function)?
        } else {
            expr
        };
        let target_text = self.text(target_node);
        let resolved = self.imported_name(target_text);
        let canonical = resolved.as_deref().unwrap_or(target_text);
        let root = canonical.split('.').next().unwrap_or(canonical).trim();
        let last = canonical.rsplit('.').next().unwrap_or(canonical).trim();
        let is_marker = if root == last {
            is_property_getter_decorator(last)
                || (MARKER_DECORATORS.contains(&last)
                    && !self.module_defs.contains(last)
                    && !self.project_imported_names.contains(last))
        } else {
            MARKER_DECORATOR_ROOTS.contains(&root)
                || (root == "functools"
                    && matches!(last, "singledispatch" | "singledispatchmethod"))
                || matches!(last, "setter" | "getter" | "deleter")
                || is_property_getter_decorator(last)
        };
        (!is_marker).then_some((expr, target_node))
    }

    /// Emits the calls made by a decorator, attributed to the decorated function.
    fn decorator(&mut self, deco: AstNode<'_>, class: Option<(&str, &FxHashSet<String>)>) {
        let ks = kinds();
        if let Some((expr, target_node)) = self.decorator_target(deco) {
            if expr.kind_id() == ks.call {
                self.walk(expr);
                // `@retry(times=3)` calls `retry(..)`, then applies what it returns to the
                // function: the decorator a factory of this file returns (a nested `def`) is
                // called too. What any other factory returns is library or unseen code.
                if self.returns_nested_def(self.text(target_node)) {
                    self.emit_call_result_callee(expr, expr.span(), Some(1));
                }
            } else if target_node.kind_id() == ks.identifier
                && let Some((owner_name, _)) =
                    class.filter(|(_, methods)| methods.contains(self.text(target_node)))
                && let Some(callable_idx) = self.call_owner()
            {
                // A function the class body defined before (`@_wrap` in the class): a plain
                // function of the class namespace, called with the method.
                let call = CallSite::new(
                    self.text(target_node).to_owned(),
                    Some(owner_name.to_owned()),
                    Vec::new(),
                    Some(callable_idx),
                    expr.span(),
                );
                self.hir.calls.push(call);
            } else {
                // A bare decorator is called with the decorated function; leave arity open
                // because decorator-factory helpers (e.g. `@decorator`-wrapped functions) may
                // declare additional forwarded parameters.
                self.emit_callee(target_node, expr.span(), None, None);
            }
        } else if let Some(expr) = deco.named_child(0)
            && expr.kind_id() == ks.call
        {
            // A marker decorator's call (`@dataclass(frozen=True)`,
            // `@pytest.fixture(params=get_backends())`) still runs, arguments included.
            self.walk(expr);
        } else {
            // Bare marker decorator without arguments: nothing to emit.
        }
    }

    /// Parses `@show.register` / `@show.register(T)` / `@fmt.register` decorators on `def` and
    /// emits `#dispatch:<base_key>` bindings (`<reg_type>::<impl_name>`), synthesizing param 0's
    /// type when `@fn.register(T)` is used on an unannotated implementation.
    fn record_dispatch_impls(
        &mut self,
        decorated: AstNode<'_>,
        def: AstNode<'_>,
        decl_span: Span,
        owner: Option<&str>,
        params: &mut [Param],
    ) {
        let ks = kinds();
        let fs = fields();
        let Some(impl_short) = self.field_text(def, fs.name) else {
            return;
        };
        let impl_name =
            owner.map_or_else(|| impl_short.clone(), |cls| format!("{cls}.{impl_short}"));
        for_each_named_child(decorated, |deco| {
            if deco.kind_id() != ks.decorator {
                return;
            }
            let Some(expr) = deco.named_child(0) else {
                return;
            };
            let Some((key_owner, base_name, _binding_name)) =
                self.dispatch_register_target(expr, owner)
            else {
                return;
            };
            if !self
                .dispatch_fns
                .contains_key(&(key_owner.clone(), base_name.clone()))
            {
                return;
            }
            let base_key = key_owner
                .as_ref()
                .map_or_else(|| base_name.clone(), |cls| format!("{cls}.{base_name}"));
            let mut reg_type = self.dispatch_register_arg_type(expr).unwrap_or_default();
            if reg_type.is_empty()
                && let Some(first_param) = params.first()
                && !first_param.type_name.is_empty()
            {
                reg_type.clone_from(&first_param.type_name);
            } else if !reg_type.is_empty()
                && let Some(first_param) = params.first_mut()
                && first_param.type_name.is_empty()
            {
                first_param.type_name.clone_from(&reg_type);
            } else {
                // Param already typed or no registered type found.
            }
            self.hir.bindings.push(Binding::new(
                format!("{DISPATCH_IMPL_PREFIX}{base_key}"),
                BindingSource::FunctionValue {
                    target: format!("{reg_type}::{impl_name}"),
                },
                None,
                decl_span,
                deco.span(),
            ));
        });
    }

    /// Resolves `@<base>.register` / `@<base>.register(T)` into `(owner_opt, fn_name,
    /// receiver_binding_name)` when `<base>` is a known `dispatch_fns` target.
    fn dispatch_register_target(
        &self,
        expr: AstNode<'_>,
        class_owner: Option<&str>,
    ) -> Option<(Option<String>, String, String)> {
        let ks = kinds();
        let fs = fields();
        let target = if expr.kind_id() == ks.call {
            expr.child_by_field_id(fs.function)
        } else {
            Some(expr)
        };
        let attribute = target.filter(|node| node.kind_id() == ks.attribute)?;
        let (object_opt, attr_opt) = two_fields(attribute, fs.object, fs.attribute);
        let (object, attr) = (unwrap_parens(object_opt?), attr_opt?);
        if self.text(attr) != "register" {
            return None;
        }
        if object.kind_id() == ks.identifier {
            let name = self.text(object).to_owned();
            if let Some(cls) = class_owner
                && self
                    .dispatch_fns
                    .contains_key(&(Some(cls.to_owned()), name.clone()))
            {
                return Some((Some(cls.to_owned()), name.clone(), name));
            }
            if self.dispatch_fns.contains_key(&(None, name.clone())) {
                return Some((None, name.clone(), name));
            }
            return None;
        }
        if object.kind_id() == ks.attribute
            && let (Some(cls_node), Some(meth_node)) = two_fields(object, fs.object, fs.attribute)
        {
            let cls = self.text(unwrap_parens(cls_node)).to_owned();
            let meth = self.text(meth_node).to_owned();
            if self
                .dispatch_fns
                .contains_key(&(Some(cls.clone()), meth.clone()))
            {
                return Some((Some(cls.clone()), meth.clone(), format!("{cls}.{meth}")));
            }
        }
        None
    }

    /// Extracts the registered type `T` from `@show.register(T)` / `@show.register(cls=T)`.
    fn dispatch_register_arg_type(&self, expr: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        if expr.kind_id() != ks.call {
            return None;
        }
        let args = expr.child_by_field_id(fs.arguments)?;
        let mut pos0 = None;
        let mut cls_kw = None;
        for_each_named_child(args, |arg| {
            let kind_id = arg.kind_id();
            if kind_id == ks.comment {
                return;
            }
            if kind_id == ks.keyword_argument {
                if cls_kw.is_none()
                    && let (Some(name_node), Some(val)) = two_fields(arg, fs.name, fs.value)
                    && self.text(name_node) == "cls"
                {
                    cls_kw = Some(val);
                }
            } else if pos0.is_none() && kind_id != ks.list_splat && kind_id != ks.dictionary_splat {
                pos0 = Some(arg);
            } else {
                // Additional args.
            }
        });
        let raw_node = pos0.or(cls_kw)?;
        let cleaned = clean_annotation(self.text(raw_node))
            .unwrap_or_else(|| self.text(raw_node).trim().to_owned());
        (!cleaned.is_empty() && !is_dynamic_annotation(&cleaned)).then_some(cleaned)
    }

    /// Records a `@singledispatch` / `@singledispatchmethod` generic function and types the
    /// receiver of `@show.register` / `@show.register(int)` as `functools.singledispatch`
    /// (or `functools.singledispatchmethod`), whose `register` method is library code.
    fn dispatch_decorator(
        &mut self,
        deco: AstNode<'_>,
        def: AstNode<'_>,
        class_owner: Option<&str>,
    ) {
        let fs = fields();
        let Some(expr) = deco.named_child(0) else {
            return;
        };
        if let Some(made_by) = self.dispatch_deco_kind(expr) {
            if self.scopes.is_empty()
                && let Some(name) = self.field_text(def, fs.name)
            {
                let valid = (class_owner.is_none() && made_by == "functools.singledispatch")
                    || (class_owner.is_some() && made_by == "functools.singledispatchmethod");
                if valid {
                    drop(
                        self.dispatch_fns
                            .insert((class_owner.map(str::to_owned), name), made_by.to_owned()),
                    );
                }
            }
            return;
        }
        let Some((key_owner, base_name, binding_name)) =
            self.dispatch_register_target(expr, class_owner)
        else {
            return;
        };
        let (Some(made_by), Some(callable_idx)) = (
            self.dispatch_fns.get(&(key_owner, base_name)).cloned(),
            self.call_owner(),
        ) else {
            return;
        };
        self.hir.bindings.push(Binding::new(
            binding_name,
            BindingSource::ExplicitType { type_name: made_by },
            Some(callable_idx),
            deco.span(),
            deco.span(),
        ));
    }

    /// Emits the reference a decorator application makes to the function it decorates
    /// (`@app.route("/")`, `@show.register`, `@validates("name")`: the function object is
    /// handed to the decorator, which may keep it as a handler): a `function_ref` edge from
    /// the scope that runs the `def` (the module initializer for module and class-body
    /// code). Marker decorators (`@property`, `@staticmethod`) take no part; a function
    /// defined in another function's body is that function's closure and is not referenced
    /// by name.
    fn emit_decorated_reference(
        &mut self,
        def: AstNode<'_>,
        class: Option<(&str, &FxHashSet<String>)>,
        span: Span,
    ) {
        if !self.scopes.is_empty() {
            return;
        }
        let (Some(name), Some(callable_idx)) =
            (self.field_text(def, fields().name), self.call_owner())
        else {
            return;
        };
        let qualifier = class.map(|(owner, _)| owner.to_owned());
        self.hir.calls.push(
            CallSite::new(name, qualifier, Vec::new(), Some(callable_idx), span)
                .with_function_reference(true),
        );
    }

    /// Lowers what a `def` or `class` statement evaluates when it runs, in the scope that
    /// runs it (the enclosing function, or `module_init` for module and class-body code):
    /// its decorators, which are then applied to what it defines, and a function's
    /// parameter defaults and annotations. `class` names the class whose body holds the
    /// statement, with the functions that body defines.
    fn definition_time_exprs(
        &mut self,
        def: AstNode<'_>,
        decorated: Option<AstNode<'_>>,
        class: Option<(&str, &FxHashSet<String>)>,
    ) {
        let ks = kinds();
        let fs = fields();
        let is_function = def.kind_id() == ks.function_definition;
        let is_overload_stub = is_function && is_overload(&self.collect_decorators(decorated));
        let mut applied: Option<Span> = None;
        if let Some(node) = decorated
            && !is_overload_stub
        {
            for_each_named_child(node, |child| {
                if child.kind_id() == ks.decorator {
                    if is_function {
                        self.dispatch_decorator(child, def, class.map(|(owner, _)| owner));
                        if applied.is_none() && self.decorator_target(child).is_some() {
                            applied = Some(child.span());
                        }
                    }
                    self.decorator(child, class);
                }
            });
        }
        if !is_function {
            return;
        }
        if let Some(span) = applied {
            self.emit_decorated_reference(def, class, span);
        }
        if let Some(list) = def.child_by_field_id(fs.parameters) {
            for_each_named_child(list, |param| {
                let (val_opt, type_opt) = two_fields(param, fs.value, fs.type_);
                if let Some(value) = val_opt {
                    if !is_overload_stub {
                        self.emit_value_ref(value);
                    }
                    self.walk(value);
                }
                if let Some(ty) = type_opt {
                    self.with_type_use(true, |lowerer| lowerer.walk(ty));
                }
            });
        }
    }

    /// Whether `name` is a module-level function of this file, already lowered, that
    /// returns one of its nested `def`s (a decorator factory).
    fn returns_nested_def(&self, name: &str) -> bool {
        let prefix = format!("{name}.");
        self.module_defs.contains(name)
            && self.hir.callables.iter().any(|callable| {
                callable.name == name
                    && callable.owner_type.is_none()
                    && callable.returned_values.iter().any(|returned| {
                        returned.qualifier.is_none()
                            && returned
                                .name
                                .as_deref()
                                .is_some_and(|value| value.starts_with(&prefix))
                    })
            })
    }

    /// The class `call` constructs when it calls a class the enclosing function defined
    /// (`class MySchema(Schema): ..` then `MySchema()` in a test): its qualified name
    /// (`test_one.MySchema`), which no import or module path reaches.
    fn local_class_call_type(&self, call: AstNode<'_>) -> Option<String> {
        if call.kind_id() != kinds().call {
            return None;
        }
        let func = call.child_by_field_id(fields().function)?;
        if func.kind_id() != kinds().identifier {
            return None;
        }
        let qualified = self.nested_def(self.text(func))?;
        self.hir
            .types
            .iter()
            .any(|decl| decl.name == qualified)
            .then_some(qualified)
    }

    /// The names of the functions a class body defines directly.
    fn class_body_def_names(&self, body: AstNode<'_>) -> FxHashSet<String> {
        let ks = kinds();
        let fs = fields();
        let mut names = FxHashSet::default();
        for_each_named_child(body, |stmt| {
            let defined = if stmt.kind_id() == ks.decorated_definition {
                stmt.child_by_field_id(fs.definition)
            } else {
                Some(stmt)
            };
            if let Some(def) = defined.filter(|node| node.kind_id() == ks.function_definition)
                && let Some(name) = self.field_text(def, fs.name)
            {
                let _: bool = names.insert(name);
            }
        });
        names
    }

    /// Extracts parameters, returning the receiver name (if any), the remaining params, and
    /// their arity (`*args` / `**kwargs` make it variadic; defaulted params are optional).
    fn params(&self, list: AstNode<'_>, has_receiver: bool) -> (Option<String>, Vec<Param>, Arity) {
        let ks = kinds();
        let fs = fields();
        let mut receiver = None;
        let mut params = Vec::new();
        let mut arity = Arity::default();
        let mut first = true;
        for_each_named_child(list, |child| {
            let kind_id = child.kind_id();
            let (name_node, annotation) = if kind_id == ks.identifier {
                (Some(child), None)
            } else if kind_id == ks.typed_parameter {
                let inner = child.named_child(0);
                if let Some(splat) = inner.filter(|node| {
                    let inner_kind = node.kind_id();
                    inner_kind == ks.list_splat_pattern || inner_kind == ks.dictionary_splat_pattern
                }) {
                    // `*args: T` -> `list[T]`, `**kwargs: T` -> `dict[str, T]`.
                    arity.is_variadic = true;
                    first = false;
                    if let Some(id_node) = splat
                        .named_child(0)
                        .filter(|n| n.kind_id() == ks.identifier)
                    {
                        let raw_ann = child.child_by_field_id(fs.type_).map(|ann| self.text(ann));
                        let is_unpack = raw_ann.is_some_and(|raw| {
                            let trimmed = unquote(strip_outer_parens(unquote(raw)));
                            split_generic(trimmed)
                                .is_some_and(|(head, _)| last_segment(head) == "Unpack")
                        });
                        let raw_ty = raw_ann
                            .map(|raw| self.param_type(raw))
                            .filter(|ty| !ty.is_empty() && !is_dynamic_annotation(ty));
                        let is_list = splat.kind_id() == ks.list_splat_pattern;
                        let pname = self.text(id_node).to_owned();
                        let wrapped = match (raw_ty, is_list, is_unpack) {
                            (Some(td), false, true) => {
                                let _: bool = arity.unpacked_params.insert(pname.clone());
                                td
                            }
                            (Some(elem), true, _) => format!("list[{elem}]"),
                            (Some(elem), false, false) => format!("dict[str, {elem}]"),
                            (None, _, _) => splat_type(is_list).to_owned(),
                        };
                        arity.variadic_params.push((pname, wrapped));
                    }
                    return;
                }
                (
                    inner.filter(|node| node.kind_id() == ks.identifier),
                    child.child_by_field_id(fs.type_),
                )
            } else if kind_id == ks.typed_default_parameter || kind_id == ks.default_parameter {
                arity.optional = arity.optional.saturating_add(1);
                two_fields(child, fs.name, fs.type_)
            } else if kind_id == ks.list_splat_pattern || kind_id == ks.dictionary_splat_pattern {
                arity.is_variadic = true;
                first = false;
                // `*args` is a tuple and `**kwargs` a dict whatever is passed: a local of
                // that builtin type, which hides a module global of the same name.
                if let Some(id_node) = child
                    .named_child(0)
                    .filter(|splat_name| splat_name.kind_id() == ks.identifier)
                {
                    arity.variadic_params.push((
                        self.text(id_node).to_owned(),
                        splat_type(kind_id == ks.list_splat_pattern).to_owned(),
                    ));
                }
                return;
            } else {
                return;
            };
            let Some(name) = name_node.map(|id| self.text(id).to_owned()) else {
                first = false;
                return;
            };
            if first && has_receiver {
                receiver = Some(name);
                first = false;
                return;
            }
            first = false;
            if annotation.is_some_and(|ann| is_class_object_annotation(self.text(ann))) {
                let _: bool = arity.class_objects.insert(name.clone());
            }
            let type_name = if let Some(ann) = annotation {
                self.param_type(self.text(ann))
            } else if kind_id == ks.default_parameter
                && let Some(val) = child.child_by_field_id(fs.value)
                && val.kind_id() == ks.identifier
                && (self.module_classes.contains(self.text(val))
                    || self.imported_classes.contains(self.text(val)))
            {
                let cls = self.text(val).to_owned();
                let _: bool = arity.class_objects.insert(name.clone());
                cls
            } else {
                String::new()
            };
            params.push(Param::new(Some(name), type_name));
        });
        (receiver, params, arity)
    }

    /// Records the `def`s declared directly in a function body (not inside nested defs).
    fn prescan_nested(&self, node: AstNode<'_>, scope: &mut FnScope) {
        let ks = kinds();
        let fs = fields();
        for_each_named_child(node, |child| {
            let kind_id = child.kind_id();
            let (def, is_ovl) = if kind_id == ks.function_definition {
                (Some(child), false)
            } else if kind_id == ks.decorated_definition {
                let mut overload_stub = false;
                for_each_named_child(child, |deco| {
                    if !overload_stub
                        && deco.kind_id() == ks.decorator
                        && let Some(expr) = deco.named_child(0)
                        && self.decorator_name(expr) == "overload"
                    {
                        overload_stub = true;
                    }
                });
                (
                    child
                        .child_by_field_id(fs.definition)
                        .filter(|inner| inner.kind_id() == ks.function_definition),
                    overload_stub,
                )
            } else if kind_id == ks.class_definition || kind_id == ks.lambda {
                (None, false)
            } else if ks.is_nested_def_container(child) {
                self.prescan_nested(child, scope);
                (None, false)
            } else {
                (None, false)
            };
            if let Some(def_node) = def
                && let Some(short) = self.field_text(def_node, fs.name)
            {
                let qualified = format!("{}.{short}", scope.path);
                let _: Option<bool> = scope.locals.remove(&short);
                if !is_ovl {
                    let _: bool = scope.implemented_nested.insert(short.clone());
                }
                drop(scope.nested.insert(short, qualified));
            }
        });
    }

    /// Pushes a binding local to `callable_idx`.
    fn push_local(
        &mut self,
        callable_idx: usize,
        name: String,
        source: BindingSource,
        scope_span: Span,
        span: Span,
    ) {
        self.hir.bindings.push(Binding::new(
            name,
            source,
            Some(callable_idx),
            scope_span,
            span,
        ));
    }

    /// Records the untyped parameter `name` of callable `callable_idx` as a local binding of
    /// no type (`ExplicitType { type_name: "" }`): it shadows every module global and import
    /// of the same name in the function, and a call on it has an unknown receiver.
    fn push_untyped_param(
        &mut self,
        callable_idx: usize,
        name: String,
        scope_span: Span,
        span: Span,
    ) {
        self.push_local(
            callable_idx,
            name,
            BindingSource::ExplicitType {
                type_name: String::new(),
            },
            scope_span,
            span,
        );
    }

    /// Walks a comprehension: its own scope, whose targets are visible only inside it.
    fn walk_comprehension(&mut self, node: AstNode<'_>, cursor: &mut TreeCursor<'_>) {
        let outer = self.comprehension_start.replace(node.start_line_and_byte());
        let targets = comprehension_targets(node, self.src);
        let saved = self.save_scope_names(&targets);
        let first = self.hir.bindings.len();
        // Each target is a local of the comprehension before any clause types it: a call
        // through it (`[helper() for helper in fns]`) never reaches a global of that name.
        let module_names = self.module_comprehension_names.len();
        if !targets.is_empty()
            && let Some(callable_idx) = self.call_owner()
        {
            let comp_span = node.span();
            for name in &targets {
                if self.scope().is_none() {
                    self.module_comprehension_names.push(name.clone());
                }
                self.mark_local(name, false);
                self.push_untyped_param(callable_idx, name.clone(), comp_span, comp_span);
            }
        }
        self.comprehension_isinstance_narrowing(node);
        for_each_named_child_cursor(cursor, |child_cursor| self.walk_cursor(child_cursor));
        self.module_comprehension_names.truncate(module_names);
        self.comprehension_start = outer;
        // A comprehension is its own scope: its targets are visible only inside it, and
        // never rebind (or shadow) the enclosing function's names.
        let comp_span = node.span();
        for binding in self.hir.bindings.iter_mut().skip(first) {
            if targets.contains(&binding.name)
                && binding.span.start_byte >= comp_span.start_byte
                && binding.span.end_byte <= comp_span.end_byte
            {
                binding.scope_span = comp_span;
            }
        }
        self.restore_scope_names(saved);
    }

    /// Walks a `lambda`: its own scope, whose parameters (splats included) are locals of the
    /// lambda alone. Each shadows a module global, an import or an enclosing local of the same
    /// name inside the lambda, and none of them outlives it.
    fn walk_lambda(&mut self, node: AstNode<'_>, cursor: &mut TreeCursor<'_>) {
        let ks = kinds();
        let fs = fields();
        let lambda_span = node.span();
        let mut params: Vec<(String, Span)> = Vec::new();
        if let Some(list) = node.child_by_field_id(fs.parameters) {
            for_each_named_child(list, |param| {
                let kind_id = param.kind_id();
                let name_node = if kind_id == ks.identifier {
                    Some(param)
                } else if kind_id == ks.default_parameter {
                    param.child_by_field_id(fs.name)
                } else if kind_id == ks.list_splat_pattern || kind_id == ks.dictionary_splat_pattern
                {
                    param.named_child(0)
                } else {
                    None
                };
                if let Some(name) = name_node.filter(|found| found.kind_id() == ks.identifier) {
                    params.push((self.text(name).to_owned(), param.span()));
                }
            });
        }
        let names: Vec<String> = params.iter().map(|(name, _)| name.clone()).collect();
        let saved = self.save_scope_names(&names);
        let module_names = self.module_comprehension_names.len();
        let owner = if params.is_empty() {
            None
        } else {
            self.call_owner()
        };
        for (name, span) in params {
            if self.scope().is_none() {
                self.module_comprehension_names.push(name.clone());
            }
            self.mark_local(&name, false);
            // A lambda passed to a call is typed from the callee's signature
            // ([`Self::bind_call_lambda_args`]); any other parameter has no known type.
            let typed = self
                .hir
                .bindings
                .iter()
                .any(|binding| binding.name == name && binding.scope_span == lambda_span);
            if let Some(callable_idx) = owner.filter(|_| !typed) {
                self.push_untyped_param(callable_idx, name, lambda_span, span);
            }
        }
        for_each_named_child_cursor(cursor, |child_cursor| self.walk_cursor(child_cursor));
        self.module_comprehension_names.truncate(module_names);
        self.restore_scope_names(saved);
    }

    /// Walks a function body, collecting calls and bindings.
    fn walk(&mut self, node: AstNode<'_>) {
        let mut cursor = node.walk();
        self.walk_cursor(&mut cursor);
    }

    /// Returns `true` when `func` names `isinstance`, `issubclass`, `TypeVar`, `ParamSpec`,
    /// `TypeVarTuple`, or `NewType` (whose arguments are type expressions, not value refs).
    fn is_type_arg_call(&self, func: AstNode<'_>) -> bool {
        let ks = kinds();
        let callee = unwrap_parens(func);
        let text = self.text(callee);
        if callee.kind_id() == ks.identifier
            && !self.module_defs.contains(text)
            && self.local(text).is_none()
            && matches!(
                text,
                "isinstance" | "issubclass" | "TypeVar" | "ParamSpec" | "TypeVarTuple" | "NewType"
            )
        {
            return true;
        }
        self.imported_name(text).is_some_and(|resolved| {
            matches!(
                resolved.as_str(),
                "builtins.isinstance"
                    | "builtins.issubclass"
                    | "typing.TypeVar"
                    | "typing_extensions.TypeVar"
                    | "typing.ParamSpec"
                    | "typing_extensions.ParamSpec"
                    | "typing.TypeVarTuple"
                    | "typing_extensions.TypeVarTuple"
                    | "typing.NewType"
                    | "typing_extensions.NewType"
            )
        })
    }

    /// Returns `true` when `func` names `typing.cast` / `typing_extensions.cast` (arg 0 is a
    /// type expression, arg 1 is a value expression).
    fn is_cast_call(&self, func: AstNode<'_>) -> bool {
        let ks = kinds();
        let callee = unwrap_parens(func);
        let text = self.text(callee);
        if callee.kind_id() == ks.identifier
            && !self.module_defs.contains(text)
            && self.local(text).is_none()
            && text == "cast"
        {
            return true;
        }
        self.imported_name(text).is_some_and(|resolved| {
            matches!(resolved.as_str(), "typing.cast" | "typing_extensions.cast")
        })
    }

    /// Lowers a call expression, then walks its callee's receiver and its arguments.
    fn walk_call(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let (func_opt, args_opt) = two_fields(node, fs.function, fs.arguments);
        let unwrapped_func = func_opt.map(unwrap_parens);
        self.record_list_append(unwrapped_func, args_opt);
        let outer_type_use = self.in_type_use;
        let is_type_call = unwrapped_func.is_some_and(|func| self.is_type_arg_call(func));
        let is_cast = !is_type_call && unwrapped_func.is_some_and(|func| self.is_cast_call(func));
        if is_type_call {
            self.in_type_use = outer_type_use.saturating_add(1);
        } else if outer_type_use > 0 && !is_cast {
            // Calls nested inside annotations (`Annotated[str, g(prompt)]`,
            // `Annotated[Session, Depends(get_db)]`) evaluate runtime arguments.
            self.in_type_use = 0;
        } else {
            // Normal call outside type-use, or `cast` whose arg 0 is handled per-arg.
        }
        self.call_parts(node, unwrapped_func, args_opt, is_cast);
        if let (Some(func), Some(args)) = (unwrapped_func, args_opt) {
            self.builtin_protocol_call(func, args, node.span());
        }
        if let Some(func) = unwrapped_func {
            let func_kind = func.kind_id();
            if func_kind == ks.attribute {
                // The callee itself was emitted as a call, not a property read.
                if let Some(object) = func.child_by_field_id(fs.object) {
                    self.walk(object);
                }
            } else if func_kind == ks.identifier {
                // Leaf identifier.
            } else {
                self.walk(func);
            }
        }
        if let Some(args) = args_opt {
            if is_cast {
                let mut first = true;
                for_each_named_child(args, |arg| {
                    if arg.kind_id() == ks.comment {
                        return;
                    }
                    if first {
                        first = false;
                        self.with_type_use(true, |lowerer| lowerer.walk(arg));
                    } else {
                        self.walk(arg);
                    }
                });
            } else {
                self.walk(args);
            }
        }
        self.in_type_use = outer_type_use;
    }

    /// Cursor-based recursive walker with O(1) leaf and plain-string pruning.
    fn walk_cursor(&mut self, cursor: &mut TreeCursor<'_>) {
        let node = AstNode::new(cursor.node());
        let ks = kinds();
        let kind_id = node.kind_id();
        if ks.is_walk_leaf(kind_id) || ks.is_plain_string(node, kind_id, self.src) {
            return;
        }
        let fs = fields();
        if kind_id == ks.function_definition {
            // Deferred to `walk_nested_functions` after the enclosing body finishes.
            return;
        }
        if kind_id == ks.decorated_definition {
            if let Some(def) = node.child_by_field_id(fs.definition)
                && def.kind_id() == ks.class_definition
            {
                self.decorated(node, None);
            }
            return;
        }
        if kind_id == ks.class_definition {
            self.class_def(node, None, None);
            return;
        }
        if kind_id == ks.import_statement {
            // Function-local (lazy) imports bind names the body calls through.
            self.import(node);
            return;
        }
        if kind_id == ks.import_from_statement {
            self.import_from(node);
            return;
        }
        if kind_id == ks.call {
            self.walk_call(node);
            return;
        }
        if kind_id == ks.assignment {
            self.walk_assignment(node, cursor);
            return;
        }
        if kind_id == ks.delete_statement {
            let outer = mem::replace(&mut self.store_method, "__delitem__");
            for_each_named_child(node, |child| self.walk_store_target(child));
            self.store_method = outer;
            return;
        }
        if kind_id == ks.type_node
            || kind_id == ks.type_alias_statement
            || kind_id == ks.except_clause
            || kind_id == ks.except_group_clause
        {
            self.walk_type_use_node(node, kind_id, cursor);
            return;
        }
        if kind_id == ks.if_statement {
            self.isinstance_narrowing(node);
            self.if_branches(node);
            return;
        }
        if kind_id == ks.try_statement {
            self.try_branches(node);
            return;
        }
        if kind_id == ks.with_statement {
            // `async with` enters its items through `__aenter__` / `__aexit__`.
            let is_async = self.text(node).starts_with("async");
            let outer = mem::replace(&mut self.async_with, is_async);
            for_each_named_child_cursor(cursor, |child_cursor| self.walk_cursor(child_cursor));
            self.async_with = outer;
            return;
        }
        if kind_id == ks.list_comprehension
            || kind_id == ks.set_comprehension
            || kind_id == ks.dictionary_comprehension
            || kind_id == ks.generator_expression
        {
            self.walk_comprehension(node, cursor);
            return;
        }
        if kind_id == ks.match_statement {
            self.match_branches(node);
            return;
        }
        if kind_id == ks.lambda {
            self.walk_lambda(node, cursor);
            return;
        }
        if kind_id == ks.for_statement || kind_id == ks.while_statement {
            self.walk_loop(node, cursor);
            return;
        }
        self.walk_container_refs(node, kind_id);
        self.visit_body_node(node, kind_id);
        for_each_named_child_cursor(cursor, |child_cursor| self.walk_cursor(child_cursor));
    }

    /// Walks `type` annotations, `type X = ...` aliases, and `except` clauses with
    /// `in_type_use` active on type positions.
    fn walk_type_use_node(&mut self, node: AstNode<'_>, kind_id: u16, cursor: &mut TreeCursor<'_>) {
        let ks = kinds();
        if kind_id == ks.type_node {
            // An annotation's subscripts and `|` build types; its calls
            // (`Annotated[Session, Depends(get_db)]`) are still calls.
            let outer = mem::replace(&mut self.in_annotation, true);
            self.with_type_use(true, |lowerer| {
                for_each_named_child_cursor(cursor, |child_cursor| {
                    lowerer.walk_cursor(child_cursor);
                });
            });
            self.in_annotation = outer;
        } else if kind_id == ks.type_alias_statement {
            self.with_type_use(true, |lowerer| {
                for_each_named_child_cursor(cursor, |child_cursor| {
                    lowerer.walk_cursor(child_cursor);
                });
            });
        } else {
            self.except_binding(node);
            for_each_named_child_cursor(cursor, |child_cursor| {
                let is_block = AstNode::new(child_cursor.node()).kind_id() == ks.block;
                self.with_type_use(!is_block, |lowerer| lowerer.walk_cursor(child_cursor));
            });
        }
    }

    /// Emits `function_ref` edges for functions or classes placed directly in a container literal
    /// (`[Handler]`, `{"a": Handler}`, `(Handler,)`).
    fn walk_container_refs(&mut self, node: AstNode<'_>, kind_id: u16) {
        if self.in_type_use > 0 {
            return;
        }
        let ks = kinds();
        let fs = fields();
        if kind_id == ks.dictionary {
            for_each_named_child(node, |pair| {
                if pair.kind_id() == ks.pair
                    && let Some(val) = pair.child_by_field_id(fs.value)
                {
                    self.emit_value_ref(val);
                }
            });
        } else if kind_id == ks.list
            || kind_id == ks.tuple
            || kind_id == ks.set
            || kind_id == ks.expression_list
        {
            for_each_named_child(node, |elem| self.emit_value_ref(elem));
        } else {
            // Non-container node.
        }
    }

    /// Walks an assignment inside a function body: binds its targets, then walks the value
    /// and the stores its targets make.
    fn walk_assignment(&mut self, node: AstNode<'_>, cursor: &mut TreeCursor<'_>) {
        let ks = kinds();
        let fs = fields();
        let (left_opt, written_type, right_opt) = three_fields(node, fs.left, fs.type_, fs.right);
        let type_opt = written_type.filter(|ann| !is_bare_qualifier(self.text(*ann)));
        self.assignment_parts(node, left_opt, type_opt, right_opt);
        if let (Some(left), Some(right)) = (left_opt, right_opt)
            && (left.kind_id() == ks.pattern_list
                || left.kind_id() == ks.tuple_pattern
                || left.kind_id() == ks.list_pattern)
        {
            // `a, b = obj` iterates `obj`.
            self.emit_operator(right, ITERATION, right.span());
        }
        for_each_named_child_cursor(cursor, |child_cursor| {
            let child = AstNode::new(child_cursor.node());
            if left_opt.is_some_and(|left| child.same_range(left)) {
                if child.kind_id() == ks.attribute {
                    // `obj.prop = v` runs the `@prop.setter`, which takes the value.
                    self.property_access(child, 1);
                }
                self.walk_store_target(child);
            } else {
                self.walk_cursor(child_cursor);
            }
        });
    }

    /// Walks a `for` or `while` loop. Its body may run any number of times, zero included:
    /// a binding made in it (the `for` target too) is made only on some paths
    /// ([`Binding::arm`]). Its `else` is an arm of its own: it is skipped when the body
    /// breaks out, so after the loop a name holds what either gave it.
    fn walk_loop(&mut self, node: AstNode<'_>, cursor: &mut TreeCursor<'_>) {
        let ks = kinds();
        let first = self.hir.bindings.len();
        self.visit_body_node(node, node.kind_id());
        for_each_named_child_cursor(cursor, |child_cursor| {
            let child = AstNode::new(child_cursor.node());
            let child_first = self.hir.bindings.len();
            self.walk_cursor(child_cursor);
            if child.kind_id() == ks.block || child.kind_id() == ks.else_clause {
                self.mark_arm(child_first, child.span());
            }
        });
        self.mark_arm(first, node.span());
    }

    /// Saves what the current function scope records for each of `names`, so a nested scope
    /// (a comprehension) that binds them leaves the enclosing function's view untouched
    /// ([`Self::restore_scope_names`]).
    fn save_scope_names(&self, names: &[String]) -> Vec<SavedScopeName> {
        let Some(scope) = self.scope() else {
            return Vec::new();
        };
        names
            .iter()
            .map(|name| SavedScopeName {
                name: name.clone(),
                local: scope.locals.get(name).copied(),
                member_value: scope.member_values.get(name).copied(),
                member_targets: scope.member_targets.get(name).cloned(),
                imported_fn_alias: scope.imported_fn_aliases.get(name).cloned(),
                local_module_alias: scope.local_module_aliases.get(name).cloned(),
                local_symbol_alias: scope.local_symbol_aliases.get(name).cloned(),
            })
            .collect()
    }

    /// Restores the names [`Self::save_scope_names`] saved.
    fn restore_scope_names(&mut self, saved: Vec<SavedScopeName>) {
        let Some(scope) = self.scopes.last_mut() else {
            return;
        };
        for entry in saved {
            restore_entry(&mut scope.locals, &entry.name, entry.local);
            restore_entry(&mut scope.member_values, &entry.name, entry.member_value);
            restore_entry(&mut scope.member_targets, &entry.name, entry.member_targets);
            restore_entry(
                &mut scope.imported_fn_aliases,
                &entry.name,
                entry.imported_fn_alias,
            );
            restore_entry(
                &mut scope.local_module_aliases,
                &entry.name,
                entry.local_module_alias,
            );
            restore_entry(
                &mut scope.local_symbol_aliases,
                &entry.name,
                entry.local_symbol_alias,
            );
        }
    }

    /// Tracks `xs.append(elem)` on an untyped local list so later loops over `xs` infer `elem`.
    fn record_list_append(
        &mut self,
        unwrapped_func: Option<AstNode<'_>>,
        args_opt: Option<AstNode<'_>>,
    ) {
        let ks = kinds();
        let fs = fields();
        if let (Some(func), Some(args)) = (unwrapped_func, args_opt)
            && func.kind_id() == ks.attribute
            && let (Some(obj), Some(attr)) = two_fields(func, fs.object, fs.attribute)
            && obj.kind_id() == ks.identifier
            && self.text(attr) == "append"
        {
            let xs_name = self.text(obj).to_owned();
            let arg_nodes = collect_non_comment_children(args);
            if arg_nodes.len() == 1
                && let Some(elem) = arg_nodes.first().copied()
                && elem.kind_id() != ks.keyword_argument
                && elem.kind_id() != ks.list_splat
                && elem.kind_id() != ks.dictionary_splat
                && self.scope().is_some_and(|scope| {
                    scope.locals.contains_key(&xs_name)
                        && !scope.param_types.contains_key(&xs_name)
                        && !scope.comp_elem_sources.contains_key(&xs_name)
                })
                && let Some(elem_src) = self.list_elem_binding_source(elem)
                && let Some(scope) = self.scopes.last_mut()
            {
                drop(scope.comp_elem_sources.insert(xs_name, elem_src));
            }
        }
    }

    /// Handles non-pruning body nodes whose children are still walked after side effects.
    fn visit_body_node(&mut self, node: AstNode<'_>, kind_id: u16) {
        let ks = kinds();
        if kind_id == ks.attribute {
            self.property_access(node, 0);
        } else if kind_id == ks.elif_clause {
            self.isinstance_narrowing(node);
        } else if kind_id == ks.assert_statement {
            self.assert_isinstance_narrowing(node);
        } else if kind_id == ks.boolean_operator {
            self.and_narrowing(node);
        } else if kind_id == ks.conditional_expression {
            self.conditional_isinstance_narrowing(node);
        } else if kind_id == ks.for_statement || kind_id == ks.for_in_clause {
            // The loop asks its iterable for an iterator (`__iter__`), then asks what that
            // returned for each item (`__next__`): the iterable's own `__next__` runs only
            // when its `__iter__` returns it.
            if let Some(iterable) = node.child_by_field_id(fields().right) {
                let protocol = if self.text(node).starts_with("async") {
                    ASYNC_ITERATION
                } else {
                    ITERATION
                };
                self.emit_operator(iterable, protocol, iterable.span());
            }
            self.for_binding(node);
        } else if kind_id == ks.with_item {
            self.with_binding(node);
        } else if kind_id == ks.except_clause {
            self.except_binding(node);
        } else if kind_id == ks.named_expression {
            self.named_expression(node);
        } else if kind_id == ks.lambda {
            self.lambda_params(node);
        } else if kind_id == ks.return_statement {
            self.return_statement(node);
        } else if kind_id == ks.list_splat
            || (kind_id == ks.yield_expr && self.text(node).starts_with("yield from"))
        {
            // `f(*a)`, `[*a]` and `yield from a` iterate `a`.
            if !self.in_annotation
                && let Some(iterable) = node.named_child(0)
            {
                self.emit_operator(iterable, ITERATION, node.span());
            }
        } else if kind_id == ks.binary_operator
            || kind_id == ks.augmented_assignment
            || kind_id == ks.comparison_operator
            || kind_id == ks.unary_operator
            || kind_id == ks.subscript
            || kind_id == ks.interpolation
        {
            self.operator_call(node, kind_id);
        } else {
            // Other expression or statement container.
        }
    }

    /// Records an operator as a call of the special methods that implement it on its operand
    /// (`a + b` as `#__add__` on `a`, `a != b` as `#__ne__,__eq__`, `k in a` as
    /// `#__contains__,__iter__,__getitem__` on `a`, `a[k]` as `#__getitem__`, `f"{a}"` as
    /// `#__format__,__str__,__repr__`): the core links it to the first of them a workspace
    /// class of the operand declares or inherits, and counts any other operand's as the
    /// language's own. The reflected method (`__radd__`) is recorded on the right operand
    /// only where the left one is a literal, which has no method to try first. Truth tests
    /// (`if a:`, `not a`, `a and b`), `is` and chained comparisons are not recorded.
    fn operator_call(&mut self, node: AstNode<'_>, kind_id: u16) {
        if self.in_annotation {
            return;
        }
        let ks = kinds();
        let fs = fields();
        let span = node.span();
        if kind_id == ks.binary_operator || kind_id == ks.augmented_assignment {
            let (op_opt, left_opt, right_opt) = three_fields(node, fs.operator, fs.left, fs.right);
            let (Some(op), Some(left)) = (op_opt, left_opt) else {
                return;
            };
            let in_place = kind_id == ks.augmented_assignment;
            let written = self.text(op);
            let symbol = if in_place {
                written.strip_suffix('=').unwrap_or(written)
            } else {
                written
            };
            let Some(name) = binary_operator_method(symbol) else {
                return;
            };
            if in_place {
                self.emit_operator(left, &format!("__i{name}__,__{name}__"), span);
            } else if is_literal_operand(unwrap_parens(left)) {
                if let Some(right) = right_opt {
                    self.emit_operator(right, &format!("__r{name}__"), span);
                }
            } else {
                self.emit_operator(left, &format!("__{name}__"), span);
            }
        } else if kind_id == ks.comparison_operator {
            let operands = collect_named_children(node);
            let [left, right] = operands.as_slice() else {
                return;
            };
            let after_left = usize::try_from(left.span().end_byte).unwrap_or(usize::MAX);
            let between = self
                .src
                .get(after_left..right.start_byte())
                .unwrap_or_default();
            let words: Vec<&str> = between.split_whitespace().collect();
            match words.as_slice() {
                ["=="] => self.emit_operator(*left, "__eq__", span),
                ["!="] => self.emit_operator(*left, "__ne__,__eq__", span),
                ["<"] => self.emit_operator(*left, "__lt__", span),
                ["<="] => self.emit_operator(*left, "__le__", span),
                [">"] => self.emit_operator(*left, "__gt__", span),
                [">="] => self.emit_operator(*left, "__ge__", span),
                ["in"] | ["not", "in"] => {
                    self.emit_operator(*right, MEMBERSHIP, span);
                }
                _ => {}
            }
        } else if kind_id == ks.unary_operator {
            let method = match self.text(node).chars().next() {
                Some('-') => "__neg__",
                Some('+') => "__pos__",
                Some('~') => "__invert__",
                _ => return,
            };
            if let Some(operand) = node.named_child(0) {
                self.emit_operator(operand, method, span);
            }
        } else if kind_id == ks.subscript {
            // `Box[int]` parametrizes a class (`__class_getitem__`): no instance is read.
            if self.parametrized_class(node).is_none()
                && let Some(value) = node.child_by_field_id(fs.value)
            {
                self.emit_operator(value, "__getitem__", span);
            }
        } else if let Some(value) = node.named_child(0) {
            // An f-string's `{value}` (`{value!r}` asks for the `repr`).
            let methods = if self.text(node).contains("!r") {
                "__repr__"
            } else {
                "__format__,__str__,__repr__"
            };
            self.emit_operator(value, methods, span);
        } else {
            // An empty interpolation.
        }
    }

    /// The value of a binary operator whose left operand may hold an instance: what that
    /// operand's special method returns (`a + b` -> the result of `a.__add__`).
    fn operator_result(&self, expr: AstNode<'_>) -> Option<BindingSource> {
        let ks = kinds();
        let fs = fields();
        let (op_opt, left_opt) = two_fields(expr, fs.operator, fs.left);
        let name = binary_operator_method(self.text(op_opt?))?;
        let left = unwrap_parens(left_opt?);
        let kind_id = left.kind_id();
        (kind_id == ks.identifier || kind_id == ks.attribute || kind_id == ks.call).then(|| {
            BindingSource::CallReturn {
                expr: format!("{}.__{name}__()", self.receiver_text(left)),
                return_index: 0,
            }
        })
    }

    /// Records the call of `methods` (special methods, in lookup order) an operator or a
    /// builtin function makes on `operand` at `span`, when the operand may hold an instance:
    /// a name, an attribute, or the value of a call or of a subscript.
    fn emit_operator(&mut self, operand: AstNode<'_>, methods: &str, span: Span) {
        let ks = kinds();
        let value = unwrap_parens(operand);
        let kind_id = value.kind_id();
        if !(kind_id == ks.identifier
            || kind_id == ks.attribute
            || kind_id == ks.call
            || kind_id == ks.subscript)
        {
            return;
        }
        let qualifier = self.receiver_text(value);
        let owner = self.scope().map(|scope| scope.callable);
        let call = CallSite::new(
            format!("#{methods}"),
            Some(qualifier),
            Vec::new(),
            owner,
            span,
        );
        if owner.is_some() {
            self.hir.calls.push(call);
        } else if let Some(stmt) = self.init_stmt {
            self.module_operators.push((stmt, call));
        } else {
            // Module-level code outside any initializer statement.
        }
    }

    /// Records the special method a builtin function runs on its one argument (`len(a)` ->
    /// `__len__`, `str(a)` -> `__str__` or `__repr__`, `iter(a)`, `next(a)`, `hash(a)`,
    /// `abs(a)`, `repr(a)`, `reversed(a)`), unless the file rebinds the function's name.
    /// `bool(a)` is a truth test, which is not recorded.
    fn builtin_protocol_call(&mut self, func: AstNode<'_>, args: AstNode<'_>, span: Span) {
        let ks = kinds();
        if func.kind_id() != ks.identifier {
            return;
        }
        let name = self.text(func);
        let methods = match name {
            "len" => "__len__",
            "str" => "__str__,__repr__",
            "repr" => "__repr__",
            "iter" => "__iter__,__getitem__",
            "next" => "__next__",
            "hash" => "__hash__",
            "abs" => "__abs__",
            "reversed" => "__reversed__",
            "format" => "__format__",
            "int" => "__int__",
            "float" => "__float__",
            "bytes" => "__bytes__",
            _ => return,
        };
        if self.local(name).is_some()
            || self.module_defs.contains(name)
            || self.imported_names.contains(name)
        {
            return;
        }
        let positional = collect_non_comment_children(args);
        if let Some(first) = positional.first().copied()
            && first.kind_id() != ks.keyword_argument
            && first.kind_id() != ks.list_splat
            && first.kind_id() != ks.dictionary_splat
            && (positional.len() == 1 || matches!(name, "next" | "format" | "str" | "int"))
        {
            self.emit_operator(first, methods, span);
        }
    }

    /// Records the values a `return` in the current function returns
    /// ([`Callable::returned_values`]).
    fn return_statement(&mut self, node: AstNode<'_>) {
        let (Some(callable_idx), Some(value)) = (
            self.scopes.last().map(|scope| scope.callable),
            node.named_child(0),
        ) else {
            return;
        };
        let mut values = Vec::new();
        self.returned_values(value, &mut values);
        if let Some(callable) = self.hir.callables.get_mut(callable_idx) {
            callable.returned_values.extend(values);
        }
    }

    /// The values `value` may evaluate to: each arm of `a if c else b`; a name or dotted
    /// name (`inner`, `self.handler`) by name; tuple elements tagged with their slot index;
    /// `None` returns nothing callable.
    fn returned_values(&self, value: AstNode<'_>, out: &mut Vec<ReturnedValue>) {
        self.returned_values_at(value, None, out);
    }

    /// Recursive helper for [`Self::returned_values`] preserving an optional tuple `slot`.
    fn returned_values_at(
        &self,
        value: AstNode<'_>,
        slot: Option<u32>,
        out: &mut Vec<ReturnedValue>,
    ) {
        let ks = kinds();
        let kind_id = value.kind_id();
        if kind_id == ks.none_kw {
            // `None` returns nothing callable.
        } else if kind_id == ks.parenthesized_expression {
            if let Some(inner) = value.named_child(0) {
                self.returned_values_at(inner, slot, out);
            }
        } else if (kind_id == ks.tuple || kind_id == ks.expression_list) && slot.is_none() {
            let mut idx = 0_usize;
            for_each_named_child(value, |elem| {
                if let Ok(elem_slot) = u32::try_from(idx) {
                    self.returned_values_at(elem, Some(elem_slot), out);
                }
                idx = idx.saturating_add(1);
            });
        } else if kind_id == ks.conditional_expression {
            let arms = collect_named_children(value);
            for arm in [arms.first(), arms.get(2)].into_iter().flatten() {
                self.returned_values_at(*arm, slot, out);
            }
        } else if kind_id == ks.identifier {
            // A nested `def` is named as the call sites that reach it are.
            let text = self.text(value);
            let name = self.nested_def(text).unwrap_or_else(|| text.to_owned());
            out.push(ReturnedValue::new(Some(name), value.span()).with_return_index(slot));
        } else if kind_id == ks.attribute && is_dotted_name(self.text(value)) {
            let text = self.text(value);
            let (qualifier, name) = text
                .rsplit_once('.')
                .map_or((None, text), |(qualifier, name)| {
                    (Some(qualifier.to_owned()), name)
                });
            out.push(
                ReturnedValue::new(Some(name.to_owned()), value.span())
                    .with_qualifier(qualifier)
                    .with_return_index(slot),
            );
        } else {
            out.push(ReturnedValue::new(None, value.span()).with_return_index(slot));
        }
    }

    /// Narrows each name tested by `isinstance(name, Cls)` in the condition of an `if` / `elif`
    /// (alone or joined by `and`) to `Cls` within the guarded block.
    fn isinstance_narrowing(&mut self, node: AstNode<'_>) {
        let fs = fields();
        let (Some(condition), Some(block)) = two_fields(node, fs.condition, fs.consequence) else {
            return;
        };
        self.record_nullable_attr_guards(condition);
        let mut tests = Vec::new();
        self.isinstance_tests(condition, &mut tests);
        if !tests.is_empty() {
            self.narrow(tests, block.span(), condition.span(), false);
            return;
        }
        // Negative guard with early exit: `if not isinstance(x, Cls): raise/return/...`
        // narrows `x` to `Cls` for the remainder of the enclosing block/callable.
        let mut neg_cond = unwrap_parens(condition);
        if neg_cond.kind_id() == kinds().not_operator
            && let Some(inner) = neg_cond.named_child(0)
            && block_always_exits(block)
        {
            neg_cond = inner;
            let mut neg_tests = Vec::new();
            self.isinstance_tests(neg_cond, &mut neg_tests);
            if !neg_tests.is_empty()
                && let Some(enclosing) = self.scope().map(|scope| scope.span)
            {
                let stmt_span = node.span();
                let rest_span = Span::new(
                    stmt_span.end_line,
                    enclosing.end_line,
                    stmt_span.end_byte,
                    enclosing.end_byte,
                );
                self.narrow(neg_tests, rest_span, condition.span(), false);
            }
        }
    }

    /// Narrows names tested by `if isinstance(x, Cls)` clauses inside a comprehension or
    /// generator expression across the whole comprehension span (since the element expression
    /// appears before the trailing `if` filter).
    fn comprehension_isinstance_narrowing(&mut self, comp: AstNode<'_>) {
        let if_clause_kind = kinds().if_clause;
        let comp_span = comp.span();
        let decl_span = Span::new(
            comp_span.start_line,
            comp_span.start_line,
            comp_span.start_byte,
            comp_span.start_byte,
        );
        for_each_named_child(comp, |child| {
            if child.kind_id() == if_clause_kind
                && let Some(cond) = child.named_child(0)
            {
                let mut tests = Vec::new();
                self.isinstance_tests(cond, &mut tests);
                if !tests.is_empty() {
                    self.narrow(tests, comp_span, decl_span, false);
                }
            }
        });
    }

    /// Narrows names tested by `then_expr if isinstance(x, Cls) else else_expr` within
    /// `then_expr` (which precedes the condition in source order).
    fn conditional_isinstance_narrowing(&mut self, expr: AstNode<'_>) {
        let (Some(then_branch), Some(cond)) = (expr.named_child(0), expr.named_child(1)) else {
            return;
        };
        let mut tests = Vec::new();
        self.isinstance_tests(cond, &mut tests);
        if tests.is_empty() {
            return;
        }
        let then_span = then_branch.span();
        let decl_span = Span::new(
            then_span.start_line,
            then_span.start_line,
            then_span.start_byte,
            then_span.start_byte,
        );
        self.narrow(tests, then_span, decl_span, false);
    }

    /// Narrows each name tested by `assert isinstance(name, Cls)` for the remainder of the
    /// enclosing block (or callable scope).
    fn assert_isinstance_narrowing(&mut self, node: AstNode<'_>) {
        let Some(condition) = node.named_child(0) else {
            return;
        };
        self.record_nullable_attr_guards(condition);
        let mut tests = Vec::new();
        self.isinstance_tests(condition, &mut tests);
        if tests.is_empty() {
            return;
        }
        let stmt_span = node.span();
        let Some(enclosing) = self.scope().map(|scope| scope.span) else {
            return;
        };
        let rest_span = Span::new(
            stmt_span.end_line,
            enclosing.end_line,
            stmt_span.end_byte,
            enclosing.end_byte,
        );
        self.narrow(tests, rest_span, condition.span(), true);
    }

    /// Walks an `if` statement arm by arm: a binding made in one arm (`consequence`, an
    /// `elif`, the `else`) is excluded from its sibling arms, where it never holds.
    fn if_branches(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let consequence = node.child_by_field_id(fields().consequence);
        let is_arm = |child: AstNode<'_>| {
            consequence.is_some_and(|cons| child.same_range(cons))
                || child.kind_id() == ks.elif_clause
                || child.kind_id() == ks.else_clause
        };
        let mut arms = Vec::new();
        let mut non_arms = Vec::new();
        for_each_named_child(node, |child| {
            if is_arm(child) {
                arms.push(child);
            } else {
                non_arms.push(child);
            }
        });
        for child in non_arms {
            self.walk(child);
        }
        let arm_spans: Vec<Span> = arms.iter().map(|arm| arm.span()).collect();
        for (arm_idx, arm) in arms.into_iter().enumerate() {
            let first = self.hir.bindings.len();
            self.walk(arm);
            if self.hir.bindings.len() > first {
                for binding in self.hir.bindings.iter_mut().skip(first) {
                    for (other_idx, other_span) in arm_spans.iter().enumerate() {
                        if other_idx != arm_idx {
                            binding.exclusive_with.push(*other_span);
                        }
                    }
                }
            }
            self.mark_arm(first, arm.span());
        }
    }

    /// Walks a `try` statement: a binding made in its body, an `except` handler or its
    /// `else` is made only on some paths ([`Binding::arm`]), so a use after the statement
    /// may see any of them or an earlier binding. The `finally` runs on every path.
    fn try_branches(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let body = node.child_by_field_id(fields().body);
        for_each_named_child(node, |child| {
            let conditional = body.is_some_and(|block| child.same_range(block))
                || child.kind_id() == ks.except_clause
                || child.kind_id() == ks.else_clause;
            let first = self.hir.bindings.len();
            self.walk(child);
            if conditional {
                self.mark_arm(first, child.span());
            }
        });
    }

    /// Walks a `match` statement clause by clause, like the arms of an `if`: a binding made
    /// in one `case` is excluded from the others. A class pattern on the subject
    /// (`case Circle():`) narrows the subject inside its clause, `case Circle() as c` binds
    /// `c` to the class, `case Circle(radius=r)` binds `r` to that attribute of the subject,
    /// and every other captured name is a local of no known type.
    fn match_branches(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let mut clauses = Vec::new();
        let mut subjects = Vec::new();
        for_each_named_child(node, |child| {
            if child.kind_id() == ks.block {
                for_each_named_child(child, |clause| {
                    if clause.kind_id() == ks.case_clause {
                        clauses.push(clause);
                    }
                });
            } else {
                subjects.push(child);
            }
        });
        for subject in &subjects {
            self.walk(*subject);
        }
        let subject = match subjects.as_slice() {
            [only] if only.kind_id() == ks.identifier => Some(self.text(*only).to_owned()),
            _ => None,
        };
        let arm_spans: Vec<Span> = clauses.iter().map(|clause| clause.span()).collect();
        for (arm_idx, clause) in clauses.into_iter().enumerate() {
            let first = self.hir.bindings.len();
            let mut consequence = None;
            for_each_named_child(clause, |child| {
                if child.kind_id() == ks.block {
                    consequence = Some(child);
                }
            });
            if let Some(body) = consequence {
                let head_start = usize::try_from(clause.start_byte_u32()).unwrap_or(usize::MAX);
                let head_end = usize::try_from(body.start_byte_u32()).unwrap_or(usize::MAX);
                let head = self.src.get(head_start..head_end).unwrap_or_default();
                let captures = pattern_captures(head);
                if let (Some(name), Some(class)) = (subject.as_ref(), captures.class.as_ref()) {
                    self.narrow(
                        vec![(name.clone(), class.clone())],
                        clause.span(),
                        clause.span(),
                        true,
                    );
                }
                for (name, class, attr) in captures.names {
                    let source = class
                        .map(|type_name| BindingSource::ExplicitType { type_name })
                        .or_else(|| {
                            let (owner, field, _) =
                                (subject.as_ref()?, attr?, captures.class.as_ref()?);
                            Some(BindingSource::FieldAccess {
                                expr: format!("{owner}.{field}"),
                            })
                        });
                    self.bind_local(&name, source, body.span());
                }
            }
            self.walk(clause);
            for binding in self.hir.bindings.iter_mut().skip(first) {
                for (other_idx, other_span) in arm_spans.iter().enumerate() {
                    if other_idx != arm_idx {
                        binding.exclusive_with.push(*other_span);
                    }
                }
            }
            self.mark_arm(first, clause.span());
        }
    }

    /// Records `arm` as the conditional arm ([`Binding::arm`]) of the bindings made since
    /// index `first` that no narrower arm (a nested `if`) already claims.
    fn mark_arm(&mut self, first: usize, arm: Span) {
        for binding in self.hir.bindings.iter_mut().skip(first) {
            if binding.arm.is_none() && binding.scope_span.start_byte < arm.start_byte {
                binding.arm = Some(arm);
            }
        }
    }

    /// Narrows the names `isinstance`-tested on the left of an `and` (`isinstance(x, Leaf) and
    /// x.prefix`) or negated on the left of an `or` (`not isinstance(x, Leaf) or x.prefix`)
    /// within its right side.
    fn and_narrowing(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let (op_opt, left_opt, right_opt) = three_fields(node, fs.operator, fs.left, fs.right);
        let (Some(op), Some(left), Some(right)) = (op_opt, left_opt, right_opt) else {
            return;
        };
        let op_text = self.text(op);
        let mut tests = Vec::new();
        if op_text == "and" {
            self.isinstance_tests(left, &mut tests);
        } else if op_text == "or" {
            let mut inner = left;
            while inner.kind_id() == ks.parenthesized_expression {
                let Some(child) = inner.named_child(0) else {
                    break;
                };
                inner = child;
            }
            if inner.kind_id() == ks.not_operator
                && let Some(arg) = inner.named_child(0)
            {
                self.isinstance_tests(arg, &mut tests);
            }
        } else {
            // Other boolean operator.
        }
        if !tests.is_empty() {
            self.narrow(tests, right.span(), left.span(), false);
        }
    }

    /// Records receiver attributes (`self.attr`) tested for truthiness or `is not None`
    /// in a condition, marking them as nullable fields/properties rather than normal methods.
    fn record_nullable_attr_guards(&mut self, condition: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let cond = unwrap_parens(condition);
        let kind = cond.kind_id();
        if kind == ks.boolean_operator {
            let (op_opt, left_opt, right_opt) = three_fields(cond, fs.operator, fs.left, fs.right);
            if op_opt.is_some_and(|op| self.text(op) == "and") {
                if let Some(left) = left_opt {
                    self.record_nullable_attr_guards(left);
                }
                if let Some(right) = right_opt {
                    self.record_nullable_attr_guards(right);
                }
            }
            return;
        }
        let receiver = self.scope().and_then(|scope| scope.receiver.clone());
        let Some(recv) = receiver else {
            return;
        };
        let attr_node = if kind == ks.attribute {
            Some(cond)
        } else if cond.named_child_count() == 2
            && let (Some(lhs), Some(rhs)) = (cond.named_child(0), cond.named_child(1))
            && lhs.kind_id() == ks.attribute
            && rhs.kind_id() == ks.none_kw
            && self.text(cond).contains("is not")
        {
            Some(lhs)
        } else {
            None
        };
        if let Some(attr) = attr_node
            && let Some(obj) = attr.child_by_field_id(fs.object)
            && obj.kind_id() == ks.identifier
            && self.text(obj) == recv
        {
            let text = self.text(attr).to_owned();
            if let Some(scope) = self.scopes.last_mut() {
                let _: bool = scope.nullable_attrs.insert(text);
            }
        }
    }

    /// Binds each `(name, Cls)` isinstance/TypeGuard test within `scope_span`.
    fn narrow(
        &mut self,
        tests: Vec<(String, String)>,
        scope_span: Span,
        decl_span: Span,
        allow_untyped_guard: bool,
    ) {
        let Some(scope) = self.scope() else {
            return;
        };
        let callable_idx = scope.callable;
        let receiver = scope.receiver.clone();
        let owner_name = scope.class_ctx.as_ref().map(|ctx| ctx.name.clone());
        for (name, type_name) in tests {
            if let Some(guard_expr) = type_name.strip_prefix("#guard:") {
                if receiver.as_deref() == Some(name.as_str()) || name.contains('.') {
                    continue;
                }
                let call_src = BindingSource::CallReturn {
                    expr: guard_expr.to_owned(),
                    return_index: 1,
                };
                let prev_ty = self
                    .scope()
                    .and_then(|cur| cur.param_types.get(&name).cloned());
                let source = match prev_ty {
                    Some(prev) => BindingSource::OrFallback {
                        declared: Some(prev),
                        fallback: Box::new(call_src),
                    },
                    None if allow_untyped_guard
                        || !self.has_typed_local_binding(callable_idx, &name) =>
                    {
                        call_src
                    }
                    None => continue,
                };
                self.push_local(callable_idx, name, source, scope_span, decl_span);
                continue;
            }
            if receiver.as_deref() == Some(name.as_str()) {
                // `isinstance(self, Mixin)`: union with enclosing class as an `ExplicitType` so
                // it beats the method's outer `self: Owner` binding while keeping both base and
                // mixin methods reachable.
                if let Some(owner) = owner_name.as_ref() {
                    self.push_local(
                        callable_idx,
                        name,
                        BindingSource::ExplicitType {
                            type_name: format!("{type_name} | {owner}"),
                        },
                        scope_span,
                        decl_span,
                    );
                }
                continue;
            }
            if name.contains('.') {
                if let Some(cur) = self.scopes.last_mut() {
                    cur.narrowed_attrs.push((name, type_name, scope_span));
                }
            } else {
                if let Some(cur) = self.scopes.last_mut() {
                    cur.narrowed_attrs
                        .push((name.clone(), type_name.clone(), scope_span));
                }
                let prev_field = self
                    .hir
                    .bindings
                    .iter()
                    .rev()
                    .find(|binding| {
                        binding.enclosing_callable == Some(callable_idx)
                            && binding.name == name
                            && binding.span.start_byte < decl_span.start_byte
                            && decl_span.start_byte >= binding.scope_span.start_byte
                            && decl_span.end_byte <= binding.scope_span.end_byte
                    })
                    .filter(|binding| {
                        matches!(binding.source, BindingSource::FieldAccess { expr: _ })
                    })
                    .map(|binding| binding.source.clone());
                let source = match prev_field {
                    Some(fallback) => BindingSource::OrFallback {
                        declared: Some(type_name),
                        fallback: Box::new(fallback),
                    },
                    None => BindingSource::ExplicitType { type_name },
                };
                self.push_local(callable_idx, name, source, scope_span, decl_span);
            }
        }
    }

    /// Returns the narrowed type for a dotted attribute receiver (`self.rhs`) active at `span`.
    fn narrowed_attr_type(&self, receiver: &str, span: Span) -> Option<String> {
        if !receiver.contains('.') {
            return None;
        }
        self.narrowed_type(receiver, span)
    }

    /// Returns the narrowed type for a local variable (`v`) active at `span`.
    fn narrowed_local_type(&self, name: &str, span: Span) -> Option<String> {
        if name.contains('.') {
            return None;
        }
        self.narrowed_type(name, span)
    }

    /// Returns the innermost `isinstance`-narrowed type for `target` active at `span`.
    fn narrowed_type(&self, target: &str, span: Span) -> Option<String> {
        self.scopes.iter().rev().find_map(|scope| {
            scope
                .narrowed_attrs
                .iter()
                .rev()
                .find(|(path, _, scope_span)| {
                    path == target
                        && span.start_byte >= scope_span.start_byte
                        && span.end_byte <= scope_span.end_byte
                })
                .map(|(_, ty, _)| ty.clone())
        })
    }

    /// Collects the `(name, Cls)` pairs of the `isinstance` tests a condition guarantees.
    fn isinstance_tests(&self, condition: AstNode<'_>, out: &mut Vec<(String, String)>) {
        let ks = kinds();
        let fs = fields();
        let kind_id = condition.kind_id();
        if kind_id == ks.parenthesized_expression {
            for_each_named_child(condition, |child| self.isinstance_tests(child, out));
        } else if kind_id == ks.boolean_operator {
            let (op_opt, left_opt, right_opt) =
                three_fields(condition, fs.operator, fs.left, fs.right);
            if op_opt.is_some_and(|op| self.text(op) == "and") {
                if let Some(left) = left_opt {
                    self.isinstance_tests(left, out);
                }
                if let Some(right) = right_opt {
                    self.isinstance_tests(right, out);
                }
            }
        } else if kind_id == ks.identifier {
            if let Some(flags) = self
                .scope()
                .and_then(|scope| scope.isinstance_flags.get(self.text(condition)))
            {
                out.extend(flags.iter().cloned());
            }
        } else if kind_id == ks.call {
            let (func_opt, args_opt) = two_fields(condition, fs.function, fs.arguments);
            let Some(func) = func_opt else {
                return;
            };
            let func_name = self.text(func);
            let Some(args_node) = args_opt else {
                return;
            };
            let args = collect_named_children(args_node);
            if matches!(func_name, "isinstance" | "issubclass") {
                if let [subject, class] = args.as_slice()
                    && let Some(type_name) = self.isinstance_class_type(*class)
                {
                    let target = unwrap_parens(*subject);
                    let target_kind = target.kind_id();
                    if target_kind == ks.named_expression {
                        if let Some(name_node) = target.child_by_field_id(fs.name)
                            && name_node.kind_id() == ks.identifier
                        {
                            out.push((self.text(name_node).to_owned(), type_name));
                        }
                    } else if target_kind == ks.identifier
                        || (target_kind == ks.attribute && is_dotted_name(self.text(target)))
                    {
                        out.push((self.text(target).to_owned(), type_name));
                    } else {
                        // Other isinstance subject expression.
                    }
                }
            } else if func.kind_id() == ks.identifier
                && let [subject] = args.as_slice()
            {
                let target = unwrap_parens(*subject);
                if target.kind_id() == ks.identifier {
                    let target_name = self.text(target);
                    if let Some(guarded) = self.type_guards.get(func_name) {
                        out.push((target_name.to_owned(), guarded.clone()));
                    } else if self.project_imported_names.contains(func_name)
                        && !self.module_defs.contains(func_name)
                        && self.local(func_name).is_none()
                    {
                        out.push((
                            target_name.to_owned(),
                            format!("#guard:{}", self.text(condition)),
                        ));
                    } else {
                        // Other single-arg predicate call.
                    }
                }
            } else {
                // Other call condition.
            }
        } else {
            // Other condition expression.
        }
    }

    /// Extracts the narrowed type expression from the second argument of `isinstance(x, cls)`:
    /// a class name (`Foo`, `mod.Foo`), `self.__class__` / `type(self)`, or a tuple of classes
    /// (`(Foo, Bar)` -> `"Foo | Bar"`).
    fn isinstance_class_type(&self, class: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let node = unwrap_parens(class);
        let kind_id = node.kind_id();
        if kind_id == ks.tuple {
            let mut members = Vec::new();
            for_each_named_child(node, |elem| {
                if let Some(ty) = self.isinstance_class_type(elem)
                    && !members.contains(&ty)
                {
                    members.push(ty);
                }
            });
            return (!members.is_empty()).then(|| members.join(" | "));
        }
        if let Some(synth) = self.synthetic_receiver_type(node) {
            return Some(synth);
        }
        let type_name = self.text(node);
        let is_class_ref = if kind_id == ks.attribute {
            is_dotted_name(type_name)
                && (is_annotation_type_name(type_name)
                    || self
                        .local(type_name.split('.').next().unwrap_or(""))
                        .is_none())
        } else if kind_id == ks.identifier {
            is_annotation_type_name(type_name)
                || (self.local(type_name).is_none()
                    && !is_builtin_name(type_name)
                    && (self.module_classes.contains(type_name)
                        || self.imported_names.contains(type_name)))
        } else {
            false
        };
        is_class_ref.then(|| type_name.to_owned())
    }

    /// Walks an assignment / `del` target: stored attributes (`self.x = ...`) are not reads,
    /// but their objects and any subscripts are.
    fn walk_store_target(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let kind_id = node.kind_id();
        if kind_id == ks.identifier {
            // Bare identifier store target.
        } else if kind_id == ks.attribute {
            if let Some(object) = node.child_by_field_id(fields().object) {
                self.walk(object);
            }
        } else if kind_id == ks.pattern_list
            || kind_id == ks.tuple_pattern
            || kind_id == ks.list_pattern
            || kind_id == ks.expression_list
            || kind_id == ks.tuple
            || kind_id == ks.list
        {
            for_each_named_child(node, |child| self.walk_store_target(child));
        } else if kind_id == ks.subscript {
            // `a[k] = v` stores through `__setitem__` (`del a[k]`: `__delitem__`); the
            // container and the key are read.
            if let Some(value) = node.child_by_field_id(fields().value) {
                self.emit_operator(value, self.store_method, node.span());
            }
            for_each_named_child(node, |child| self.walk(child));
        } else {
            self.walk(node);
        }
    }

    /// Emits a property-access site for an attribute read (`arg_count` 0) or store (1)
    /// `object.attr`; the core links it only to `@property` callables.
    fn property_access(&mut self, node: AstNode<'_>, arg_count: u32) {
        let ks = kinds();
        let fs = fields();
        let (Some(object), Some(attr_node)) = two_fields(node, fs.object, fs.attribute) else {
            return;
        };
        let Some(scope) = self.scope() else {
            return;
        };
        let callable_idx = scope.callable;
        let obj_kind = object.kind_id();
        let qualifier = if obj_kind == ks.call {
            let is_super = object
                .child_by_field_id(fs.function)
                .is_some_and(|func| self.text(func) == "super");
            if is_super {
                if !scope.has_super {
                    return;
                }
                "super()".to_owned()
            } else if let Some(cast_ty) = self.cast_type(object) {
                let slot = "__prop_recv".to_owned();
                self.hir.bindings.push(Binding::new(
                    slot.clone(),
                    BindingSource::ExplicitType { type_name: cast_ty },
                    Some(callable_idx),
                    node.span(),
                    node.span(),
                ));
                slot
            } else {
                self.receiver_text(object)
            }
        } else {
            let text = self.receiver_text(object);
            if obj_kind == ks.identifier
                && text
                    .trim_start_matches('_')
                    .starts_with(|ch: char| ch.is_uppercase())
            {
                // `Class.prop` reads the property object; it does not run the getter.
                return;
            }
            if let Some(narrowed_ty) = self.narrowed_attr_type(&text, node.span()) {
                let slot = "__narrow".to_owned();
                self.hir.bindings.push(Binding::new(
                    slot.clone(),
                    BindingSource::ExplicitType {
                        type_name: narrowed_ty,
                    },
                    Some(callable_idx),
                    node.span(),
                    node.span(),
                ));
                slot
            } else {
                text
            }
        };
        // A read passes no arguments, so a same-named `@prop.setter` never matches it (and a
        // store never matches the getter).
        let call = CallSite::new(
            self.text(attr_node).to_owned(),
            Some(qualifier),
            Vec::new(),
            Some(callable_idx),
            node.span(),
        )
        .with_property_access(true);
        self.hir.calls.push(with_arg_count(call, Some(arg_count)));
    }

    /// Returns the innermost scope.
    fn scope(&self) -> Option<&FnScope> {
        self.scopes.last()
    }

    /// Looks up a nested `def` visible from the current scope.
    fn nested_def(&self, name: &str) -> Option<String> {
        for scope in self.scopes.iter().rev() {
            if let Some(qualified) = scope.nested.get(name) {
                return Some(qualified.clone());
            }
            // A typed parameter or local shadows an outer `def` like an untyped one.
            if scope.locals.contains_key(name) || scope.param_types.contains_key(name) {
                return None;
            }
        }
        None
    }

    /// Returns `(owner_type, qualified_name)` for a nested `def` captured from an enclosing
    /// function scope by a class defined inside that function.
    fn enclosing_class_nested_def(&self, name: &str) -> Option<(Option<String>, String)> {
        for scope in self.scopes.iter().rev() {
            if scope.nested.contains_key(name)
                || scope.locals.contains_key(name)
                || scope.param_types.contains_key(name)
            {
                return None;
            }
            if let Some(entry) = scope
                .class_ctx
                .as_ref()
                .and_then(|ctx| ctx.enclosing_nested.get(name))
            {
                return Some(entry.clone());
            }
        }
        None
    }

    /// Returns `true` if `name` at `start_byte` is a parameter or local, typed or not, so it hides
    /// a module-level `def` of that name (`def hidden(prompt: str): g(prompt)`). A decorator,
    /// default or annotation (`dep: Annotated[dict, Security(dep)]`) sees the enclosing scope.
    fn shadows_module_def(&self, name: &str, start_byte: u32) -> bool {
        let mut scopes = self.scopes.iter().rev();
        let scope = match scopes.next() {
            Some(inner) if start_byte < inner.body_start => scopes.next(),
            inner => inner,
        };
        scope.is_some_and(|binder| {
            binder.locals.contains_key(name) || binder.param_types.contains_key(name)
        })
    }

    /// Returns `Some(is_function_value)` if `name` is a local of the current scope.
    fn local(&self, name: &str) -> Option<bool> {
        self.scope()?.locals.get(name).copied()
    }

    /// Records a local name in the current scope.
    fn mark_local(&mut self, name: &str, is_function: bool) {
        if let Some(scope) = self.scopes.last_mut() {
            drop(scope.nested.remove(name));
            let _: Option<bool> = scope.locals.insert(name.to_owned(), is_function);
            let _: Option<bool> = scope.member_values.insert(name.to_owned(), false);
        }
    }

    /// Lowers a `call` node given its pre-extracted `function` and `arguments` fields.
    fn call_parts(
        &mut self,
        node: AstNode<'_>,
        func_opt: Option<AstNode<'_>>,
        args_opt: Option<AstNode<'_>>,
        is_cast: bool,
    ) {
        if let Some(func) = func_opt {
            if let Some(callable_idx) = self.call_owner()
                && let Some((fixture_name, arg_span)) = self.getfixturevalue_call(func, args_opt)
            {
                self.hir.calls.push(
                    CallSite::new(
                        fixture_name,
                        Some(FIXTURE_MARKER.to_owned()),
                        Vec::new(),
                        Some(callable_idx),
                        arg_span,
                    )
                    .with_function_reference(true),
                );
                return;
            }
            let mut count = args_opt.map_or(Some(0), arg_count);
            let explicit = args_opt.is_some_and(|list| self.passes_receiver_explicitly(func, list));
            if explicit {
                // `Base.method(self, x)`: the receiver fills the `self` parameter.
                count = count.map(|total| total.saturating_sub(1));
            }
            let first = self.hir.calls.len();
            self.emit_callee(func, node.span(), args_opt.map(AstNode::span), count);
            if explicit {
                // ... and names `Base`'s method statically: no override runs.
                for site in self.hir.calls.get_mut(first..).into_iter().flatten() {
                    site.non_virtual = true;
                }
            }
            if let Some(args) = args_opt {
                if self.hir.calls.get(first..).is_some_and(|calls| {
                    calls
                        .iter()
                        .any(|site| is_servicer_registrar_name(&site.callee))
                }) {
                    let arg_types = self.registrar_arg_types(args);
                    if arg_types.iter().any(Option::is_some) {
                        for site in self.hir.calls.get_mut(first..).into_iter().flatten() {
                            if is_servicer_registrar_name(&site.callee) {
                                site.arg_types.clone_from(&arg_types);
                            }
                        }
                    }
                } else if let Some((dispatch_callee, arg_types)) =
                    self.dispatch_call_arg_types(func, args, explicit)
                {
                    for site in self.hir.calls.get_mut(first..).into_iter().flatten() {
                        if site.callee == dispatch_callee {
                            site.arg_types.clone_from(&arg_types);
                        }
                    }
                } else {
                    // Normal Python calls keep `arg_types` empty.
                }
            }
        }
        if let Some(args) = args_opt {
            self.callback_args(args, is_cast);
            self.bind_call_lambda_args(node.span(), args);
        }
    }

    /// Returns `(callee_short_name, [Some(arg0_ty)])` when `func` calls a known same-file
    /// `@singledispatch` or `@singledispatchmethod` target and its dispatched argument has a
    /// known type or `#expr:` expression.
    fn dispatch_call_arg_types(
        &self,
        func: AstNode<'_>,
        args: AstNode<'_>,
        explicit_receiver: bool,
    ) -> Option<(String, Vec<Option<String>>)> {
        if self.dispatch_fns.is_empty() {
            return None;
        }
        let ks = kinds();
        let fs = fields();
        let callee_expr = unwrap_parens(func);
        let (owner_opt, callee_name) = if callee_expr.kind_id() == ks.identifier {
            let name = self.text(callee_expr);
            if self.shadows_module_def(name, callee_expr.start_byte_u32()) {
                return None;
            }
            (None, name.to_owned())
        } else if callee_expr.kind_id() == ks.attribute {
            let (obj_opt, attr_opt) = two_fields(callee_expr, fs.object, fs.attribute);
            let obj = unwrap_parens(obj_opt?);
            let attr = self.text(attr_opt?);
            let empty = FxHashMap::default();
            let known = self.scope().map_or(&empty, |scope| &scope.param_types);
            let owner = self
                .receiver_class(obj)
                .map(|ctx| ctx.name.clone())
                .or_else(|| {
                    (obj.kind_id() == ks.identifier)
                        .then(|| self.text(obj))
                        .filter(|name| self.module_classes.contains(*name))
                        .map(str::to_owned)
                })
                .or_else(|| self.value_type(obj, known))?;
            (Some(type_head(&owner).to_owned()), attr.to_owned())
        } else {
            return None;
        };
        if !self
            .dispatch_fns
            .contains_key(&(owner_opt, callee_name.clone()))
        {
            return None;
        }
        let target_pos = usize::from(explicit_receiver);
        let mut positional_idx = 0_usize;
        let mut arg_node = None;
        for_each_named_child(args, |arg| {
            if arg_node.is_some() {
                return;
            }
            let arg_kind = arg.kind_id();
            if arg_kind == ks.comment || arg_kind == ks.keyword_argument {
                return;
            }
            if arg_kind != ks.list_splat
                && arg_kind != ks.dictionary_splat
                && positional_idx == target_pos
            {
                arg_node = Some(arg);
            }
            positional_idx = positional_idx.saturating_add(1);
        });
        let first_arg = unwrap_parens(arg_node?);
        let arg0_ty = self.dispatch_arg_type(first_arg)?;
        Some((callee_name, vec![Some(arg0_ty)]))
    }

    /// Determines the type string (or `#expr:` fallback) for the dispatched argument of a
    /// `@singledispatch` / `@singledispatchmethod` call.
    fn dispatch_arg_type(&self, arg: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let kind_id = arg.kind_id();
        let builtin_lit = if kind_id == ks.integer {
            Some("int")
        } else if kind_id == ks.float {
            Some("float")
        } else if kind_id == ks.string {
            Some("str")
        } else if kind_id == ks.true_kw || kind_id == ks.false_kw {
            Some("bool")
        } else if kind_id == ks.list {
            Some("list")
        } else if kind_id == ks.dictionary {
            Some("dict")
        } else if kind_id == ks.set {
            Some("set")
        } else if kind_id == ks.tuple {
            Some("tuple")
        } else if kind_id == ks.none_kw {
            Some("None")
        } else {
            None
        };
        if let Some(ty) = builtin_lit {
            return Some(ty.to_owned());
        }
        let empty = FxHashMap::default();
        let known = self.scope().map_or(&empty, |scope| &scope.param_types);
        if let Some(ty) = self
            .value_type(arg, known)
            .filter(|ty| !is_dynamic_annotation(ty))
        {
            return Some(ty);
        }
        if let Some(BindingSource::ExplicitType { type_name }) = self.classify_rhs(arg)
            && !is_dynamic_annotation(&type_name)
        {
            return Some(type_name);
        }
        self.registrar_arg_expr(arg)
    }

    /// Extracts `(fixture_name, arg0_span)` from `request.getfixturevalue("x")`.
    fn getfixturevalue_call(
        &self,
        func: AstNode<'_>,
        args_opt: Option<AstNode<'_>>,
    ) -> Option<(String, Span)> {
        let ks = kinds();
        let fs = fields();
        let func_node = unwrap_parens(func);
        if func_node.kind_id() != ks.attribute {
            return None;
        }
        let (obj_opt, attr_opt) = two_fields(func_node, fs.object, fs.attribute);
        let obj = unwrap_parens(obj_opt?);
        if obj.kind_id() != ks.identifier || self.text(obj) != "request" {
            return None;
        }
        if self.text(attr_opt?) != "getfixturevalue" {
            return None;
        }
        let is_request_param = self.scope().is_some_and(|scope| {
            (self.fixture_requesters.contains(&scope.callable)
                || scope.locals.get("request") == Some(&false))
                && !scope.param_types.contains_key("request")
        });
        if !is_request_param {
            return None;
        }
        let args = args_opt?;
        let mut pos0 = None;
        let mut kw_argname = None;
        for_each_named_child(args, |arg| {
            let arg_kind = arg.kind_id();
            if arg_kind == ks.comment {
                return;
            }
            if arg_kind == ks.keyword_argument {
                if kw_argname.is_none()
                    && let (Some(name_node), Some(val)) = two_fields(arg, fs.name, fs.value)
                    && self.text(name_node) == "argname"
                {
                    kw_argname = Some(val);
                }
            } else if pos0.is_none() && arg_kind != ks.list_splat && arg_kind != ks.dictionary_splat
            {
                pos0 = Some(arg);
            } else {
                // Additional args.
            }
        });
        let arg_node = pos0.or(kw_argname)?;
        let name = self.string_literal_value(arg_node)?;
        (!name.is_empty()).then(|| (name, arg_node.span()))
    }

    /// Extracts `(fixture_name, arg0_span)` when `call` is `request.getfixturevalue("x")`.
    fn getfixturevalue_arg(&self, call: AstNode<'_>) -> Option<(String, Span)> {
        let fs = fields();
        let node = unwrap_parens(call);
        if node.kind_id() != kinds().call {
            return None;
        }
        let (func_opt, args_opt) = two_fields(node, fs.function, fs.arguments);
        self.getfixturevalue_call(func_opt?, args_opt)
    }

    /// Extracts `#expr:<...>` argument expressions for a generated gRPC servicer registrar call
    /// (`add_<Svc>Servicer_to_server(impl, server)`), placing `servicer=...` into slot 0.
    fn registrar_arg_types(&self, args: AstNode<'_>) -> Vec<Option<String>> {
        let ks = kinds();
        let fs = fields();
        if args.kind_id() != ks.argument_list {
            return Vec::new();
        }
        let mut positional: Vec<Option<String>> = Vec::new();
        let mut servicer_kw: Option<String> = None;
        let mut server_kw: Option<String> = None;
        for_each_named_child(args, |arg| {
            let arg_kind = arg.kind_id();
            if arg_kind == ks.comment {
                return;
            }
            if arg_kind == ks.keyword_argument {
                let (name_opt, value_opt) = two_fields(arg, fs.name, fs.value);
                if let (Some(name), Some(val)) = (name_opt, value_opt) {
                    match self.text(name) {
                        "servicer" => servicer_kw = self.registrar_arg_expr(val),
                        "server" => server_kw = self.registrar_arg_expr(val),
                        _ => {}
                    }
                }
            } else if arg_kind == ks.list_splat || arg_kind == ks.dictionary_splat {
                positional.push(None);
            } else {
                positional.push(self.registrar_arg_expr(arg));
            }
        });
        if let Some(expr) = servicer_kw {
            if let Some(slot0) = positional.first_mut() {
                if slot0.is_none() {
                    *slot0 = Some(expr);
                }
            } else {
                positional.push(Some(expr));
            }
        }
        if let Some(expr) = server_kw {
            if positional.is_empty() {
                positional.push(None);
            }
            if let Some(slot1) = positional.get_mut(1) {
                if slot1.is_none() {
                    *slot1 = Some(expr);
                }
            } else {
                positional.push(Some(expr));
            }
        }
        positional
    }

    /// Formats a registrar argument expression (`Impl()`, `impl`, `mod.Impl()`, `self.impl`) as
    /// `#expr:<chain>` for the resolver, returning `None` for literals or other non-chain nodes.
    fn registrar_arg_expr(&self, node: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let val = unwrap_parens(node);
        let kind_id = val.kind_id();
        if kind_id == ks.call {
            let (func_opt, args_opt) = two_fields(val, fs.function, fs.arguments);
            if let (Some(func), Some(args)) = (func_opt, args_opt)
                && func.kind_id() == ks.identifier
                && let Some((mod_alias, sym)) = self
                    .scope()
                    .and_then(|scope| scope.local_symbol_aliases.get(self.text(func)))
            {
                return Some(format!("#expr:{mod_alias}.{sym}{}", self.text(args)));
            }
            return Some(format!("#expr:{}", self.receiver_text(val)));
        }
        if kind_id == ks.identifier || kind_id == ks.attribute {
            return Some(format!("#expr:{}", self.receiver_text(val)));
        }
        None
    }

    /// Binds positional lambda arguments of a call (`self._regroup(lambda elem: ...)`) via
    /// [`BindingSource::LambdaParam`] so the core resolves each lambda parameter from the
    /// callee's `Callable[[P0, ...], R]` or `Protocol` signature.
    fn bind_call_lambda_args(&mut self, call_span: Span, args: AstNode<'_>) {
        let Some(callable_idx) = self.scope().map(|scope| scope.callable) else {
            return;
        };
        let ks = kinds();
        let fs = fields();
        let mut arg_idx = 0_u32;
        for_each_named_child(args, |arg| {
            let arg_kind = arg.kind_id();
            if arg_kind == ks.keyword_argument {
                return;
            }
            let inner = unwrap_parens(arg);
            if inner.kind_id() == ks.lambda
                && let Some(params) = inner.child_by_field_id(fs.parameters)
            {
                let lambda_span = inner.span();
                let mut param_idx = 0_u32;
                for_each_named_child(params, |param| {
                    let pname = if param.kind_id() == ks.identifier {
                        Some(self.text(param))
                    } else if param.kind_id() == ks.default_parameter {
                        param
                            .child_by_field_id(fs.name)
                            .filter(|n| n.kind_id() == ks.identifier)
                            .map(|n| self.text(n))
                    } else {
                        None
                    };
                    if let Some(name) = pname
                        && name != "_"
                    {
                        self.hir.bindings.push(Binding::new(
                            name.to_owned(),
                            BindingSource::LambdaParam {
                                call: Some(call_span),
                                arg_index: arg_idx,
                                param_index: param_idx,
                                declared: None,
                            },
                            Some(callable_idx),
                            lambda_span,
                            param.span(),
                        ));
                    }
                    param_idx = param_idx.saturating_add(1);
                });
            }
            arg_idx = arg_idx.saturating_add(1);
        });
    }

    /// Returns `true` for an unbound method call through the enclosing class or one of its
    /// bases (`Base.method(self, x)`) whose first argument is the enclosing method's receiver.
    fn passes_receiver_explicitly(&self, func: AstNode<'_>, args: AstNode<'_>) -> bool {
        let ks = kinds();
        let fs = fields();
        let callee_expr = unwrap_parens(func);
        if callee_expr.kind_id() != ks.attribute {
            return false;
        }
        let (Some(raw_object), Some(attr_node)) = two_fields(callee_expr, fs.object, fs.attribute)
        else {
            return false;
        };
        let recv_obj = unwrap_parens(raw_object);
        let obj_kind = recv_obj.kind_id();
        let attr_name = self.text(attr_node);
        let receiver = self.scope().and_then(|scope| scope.receiver.as_deref());
        // `super().__new__(cls, ...)`: `__new__` is a static method whose first parameter `cls`
        // is stripped from the signature like a receiver, so `super().__new__(cls, ...)` passes
        // `cls` explicitly.
        if attr_name == "__new__"
            && obj_kind == ks.call
            && recv_obj
                .child_by_field_id(fs.function)
                .is_some_and(|callee_fn| self.text(callee_fn) == "super")
        {
            return args
                .named_child(0)
                .is_some_and(|first| Some(self.text(first)) == receiver);
        }
        if obj_kind != ks.identifier && obj_kind != ks.attribute {
            return false;
        }
        let obj_text = self.text(recv_obj);
        let class = last_segment(obj_text);
        let is_init = attr_name == "__init__";
        let enclosing_ctx = self
            .scopes
            .iter()
            .rev()
            .find_map(|scope| scope.class_ctx.as_ref());
        // Calling a `@classmethod` or `@staticmethod` via `Cls.method(self)` does not pass
        // `self` as the implicit receiver.
        if enclosing_ctx.is_some_and(|ctx| {
            last_segment(&ctx.name) == class
                && (ctx.classmethods.contains(attr_name) || ctx.staticmethods.contains(attr_name))
        }) {
            return false;
        }
        let in_lineage = (obj_kind == ks.attribute || self.local(obj_text).is_none())
            && (is_init || enclosing_ctx.is_some_and(|ctx| ctx.lineage.contains(class)));
        in_lineage
            && args
                .named_child(0)
                .is_some_and(|first| Some(self.text(first)) == receiver)
    }

    /// Emits a call site for the callee expression `func`.
    fn emit_callee(
        &mut self,
        func: AstNode<'_>,
        span: Span,
        args_span: Option<Span>,
        arg_count: Option<u32>,
    ) {
        let ks = kinds();
        let fs = fields();
        let callee_expr = unwrap_parens(func);
        let kind_id = callee_expr.kind_id();
        if kind_id == ks.identifier {
            let name = self.text(callee_expr).to_owned();
            if self.scope().is_none() && self.module_comprehension_names.contains(&name) {
                // A module-level comprehension's target (`[f() for f in hooks]`).
                if let Some(callable_idx) = self.call_owner() {
                    self.emit_dunder_call(&name, callable_idx, span, arg_count);
                }
            } else {
                self.emit_bare(&name, span, args_span, arg_count);
            }
        } else if kind_id == ks.attribute {
            let (Some(object), Some(attr_node)) = two_fields(callee_expr, fs.object, fs.attribute)
            else {
                return;
            };
            self.emit_method(
                unwrap_parens(object),
                self.text(attr_node).to_owned(),
                span,
                args_span,
                arg_count,
            );
        } else if kind_id == ks.subscript {
            self.emit_subscript_callee(callee_expr, span, arg_count);
        } else if kind_id == ks.call {
            // `getter()(..)` calls what the inner call returns: a function it returns, or
            // an instance whose `__call__` runs (the inner call is lowered by the walk).
            self.emit_call_result_callee(callee_expr, span, arg_count);
        } else if kind_id == ks.conditional_expression || kind_id == ks.boolean_operator {
            self.emit_alternative_callee(callee_expr, span, arg_count);
        } else {
            // A lambda called in place, or another expression with no name to resolve.
        }
    }

    /// Lowers `(a if cond else b)(..)` and `(custom or default)(..)`: the call runs whichever
    /// operand the expression evaluates to, so each workspace function among them is only
    /// possibly called. The callee keeps its source text, bound for this call alone to every
    /// alternative; with none known the call is reported under that text.
    fn emit_alternative_callee(&mut self, expr: AstNode<'_>, span: Span, arg_count: Option<u32>) {
        let Some(callable_idx) = self.call_owner() else {
            return;
        };
        let ks = kinds();
        let fs = fields();
        let operands: Vec<AstNode<'_>> = if expr.kind_id() == ks.boolean_operator {
            let (op_opt, left_opt, right_opt) = three_fields(expr, fs.operator, fs.left, fs.right);
            // `a and b` is `b` whenever it is called at all.
            let either = op_opt.is_some_and(|op| self.text(op) == "or");
            left_opt
                .filter(|_| either)
                .into_iter()
                .chain(right_opt)
                .collect()
        } else {
            conditional_branches(expr).map_or_else(Vec::new, |branches| {
                <[AstNode<'_>; 2]>::from(branches).into()
            })
        };
        let mut targets: Vec<BindingSource> = Vec::new();
        let mut opaque = operands.is_empty();
        for operand in operands {
            let value = unwrap_parens(operand);
            if value.kind_id() == ks.none_kw {
                continue;
            }
            let nested = self.function_alternatives(value);
            if !nested.is_empty() {
                targets.extend(nested);
            } else if let Some(source) = self.bound_method_value(value).or_else(|| {
                self.classify_rhs(value)
                    .filter(|found| matches!(found, BindingSource::FunctionValue { target: _ }))
            }) {
                targets.push(source);
            } else {
                opaque = true;
            }
        }
        let text: Vec<&str> = self.text(expr).split_whitespace().collect();
        let slot = format!("({})", text.join(" "));
        if opaque && !targets.is_empty() {
            targets.push(BindingSource::FunctionValue {
                target: "<closure>".to_owned(),
            });
        }
        for target in targets {
            self.hir.bindings.push(Binding::new(
                slot.clone(),
                target,
                Some(callable_idx),
                span,
                span,
            ));
        }
        let call = CallSite::new(slot, None, Vec::new(), Some(callable_idx), span);
        self.hir.calls.push(with_arg_count(call, arg_count));
    }

    /// The class a subscript callee parametrizes (`Context` of `Context[dict]`, `list` of
    /// `list[Foo]`, `defaultdict` of `defaultdict[str, Foo]`; PEP 560 / PEP 585): a known
    /// class, a CamelCase name no local holds, a builtin class nothing rebinds, or a
    /// lowercase standard container class the file imports.
    fn parametrized_class(&self, subscript: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let value = subscript
            .child_by_field_id(fields().value)
            .map(unwrap_parens)
            .filter(|value| value.kind_id() == ks.identifier || value.kind_id() == ks.attribute)?;
        let text = self.text(value);
        let last = last_segment(text);
        let unshadowed = self.local(text).is_none();
        let is_bare = value.kind_id() == ks.identifier;
        let builtin = is_bare
            && unshadowed
            && crate::is_builtin_type_name(text)
            && !self.module_defs.contains(text)
            && !self.imported_names.contains(text)
            && !self.module_types.contains_key(text);
        (self.module_classes.contains(text)
            || self.imported_classes.contains(text)
            || is_camel_case(last) && unshadowed
            || builtin
            || unshadowed && self.std_container_class(text))
        .then(|| text.to_owned())
    }

    /// Whether `written` names a standard-library container class through the file's
    /// imports (`defaultdict` under `from collections import defaultdict`,
    /// `collections.deque` under `import collections`).
    fn std_container_class(&self, written: &str) -> bool {
        let last = last_segment(written);
        (ELEMENT_CONTAINERS.contains(&last) || MAPPING_CONTAINERS.contains(&last))
            && self
                .imported_name(written)
                .is_some_and(|origin| is_stdlib_module(origin.split('.').next().unwrap_or("")))
    }

    /// The type a call of a parametrized class constructs (`OrderedDict[str, Foo]()` ->
    /// `dict[str, Foo]`, `Box[int]()` -> `Box[int]`): the subscript read as an annotation,
    /// which keeps the type arguments its elements, values and methods are typed by.
    fn parametrized_class_type(&self, subscript: AstNode<'_>) -> Option<String> {
        let class = self.parametrized_class(subscript)?;
        Some(clean_annotation(self.text(subscript)).unwrap_or(class))
    }

    /// Records `name = {..}` / `[..]` / `(..)` holding functions (a dispatch table) in the
    /// current scope, so `name[key]()` may call each of them; any other value assigned to
    /// `name` forgets the table. At module level, also emits `#fn_table:<name>` bindings for
    /// cross-file dispatch table reads.
    fn record_function_table(&mut self, name: &str, value: Option<AstNode<'_>>, span: Span) {
        let owner = self.scope().map(|scope| scope.callable);
        let key = (owner, name.to_owned());
        match value.and_then(|table| self.function_table_entries(table)) {
            Some(mut entries) => {
                // A table the file also stores into (`T[k] = f`, `T.update(k=f)`,
                // `T.append(f)`) holds more than its literal: what is stored, when it
                // names a function of this file, and otherwise a value unknown here.
                let closure = BindingSource::FunctionValue {
                    target: "<closure>".to_owned(),
                };
                for stored in self.table_stores(name) {
                    let known_fn = (self.module_defs.contains(stored)
                        && !self.module_classes.contains(stored))
                        || (self.imported_names.contains(stored)
                            && !self.imported_classes.contains(stored)
                            && !self.used_as_module(stored));
                    let entry = if known_fn {
                        BindingSource::FunctionValue {
                            target: stored.to_owned(),
                        }
                    } else {
                        closure.clone()
                    };
                    if !entries.contains(&entry) {
                        entries.push(entry);
                    }
                }
                if owner.is_none() {
                    for source in &entries {
                        self.hir.bindings.push(
                            Binding::new(
                                format!("{FN_TABLE_PREFIX}{name}"),
                                source.clone(),
                                None,
                                self.file_span,
                                span,
                            )
                            .with_possible(Some(PossibleReason::ReassignableBinding)),
                        );
                    }
                }
                drop(self.function_tables.insert(key, entries));
            }
            None => drop(self.function_tables.remove(&key)),
        }
    }

    /// The values the file stores into the container `name` after building it: the
    /// right-hand side of each `name[key] = value` and each argument (or keyword value) of
    /// `name.update(..)`, `.setdefault(..)`, `.append(..)`, `.extend(..)`, `.add(..)` and
    /// `.insert(..)`, as written (`""` for one that is no plain name).
    fn table_stores(&self, name: &str) -> Vec<&str> {
        const STORING: &[&str] = &["update", "setdefault", "append", "extend", "add", "insert"];
        let is_word = |ch: char| ch.is_alphanumeric() || ch == '_';
        let plain = |text: &'_ str| -> bool { !text.is_empty() && text.chars().all(is_word) };
        let mut stored = Vec::new();
        for (idx, _) in self.src.match_indices(name) {
            let before = self
                .src
                .get(..idx)
                .and_then(|head| head.chars().next_back());
            if before.is_some_and(|ch| is_word(ch) || ch == '.') {
                continue;
            }
            let after = self
                .src
                .get(idx.saturating_add(name.len())..)
                .unwrap_or_default();
            if let Some(rest) = after.strip_prefix('[') {
                // `name[key] = value` (not `==`, and not the literal's own annotation).
                let Some(close) = rest.find(']') else {
                    continue;
                };
                let tail = rest.get(close.saturating_add(1)..).unwrap_or_default();
                let Some(value) = tail
                    .trim_start_matches([' ', '\t'])
                    .strip_prefix('=')
                    .filter(|value| !value.starts_with('='))
                else {
                    continue;
                };
                let line = value.lines().next().unwrap_or_default().trim();
                stored.push(if plain(line) { line } else { "" });
            } else if let Some(rest) = after.strip_prefix('.')
                && let Some((method, args)) = rest.split_once('(')
                && STORING.contains(&method)
            {
                let inner = args.split(')').next().unwrap_or_default();
                for arg in split_top_level(inner, ',') {
                    let value = arg.rsplit('=').next().unwrap_or(arg).trim();
                    stored.push(if plain(value) { value } else { "" });
                }
            } else {
                // A read of the table.
            }
        }
        stored
    }

    /// The functions a dict, list, tuple or set literal holds as values, an opaque
    /// `<closure>` standing for any value that is not a known function; `None` when it holds
    /// no function at all (or is no such literal).
    fn function_table_entries(&self, table: AstNode<'_>) -> Option<Vec<BindingSource>> {
        let ks = kinds();
        let kind_id = table.kind_id();
        let mut values = Vec::new();
        if kind_id == ks.dictionary {
            for_each_named_child(table, |pair| {
                if pair.kind_id() == ks.pair
                    && let Some(value) = pair.child_by_field_id(fields().value)
                {
                    values.push(value);
                }
            });
        } else if kind_id == ks.list || kind_id == ks.tuple || kind_id == ks.set {
            values = collect_named_children(table);
        } else {
            return None;
        }
        let mut entries: Vec<BindingSource> = Vec::new();
        let mut opaque = false;
        for value in values.into_iter().take(MAX_TABLE_TARGETS) {
            match self.callable_value(unwrap_parens(value)) {
                Some(source) if !entries.contains(&source) => entries.push(source),
                Some(_) => {}
                None => opaque = true,
            }
        }
        let closure = BindingSource::FunctionValue {
            target: "<closure>".to_owned(),
        };
        if entries.iter().all(|entry| *entry == closure) {
            return None;
        }
        if opaque && !entries.contains(&closure) {
            entries.push(closure);
        }
        Some(entries)
    }

    /// Unwraps `functools.partial(target, ...)` (nested `partial(...)` included) to `target`.
    fn partial_target<'tree>(&self, mut call: AstNode<'tree>) -> Option<AstNode<'tree>> {
        let ks = kinds();
        let fs = fields();
        let mut out = None;
        for _ in 0_u8..8_u8 {
            if call.kind_id() != ks.call {
                break;
            }
            let (func_opt, args_opt) = two_fields(call, fs.function, fs.arguments);
            let func = func_opt.map(unwrap_parens)?;
            if self.imported_name(self.text(func)).as_deref() != Some("functools.partial") {
                break;
            }
            let args = collect_non_comment_children(args_opt?);
            let target = args
                .first()
                .copied()
                .filter(|arg| {
                    let arg_kind = arg.kind_id();
                    arg_kind != ks.keyword_argument
                        && arg_kind != ks.list_splat
                        && arg_kind != ks.dictionary_splat
                })
                .map(unwrap_parens)?;
            out = Some(target);
            call = target;
        }
        out
    }

    /// Returns the `FunctionValue` entries of a same-file function table expression:
    /// a literal table, a table identifier, `table[key]`, or `table.get(k[, d])` /
    /// `table.pop(k[, d])` / `table.setdefault(k, d)`.
    fn table_entries_for_expr(&self, expr: AstNode<'_>) -> Option<Vec<BindingSource>> {
        let ks = kinds();
        let fs = fields();
        let node = unwrap_parens(expr);
        if let Some(entries) = self.function_table_entries(node) {
            return Some(entries);
        }
        if node.kind_id() == ks.identifier {
            return self.lookup_function_table(self.text(node));
        }
        if node.kind_id() == ks.subscript
            && self.parametrized_class(node).is_none()
            && let Some(value) = node.child_by_field_id(fs.value)
        {
            return self.table_entries_for_expr(value);
        }
        if node.kind_id() == ks.call
            && let (Some(func), Some(args)) = two_fields(node, fs.function, fs.arguments)
            && func.kind_id() == ks.attribute
            && let (Some(obj), Some(attr)) = two_fields(func, fs.object, fs.attribute)
            && matches!(self.text(attr), "get" | "pop" | "setdefault")
        {
            let target_obj = unwrap_parens(obj);
            let mut entries = if target_obj.kind_id() == ks.identifier {
                self.lookup_function_table(self.text(target_obj))?
            } else {
                self.function_table_entries(target_obj)?
            };
            if let Some(extra) = self.table_default_callable(args)
                && !entries.contains(&extra)
            {
                entries.push(extra);
            }
            return Some(entries);
        }
        None
    }

    /// Extracts an optional `default` fallback callable from `.get(k[, d])` / `.pop(k[, d])` /
    /// `.setdefault(k, d)`.
    fn table_default_callable(&self, args: AstNode<'_>) -> Option<BindingSource> {
        let ks = kinds();
        let fs = fields();
        let arg_nodes = collect_non_comment_children(args);
        let default_arg = arg_nodes
            .iter()
            .find(|arg| {
                arg.kind_id() == ks.keyword_argument
                    && arg
                        .child_by_field_id(fs.name)
                        .is_some_and(|n| self.text(n) == "default")
            })
            .and_then(|kw| kw.child_by_field_id(fs.value))
            .or_else(|| {
                arg_nodes
                    .get(1)
                    .copied()
                    .filter(|arg| arg.kind_id() != ks.keyword_argument)
            })?;
        let val = unwrap_parens(default_arg);
        if val.kind_id() == ks.none_kw {
            return None;
        }
        Some(
            self.callable_value(val)
                .unwrap_or_else(|| BindingSource::FunctionValue {
                    target: "<closure>".to_owned(),
                }),
        )
    }

    /// Returns `(imported_table_expr, default_extra)` when `expr` reads from an imported
    /// workspace symbol or module attribute via `.get(...)`, `.pop(...)`, `.setdefault(...)`,
    /// or `[...]`.
    fn imported_table_read(&self, expr: AstNode<'_>) -> Option<(String, Option<BindingSource>)> {
        let ks = kinds();
        let fs = fields();
        let node = unwrap_parens(expr);
        let (table_node, default_extra) = if node.kind_id() == ks.call
            && let (Some(func), Some(args)) = two_fields(node, fs.function, fs.arguments)
            && func.kind_id() == ks.attribute
            && let (Some(obj), Some(attr)) = two_fields(func, fs.object, fs.attribute)
            && matches!(self.text(attr), "get" | "pop" | "setdefault")
        {
            (unwrap_parens(obj), self.table_default_callable(args))
        } else if node.kind_id() == ks.subscript && self.parametrized_class(node).is_none() {
            let mut is_slice = false;
            for_each_named_child(node, |child| {
                if child.kind_id() == ks.slice {
                    is_slice = true;
                }
            });
            if is_slice {
                return None;
            }
            (unwrap_parens(node.child_by_field_id(fs.value)?), None)
        } else {
            return None;
        };
        if self.table_entries_for_expr(table_node).is_some() {
            return None;
        }
        let table_expr = if table_node.kind_id() == ks.identifier {
            let ident = self.text(table_node);
            if self.local(ident).is_some()
                || self.module_defs.contains(ident)
                || self.imported_classes.contains(ident)
            {
                return None;
            }
            let is_workspace_import = self.project_imported_names.contains(ident)
                || (self.imported_names.contains(ident)
                    && self.imported_name(ident).is_some_and(|qual| {
                        !is_stdlib_module(qual.split('.').next().unwrap_or(""))
                    }));
            is_workspace_import.then(|| ident.to_owned())?
        } else if table_node.kind_id() == ks.attribute {
            let text = self.receiver_text(table_node);
            let root = text.split('.').next().unwrap_or("");
            if self.local(root).is_some() || self.module_defs.contains(root) {
                return None;
            }
            let is_workspace_mod = (self.project_imported_names.contains(root)
                || self.imported_module_paths.contains_key(root))
                && self
                    .imported_name(&text)
                    .is_some_and(|qual| !is_stdlib_module(qual.split('.').next().unwrap_or("")));
            is_workspace_mod.then_some(text)?
        } else {
            return None;
        };
        Some((table_expr, default_extra))
    }

    /// Looks up `name` in the current scope's or module's `function_tables`.
    fn lookup_function_table(&self, name: &str) -> Option<Vec<BindingSource>> {
        let local = self.scope().map(|scope| scope.callable);
        self.function_tables
            .get(&(local, name.to_owned()))
            .or_else(|| {
                (local.is_none() || self.local(name).is_none())
                    .then(|| self.function_tables.get(&(None, name.to_owned())))
                    .flatten()
            })
            .cloned()
    }

    /// Lowers `table[key](..)`: a call of each function a statically visible dispatch table
    /// holds (each only possibly the one called), else a call of the element's `__call__`
    /// on the subscript, which the core types from the container (or reports unresolved).
    fn emit_subscript_callee(
        &mut self,
        subscript: AstNode<'_>,
        span: Span,
        arg_count: Option<u32>,
    ) {
        let Some(callable_idx) = self.call_owner() else {
            return;
        };
        if let Some(class) = self.parametrized_class(subscript) {
            // `Box[int](..)` / `Context[dict](..)`: a parametrized class is constructed.
            self.emit_constructor(&class, span, arg_count);
            return;
        }
        // A table written in place (`[on_a, on_b][i]()`, `{"a": on_a}[key]()`).
        let found_entries = subscript
            .child_by_field_id(fields().value)
            .and_then(|value| self.table_entries_for_expr(value));
        if let Some(entries) = found_entries {
            let slot = format!("__table_{}", subscript.start_byte());
            let several = entries.len() > 1;
            for source in entries {
                self.hir.bindings.push(
                    Binding::new(slot.clone(), source, Some(callable_idx), span, span)
                        .with_possible(several.then_some(PossibleReason::ReassignableBinding)),
                );
            }
            let call = CallSite::new(slot, None, Vec::new(), Some(callable_idx), span);
            self.hir.calls.push(with_arg_count(call, arg_count));
            return;
        }
        if let Some((table_expr, _)) = self.imported_table_read(subscript) {
            let receiver = self.receiver_text(subscript);
            self.hir.bindings.push(Binding::new(
                receiver.clone(),
                BindingSource::FieldAccess {
                    expr: format!("{FN_TABLE_READ_PREFIX}{table_expr}"),
                },
                Some(callable_idx),
                span,
                span,
            ));
            let call = CallSite::new(receiver, None, Vec::new(), Some(callable_idx), span);
            self.hir.calls.push(with_arg_count(call, arg_count));
            return;
        }
        let receiver = self.receiver_text(subscript);
        self.emit_dunder_call(&receiver, callable_idx, span, arg_count);
    }

    /// Lowers `make()(..)`: what `make()` returns is called, through a local bound to the
    /// inner call (a function `make` returns is reached as for `f = make(); f()`).
    fn emit_call_result_callee(&mut self, inner: AstNode<'_>, span: Span, arg_count: Option<u32>) {
        let Some(callable_idx) = self.call_owner() else {
            return;
        };
        if let Some(target) = self.partial_target(inner) {
            self.emit_callee(target, span, None, None);
            return;
        }
        if let Some(arg) = self.type_of_arg(inner)
            && let Some(owner) = self.receiver_class(arg).map(|ctx| ctx.name.clone())
        {
            self.emit_constructor(&owner, span, arg_count);
            return;
        }
        if let Some(entries) = self.table_entries_for_expr(inner) {
            let slot = format!("__table_{}", inner.start_byte());
            let several = entries.len() > 1;
            for source in entries {
                self.hir.bindings.push(
                    Binding::new(slot.clone(), source, Some(callable_idx), span, span)
                        .with_possible(several.then_some(PossibleReason::ReassignableBinding)),
                );
            }
            let call = CallSite::new(slot, None, Vec::new(), Some(callable_idx), span);
            self.hir.calls.push(with_arg_count(call, arg_count));
            return;
        }
        // The slot is the inner call as written, so a report names the source
        // (`getattr(self, name)()`), and is bound where that call is made.
        let slot = self.receiver_text(inner);
        let made = inner.span();
        let scope_span = self.scope().map_or(span, |scope| scope.span);
        if let Some((fixture_name, _)) = self.getfixturevalue_arg(inner) {
            self.hir.bindings.push(Binding::new(
                slot.clone(),
                BindingSource::CallReturn {
                    expr: format!("{FIXTURE_MARKER}.{fixture_name}()"),
                    return_index: 0,
                },
                Some(callable_idx),
                scope_span,
                made,
            ));
            let outer = Span::new(made.end_line, span.end_line, made.end_byte, span.end_byte);
            let call = CallSite::new(slot, None, Vec::new(), Some(callable_idx), outer);
            self.hir.calls.push(with_arg_count(call, arg_count));
            return;
        }
        if let Some(BindingSource::ExplicitType { type_name }) = self.classify_rhs(inner) {
            // `Validator(..)(value)`: the instance's `__call__` runs.
            self.push_local(
                callable_idx,
                slot.clone(),
                BindingSource::ExplicitType { type_name },
                scope_span,
                made,
            );
            self.emit_dunder_call(&slot, callable_idx, span, arg_count);
            return;
        }
        if let Some((table_expr, default_extra)) = self.imported_table_read(inner) {
            self.hir.bindings.push(Binding::new(
                slot.clone(),
                BindingSource::FieldAccess {
                    expr: format!("{FN_TABLE_READ_PREFIX}{table_expr}"),
                },
                Some(callable_idx),
                scope_span,
                made,
            ));
            if let Some(extra) = default_extra {
                self.hir.bindings.push(
                    Binding::new(slot.clone(), extra, Some(callable_idx), scope_span, made)
                        .with_possible(Some(PossibleReason::ReassignableBinding)),
                );
            }
        }
        let expr = self.receiver_text(inner);
        self.hir.bindings.push(Binding::new(
            slot.clone(),
            BindingSource::CallReturn {
                expr,
                return_index: 0,
            },
            Some(callable_idx),
            scope_span,
            made,
        ));
        // The outer call runs once the inner one returned: it starts where that call ends.
        let outer = Span::new(made.end_line, span.end_line, made.end_byte, span.end_byte);
        let call = CallSite::new(slot, None, Vec::new(), Some(callable_idx), outer);
        self.hir.calls.push(with_arg_count(call, arg_count));
    }

    /// Emits a bare call `name()`, rewriting nested defs and skipping dynamic locals.
    fn emit_bare(
        &mut self,
        name: &str,
        span: Span,
        args_span: Option<Span>,
        arg_count: Option<u32>,
    ) {
        let Some(callable_idx) = self.call_owner() else {
            return;
        };
        let class_receiver = self
            .scope()
            .and_then(|scope| scope.class_receiver.as_ref().zip(scope.receiver.as_ref()))
            .filter(|&(_, receiver)| receiver == name)
            .map(|(class, _)| class.clone());
        let callee = if let Some(qualified) = self.nested_def(name) {
            qualified
        } else if let Some((owner, qualified)) = self.enclosing_class_nested_def(name) {
            let call = CallSite::new(qualified, owner, Vec::new(), Some(callable_idx), span);
            self.hir.calls.push(with_arg_count(call, arg_count));
            return;
        } else if let Some((mod_alias, sym)) = self
            .scope()
            .and_then(|scope| scope.local_symbol_aliases.get(name))
            .cloned()
        {
            let call = CallSite::new(sym, Some(mod_alias), Vec::new(), Some(callable_idx), span);
            self.hir.calls.push(with_arg_count(call, arg_count));
            return;
        } else if let Some(class) = class_receiver {
            // `cls(...)` in a `@classmethod` constructs the class.
            class
        } else if self
            .scope()
            .is_some_and(|scope| scope.receiver.as_deref() == Some(name))
        {
            // Calling the instance receiver (`self(...)`) invokes `self.__call__(...)`.
            self.emit_dunder_call(name, callable_idx, span, arg_count);
            return;
        } else if let Some(type_name) = self
            .scope()
            .and_then(|scope| scope.param_types.get(name))
            .cloned()
            .or_else(|| self.narrowed_local_type(name, span))
        {
            // Calling a typed parameter or local (`highlighter: Highlighter`) runs its class's
            // `__call__`; a `Callable` or class-object value is dynamic.
            let class_object = self
                .scope()
                .is_some_and(|scope| scope.class_objects.contains(name));
            if !class_object && is_instance_type(&type_name) {
                self.emit_dunder_call(name, callable_idx, span, arg_count);
            } else if class_object && self.constructible(&type_name) {
                // `kind()` for a `kind: type[Session]` parameter constructs a Session.
                self.emit_constructor(&type_name, span, arg_count);
            } else {
                // A class object of no one class, or a `Callable`: the target is dynamic.
            }
            return;
        } else if let Some(is_function) = self.local(name) {
            // A (lazy) import may rebind the name in some branch.
            let member = !self.imported_names.contains(name)
                && self
                    .scope()
                    .is_some_and(|scope| scope.member_values.get(name) == Some(&true));
            if !is_function && !member {
                if self.has_typed_local_binding(callable_idx, name) {
                    self.emit_dunder_call(name, callable_idx, span, arg_count);
                }
                return;
            }
            if member {
                self.emit_multi_member_bindings(name, callable_idx, span);
                self.emit_dunder_call(name, callable_idx, span, arg_count);
            } else if is_function && self.is_call_return_local(callable_idx, name) {
                self.emit_dunder_call(name, callable_idx, span, arg_count);
            } else {
                // Plain function-value local.
            }
            self.scope()
                .and_then(|scope| scope.imported_fn_aliases.get(name))
                .and_then(Option::as_ref)
                .cloned()
                .unwrap_or_else(|| name.to_owned())
        } else if !self.module_defs.contains(name)
            && !self.imported_names.contains(name)
            && is_builtin_name(name)
        {
            return;
        } else if is_builtin_name(name)
            && (self.module_classes.contains(name) || self.imported_classes.contains(name))
        {
            self.emit_shadowed_builtin_constructor(name, callable_idx, span, args_span, arg_count);
            return;
        } else if !self.module_defs.contains(name)
            && !self.module_classes.contains(name)
            && self
                .module_types
                .get(name)
                .is_some_and(|ty| is_instance_type(ty))
        {
            self.emit_dunder_call(name, callable_idx, span, arg_count);
            return;
        } else {
            self.record_wrapped_bare_binding(name, callable_idx, span);
            name.to_owned()
        };
        let arity = (!self.is_wrapped(&callee)).then_some(arg_count).flatten();
        let call = CallSite::new(callee, None, Vec::new(), Some(callable_idx), span);
        self.hir.calls.push(with_arg_count(call, arity));
    }

    /// Records a decorator-wrapped `FunctionValue` binding for a bare call to `name`.
    fn record_wrapped_bare_binding(&mut self, name: &str, callable_idx: usize, span: Span) {
        if self.is_wrapped(name) {
            let source = BindingSource::FunctionValue {
                target: name.to_owned(),
            };
            self.hir.bindings.push(
                Binding::new(name.to_owned(), source, Some(callable_idx), span, span)
                    .with_possible(Some(PossibleReason::DecoratorWrapped)),
            );
        }
    }

    /// Emits a `qualifier.__call__(...)` call site for invoking a callable instance.
    fn emit_dunder_call(
        &mut self,
        qualifier: &str,
        callable_idx: usize,
        span: Span,
        arg_count: Option<u32>,
    ) {
        let call = CallSite::new(
            "__call__".to_owned(),
            Some(qualifier.to_owned()),
            Vec::new(),
            Some(callable_idx),
            span,
        );
        self.hir.calls.push(with_arg_count(call, arg_count));
    }

    /// Whether `name` in `callable_idx` (or an enclosing closure scope) has a binding that may
    /// resolve to a callable class/Protocol.
    fn has_typed_local_binding(&self, callable_idx: usize, name: &str) -> bool {
        self.hir.bindings.iter().rev().any(|binding| {
            let in_scope = binding.enclosing_callable == Some(callable_idx)
                || binding
                    .enclosing_callable
                    .is_some_and(|enc| self.scopes.iter().any(|scope| scope.callable == enc));
            in_scope
                && binding.name == name
                && matches!(
                    binding.source,
                    BindingSource::CollectionElem { collection: _ }
                        | BindingSource::FieldAccess { expr: _ }
                        | BindingSource::CallReturn {
                            expr: _,
                            return_index: _,
                        }
                        | BindingSource::ExplicitType { type_name: _ }
                        | BindingSource::Alias { target: _ }
                )
        })
    }

    /// Whether `name` in `callable_idx` has a `CallReturn` binding (which may return a callable
    /// class/Protocol instance in addition to a plain function).
    fn is_call_return_local(&self, callable_idx: usize, name: &str) -> bool {
        self.hir.bindings.iter().rev().any(|binding| {
            binding.enclosing_callable == Some(callable_idx)
                && binding.name == name
                && matches!(
                    binding.source,
                    BindingSource::CallReturn {
                        expr: _,
                        return_index: _,
                    }
                )
        })
    }

    /// Emits a `__init__` call for a project class shadowing a Python builtin name (e.g. `Warning`),
    /// bypassing the core's bare-builtin filter.
    fn emit_shadowed_builtin_constructor(
        &mut self,
        name: &str,
        callable_idx: usize,
        span: Span,
        args_span: Option<Span>,
        arg_count: Option<u32>,
    ) {
        self.bind_call_scoped_type(name, name.to_owned(), callable_idx, span, args_span);
        let call = CallSite::new(
            "__init__".to_owned(),
            Some(name.to_owned()),
            Vec::new(),
            Some(callable_idx),
            span,
        );
        self.hir.calls.push(with_arg_count(call, arg_count));
    }

    /// Binds a call-scoped receiver `slot` to an explicit `type_name`, excluding `args_span`.
    fn bind_call_scoped_type(
        &mut self,
        slot: &str,
        type_name: String,
        callable_idx: usize,
        span: Span,
        args_span: Option<Span>,
    ) {
        let mut binding = Binding::new(
            slot.to_owned(),
            BindingSource::ExplicitType { type_name },
            Some(callable_idx),
            span,
            span,
        );
        binding.exclusive_with.extend(args_span);
        self.hir.bindings.push(binding);
    }

    /// Whether `name` is a module function a decorator wraps, so a call runs the wrapper.
    fn is_wrapped(&self, name: &str) -> bool {
        self.wrapped_defs.contains(name) && !self.imported_names.contains(name)
    }

    /// Emits call-scoped [`BindingSource::FunctionValue`] bindings when a member-valued local
    /// or closure variable (`remove_reader = selector.remove_reader` / `loop.remove_reader`)
    /// has multiple distinct bound method targets so every branch target resolves.
    fn emit_multi_member_bindings(&mut self, name: &str, callable_idx: usize, span: Span) {
        let Some(targets) = self
            .scope()
            .and_then(|scope| scope.member_targets.get(name))
            .filter(|list| list.len() > 1)
            .cloned()
        else {
            return;
        };
        for target in targets {
            self.hir.bindings.push(Binding::new(
                name.to_owned(),
                BindingSource::FunctionValue { target },
                Some(callable_idx),
                span,
                span,
            ));
        }
    }

    /// Emits a qualified call `object.attr()`.
    fn emit_method(
        &mut self,
        object: AstNode<'_>,
        attr: String,
        span: Span,
        args_span: Option<Span>,
        arg_count: Option<u32>,
    ) {
        let ks = kinds();
        let Some(callable_idx) = self.call_owner() else {
            return;
        };
        let obj_kind = object.kind_id();
        let (qualifier, is_super) = if obj_kind == ks.call
            && object
                .child_by_field_id(fields().function)
                .is_some_and(|func| self.text(func) == "super")
        {
            let Some(super_qual) =
                self.super_qualifier(object, (callable_idx, &attr), span, args_span)
            else {
                return;
            };
            (super_qual, true)
        } else {
            if obj_kind == ks.identifier
                && attr == "__class__"
                && let Some(owner) = self.receiver_class(object).map(|ctx| ctx.name.clone())
            {
                // `self.__class__(...)` constructs an instance of the enclosing class.
                self.emit_constructor(&owner, span, arg_count);
                return;
            }
            if obj_kind == ks.identifier
                && self
                    .receiver_class(object)
                    .is_some_and(|ctx| ctx.properties.contains(&attr))
            {
                self.emit_property_call(object, &attr, callable_idx, span, arg_count);
                return;
            }
            if let Some(constructed) = self.synthetic_receiver_type(object) {
                let slot = "__cls_call";
                self.bind_call_scoped_type(slot, constructed, callable_idx, span, args_span);
                (slot.to_owned(), false)
            } else if let Some((root_ty, suffix)) = self.synthetic_chain_receiver_type(object) {
                let slot = "__cls_call";
                self.bind_call_scoped_type(slot, root_ty, callable_idx, span, args_span);
                (format!("{slot}{suffix}"), false)
            } else {
                self.register_module_chain_imports(object);
                let text = self.receiver_text(object);
                let nested_ctor = format!("{text}.{attr}");
                if self.nested_class_names.contains(&nested_ctor) {
                    self.emit_constructor(&nested_ctor, span, arg_count);
                    return;
                }
                if let Some(class) = self.receiver_class_object(object, &attr) {
                    // `self.session_class()` constructs the class the attribute holds.
                    self.emit_constructor(&class, span, arg_count);
                    return;
                }
                if obj_kind == ks.identifier
                    && self.emit_attr_callable(&text, &attr, span, arg_count)
                    && !self
                        .field_type(&attr)
                        .is_some_and(|ty| is_instance_type(&ty))
                {
                    return;
                }
                if self.emit_callable_attr_shortcut(
                    object,
                    obj_kind,
                    &text,
                    &attr,
                    callable_idx,
                    span,
                    arg_count,
                ) {
                    return;
                }
                if let Some(narrowed_ty) = self.narrowed_attr_type(&text, span) {
                    let slot = "__narrow";
                    self.bind_call_scoped_type(slot, narrowed_ty, callable_idx, span, args_span);
                    (slot.to_owned(), false)
                } else if let Some(field_ty) = self.decorator_class_field_type(object, &text, span)
                {
                    let slot = "__cls_attr";
                    self.bind_call_scoped_type(slot, field_ty, callable_idx, span, args_span);
                    (slot.to_owned(), false)
                } else {
                    self.shadow_imported_class(object, span, args_span);
                    self.bind_derived_receiver(object, &text, callable_idx, span, args_span);
                    (text, false)
                }
            }
        };
        let call = CallSite::new(attr, Some(qualifier), Vec::new(), Some(callable_idx), span)
            .with_non_virtual(is_super);
        self.hir.calls.push(with_arg_count(call, arg_count));
    }

    /// Types a receiver whose value the core cannot read from its text `text`: an element a
    /// builtin hands out (`next(gen()).go()`, `max(xs).go()`) and an awaited call
    /// (`(await load()).go()`, the coroutine's declared result). The receiver keeps its
    /// source text and is bound, for this call only, to what it reads.
    fn bind_derived_receiver(
        &mut self,
        object: AstNode<'_>,
        text: &str,
        callable_idx: usize,
        call_span: Span,
        args_span: Option<Span>,
    ) {
        let ks = kinds();
        let value = unwrap_parens(object);
        let derived = if value.kind_id() == ks.await_expr {
            value
                .named_child(0)
                .filter(|awaited| awaited.kind_id() == ks.call)
                .and_then(|awaited| self.classify_call_rhs(awaited))
        } else if value.kind_id() == ks.call {
            self.getfixturevalue_arg(value)
                .map(|(fixture_name, _)| BindingSource::CallReturn {
                    expr: format!("{FIXTURE_MARKER}.{fixture_name}()"),
                    return_index: 0,
                })
                .or_else(|| {
                    self.element_of_call(value)
                        .map(|collection| BindingSource::CollectionElem {
                            collection: self.text(collection).to_owned(),
                        })
                })
        } else {
            None
        };
        let Some(source) = derived else {
            return;
        };
        let mut binding = Binding::new(
            text.to_owned(),
            source,
            Some(callable_idx),
            call_span,
            call_span,
        );
        binding.exclusive_with.extend(args_span);
        self.hir.bindings.push(binding);
    }

    /// Emits a 0-arg property getter read plus `__call__` when a same-file `@property`
    /// returns a callable instance (`self.prop(args...)`).
    fn emit_property_call(
        &mut self,
        object: AstNode<'_>,
        attr: &str,
        callable_idx: usize,
        span: Span,
        arg_count: Option<u32>,
    ) {
        let obj_text = self.text(object).to_owned();
        let prop = CallSite::new(
            attr.to_owned(),
            Some(obj_text.clone()),
            Vec::new(),
            Some(callable_idx),
            span,
        )
        .with_property_access(true);
        self.hir.calls.push(with_arg_count(prop, Some(0)));
        if let Some(target_cls) = self
            .receiver_class(object)
            .and_then(|ctx| self.class_object_field_target(ctx, attr))
        {
            self.emit_constructor(&target_cls, span, arg_count);
        } else if self
            .field_type(attr)
            .is_some_and(|ty| is_instance_type(&ty))
        {
            self.emit_dunder_call(&format!("{obj_text}.{attr}"), callable_idx, span, arg_count);
        } else {
            // Non-callable property.
        }
    }

    /// Handles stored callable fields, callable `Protocol` fields, and nullable `@property`
    /// attributes (`if self.adapter: self.adapter(x)`), returning `true` when the call is
    /// completely handled and should not also emit a regular method call.
    #[expect(
        clippy::too_many_arguments,
        reason = "carries parsed call components from emit_method"
    )]
    fn emit_callable_attr_shortcut(
        &mut self,
        object: AstNode<'_>,
        obj_kind: u16,
        text: &str,
        attr: &str,
        callable_idx: usize,
        span: Span,
        arg_count: Option<u32>,
    ) -> bool {
        let ks = kinds();
        if obj_kind == ks.identifier && self.is_stored_callable(text, attr) {
            if self.field_type(attr).is_some_and(|ty| {
                is_instance_type(&ty)
                    || (!is_dynamic_annotation(&ty)
                        && !is_builtin_name(type_head(&ty))
                        && (self.module_classes.contains(type_head(&ty))
                            || self.imported_names.contains(type_head(&ty))))
            }) {
                let call = CallSite::new(
                    "__call__".to_owned(),
                    Some(format!("{text}.{attr}")),
                    Vec::new(),
                    Some(callable_idx),
                    span,
                );
                self.hir.calls.push(with_arg_count(call, arg_count));
            }
            return true;
        }
        if self.protocol_callable_fields.contains(attr) {
            self.emit_dunder_call(&format!("{text}.{attr}"), callable_idx, span, arg_count);
            if !self
                .receiver_class(object)
                .is_some_and(|ctx| ctx.methods.contains(attr))
            {
                return true;
            }
        }
        let attr_path = format!("{text}.{attr}");
        if self
            .scope()
            .is_some_and(|scope| scope.nullable_attrs.contains(&attr_path))
        {
            let prop = CallSite::new(
                attr.to_owned(),
                Some(text.to_owned()),
                Vec::new(),
                Some(callable_idx),
                span,
            )
            .with_property_access(true);
            self.hir.calls.push(with_arg_count(prop, Some(0)));
            self.emit_dunder_call(&attr_path, callable_idx, span, arg_count);
            return true;
        }
        false
    }

    /// Returns the concrete class name for synthetic method receivers: `self.__class__`,
    /// `self.__class__(...)`, `cls_obj(...)`, `cast(T, expr)`, `type(self)`,
    /// `list[Foo]()`, or `partial(Cls, ...)()`.
    fn synthetic_receiver_type(&self, object: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let recv = unwrap_parens(object);
        let obj_kind = recv.kind_id();
        if obj_kind == ks.attribute {
            let (inner_obj, inner_attr) = two_fields(recv, fields().object, fields().attribute);
            if self.text(inner_attr?) == "__class__" {
                return self.receiver_class(inner_obj?).map(|ctx| ctx.name.clone());
            }
            return None;
        }
        if obj_kind != ks.call {
            return None;
        }
        self.self_class_call_type(recv)
            .or_else(|| self.local_class_call_type(recv))
            .or_else(|| self.local_class_object_call_type(recv))
            .or_else(|| self.class_object_call_type(recv))
            .or_else(|| self.cast_type(recv))
            .or_else(|| {
                let func = unwrap_parens(recv.child_by_field_id(fields().function)?);
                if func.kind_id() == ks.subscript {
                    self.parametrized_class_type(func)
                } else if func.kind_id() == ks.identifier
                    && let Some(alias_ty) = self.type_aliases.get(self.text(func))
                    && alias_ty.contains('[')
                    && is_instance_type(alias_ty)
                {
                    Some(alias_ty.clone())
                } else if func.kind_id() == ks.call
                    && let Some(target) = self.partial_target(func)
                {
                    self.constructed_class_name(target)
                } else {
                    None
                }
            })
            .or_else(|| {
                let arg = self.type_of_arg(recv)?;
                self.receiver_class(arg).map(|ctx| ctx.name.clone())
            })
    }

    /// Returns `(root_type, ".a.b")` when `object` is an attribute/subscript/method-call chain
    /// rooted at a synthetic receiver such as `cast(T, expr).attr.sub`, `self.__class__().attr`,
    /// `list[Foo]()[0]`, or `Box[Foo]().get()`.
    fn synthetic_chain_receiver_type(&self, object: AstNode<'_>) -> Option<(String, String)> {
        let ks = kinds();
        let fs = fields();
        let mut cur = unwrap_parens(object);
        let mut segments: Vec<String> = Vec::new();
        loop {
            let cur_kind = cur.kind_id();
            let (step, next) = if cur_kind == ks.attribute {
                let (Some(inner_obj), Some(inner_attr)) = two_fields(cur, fs.object, fs.attribute)
                else {
                    return None;
                };
                (
                    format!(".{}", self.text(inner_attr)),
                    unwrap_parens(inner_obj),
                )
            } else if cur_kind == ks.subscript {
                let val = cur.child_by_field_id(fs.value)?;
                let mut is_slice = false;
                let mut key_node = None;
                for_each_named_child(cur, |child| {
                    if !child.same_range(val) {
                        if child.kind_id() == ks.slice {
                            is_slice = true;
                        } else if key_node.is_none() {
                            key_node = Some(child);
                        } else {
                            // Extra subscript child.
                        }
                    }
                });
                if is_slice {
                    return None;
                }
                let index_tok = key_node
                    .filter(|key| key.kind_id() == ks.integer)
                    .map_or_else(|| "[0]".to_owned(), |key| format!("[{}]", self.text(key)));
                (index_tok, unwrap_parens(val))
            } else if cur_kind == ks.call {
                let func = cur.child_by_field_id(fs.function).map(unwrap_parens)?;
                if func.kind_id() != ks.attribute {
                    return None;
                }
                let (Some(inner_obj), Some(inner_attr)) = two_fields(func, fs.object, fs.attribute)
                else {
                    return None;
                };
                (
                    format!(".{}()", self.text(inner_attr)),
                    unwrap_parens(inner_obj),
                )
            } else {
                return None;
            };
            segments.push(step);
            if let Some(ty) = self.synthetic_receiver_type(next) {
                segments.reverse();
                return Some((ty, segments.concat()));
            }
            cur = next;
        }
    }

    /// Returns the enclosing class field type for a bare identifier receiver inside a method
    /// decorator (`@_dispatch.register(...)`), where Python resolves names in the class body.
    fn decorator_class_field_type(
        &self,
        object: AstNode<'_>,
        name: &str,
        span: Span,
    ) -> Option<String> {
        if object.kind_id() != kinds().identifier
            || self
                .scope()
                .is_none_or(|scope| span.start_byte >= scope.body_start)
        {
            return None;
        }
        self.field_type(name)
            .filter(|ty| !is_dynamic_annotation(ty))
    }

    /// Resolves the receiver qualifier for `super()` or 2-argument `super(Cls, self)`.
    ///
    /// For `super(Cls, self)` where `Cls` is one of the enclosing class's bases, lookup starts
    /// at the bases declared *after* `Cls` in MRO order.
    fn super_qualifier(
        &mut self,
        object: AstNode<'_>,
        site: (usize, &str),
        span: Span,
        args_span: Option<Span>,
    ) -> Option<String> {
        let fs = fields();
        let (callable_idx, _) = site;
        let has_super = self.scope().is_some_and(|scope| scope.has_super);
        let args = object.child_by_field_id(fs.arguments);
        let first_arg = args.and_then(|list| list.named_child(0));
        let Some(cls_arg) = first_arg else {
            return Some(self.zero_arg_super(has_super, site, span, args_span));
        };
        let cls_text = self.text(cls_arg).to_owned();
        let cls_last = last_segment(&cls_text);
        let Some(ctx) = self
            .scopes
            .iter()
            .rev()
            .find_map(|scope| scope.class_ctx.as_ref())
            .cloned()
        else {
            return Some(self.zero_arg_super(has_super, site, span, args_span));
        };
        if cls_text == ctx.name || cls_last == last_segment(&ctx.name) {
            return Some(self.zero_arg_super(has_super, site, span, args_span));
        }
        if let Some(pos) = ctx
            .super_bases
            .iter()
            .position(|base| base == &cls_text || last_segment(base) == cls_last)
        {
            let remaining = ctx.super_bases.get(pos.saturating_add(1)..)?;
            let target_type = match remaining.len() {
                // Past the last workspace base: the builtin the class extends, or `object`.
                0 => super_floor(ctx.builtin_base.as_deref(), site.1),
                1 => remaining.first()?.clone(),
                _ => {
                    let synth_name = format!("{}.__super_after_{pos}__", ctx.name);
                    if !self.hir.types.iter().any(|ty| ty.name == synth_name) {
                        let base_fields = remaining
                            .iter()
                            .map(|base| Field::new(None, base.clone(), span))
                            .collect();
                        self.hir.types.push(TypeDecl::new(
                            synth_name.clone(),
                            TypeKind::Class,
                            Vec::new(),
                            base_fields,
                            Vec::new(),
                            None,
                            span,
                        ));
                    }
                    synth_name
                }
            };
            let slot = format!("super({cls_text})");
            let mut binding = Binding::new(
                slot.clone(),
                BindingSource::ExplicitType {
                    type_name: target_type,
                },
                Some(callable_idx),
                span,
                span,
            );
            binding.exclusive_with.extend(args_span);
            self.hir.bindings.push(binding);
            return Some(slot);
        }
        has_super.then(|| "super()".to_owned())
    }

    /// The receiver of `super().m()` in the current class: `super()` (bound to the next
    /// base in [`Self::bind_signature`]) when the class lists bases. A class that lists
    /// none (a cooperative mixin) reaches the class after it in the MRO of whatever class
    /// mixes it in: one of the bases this file's subclasses list after it, or a class the
    /// file cannot see (`object` standing for it), so each is only possibly the target.
    fn zero_arg_super(
        &mut self,
        has_super: bool,
        (callable_idx, method): (usize, &str),
        span: Span,
        args_span: Option<Span>,
    ) -> String {
        let slot = "super()".to_owned();
        if has_super {
            return slot;
        }
        let Some((class, builtin_base)) = self
            .scopes
            .iter()
            .rev()
            .find_map(|scope| scope.class_ctx.as_ref())
            .map(|ctx| (ctx.name.clone(), ctx.builtin_base.clone()))
        else {
            return slot;
        };
        let mut next = self.mixin_next_bases(last_segment(&class));
        next.push(super_floor(builtin_base.as_deref(), method));
        let mut binding = Binding::new(
            slot.clone(),
            BindingSource::ExplicitType {
                type_name: next.join(" | "),
            },
            Some(callable_idx),
            span,
            span,
        );
        binding.exclusive_with.extend(args_span);
        self.hir.bindings.push(binding);
        slot
    }

    /// Emits a call through an instance attribute bound to one or more known callables
    /// (`self._add_method_dunders = self._add_method_dunders_safe` / `..._unsafe`), routing
    /// through scoped [`BindingSource::FunctionValue`] bindings so multiple targets stay
    /// possible ([`PossibleReason::ReassignableBinding`]) and a single target stays certain.
    fn emit_attr_callable(
        &mut self,
        receiver: &str,
        attr: &str,
        span: Span,
        arg_count: Option<u32>,
    ) -> bool {
        let Some(scope) = self.scope() else {
            return false;
        };
        if scope.receiver.as_deref() != Some(receiver) {
            return false;
        }
        let callable_idx = scope.callable;
        let Some(targets) = self
            .scopes
            .iter()
            .rev()
            .find_map(|outer| outer.class_ctx.as_ref())
            .and_then(|ctx| ctx.callable_attrs.get(attr))
            .cloned()
        else {
            return false;
        };
        let slot = format!("{receiver}.{attr}");
        for target in targets {
            let bound = match target {
                AttrCallableTarget::SelfMethod(method) => format!("{receiver}.{method}"),
                AttrCallableTarget::ModuleFunction(func) => func,
                AttrCallableTarget::Opaque => "<closure>".to_owned(),
            };
            self.hir.bindings.push(Binding::new(
                slot.clone(),
                BindingSource::FunctionValue { target: bound },
                Some(callable_idx),
                span,
                span,
            ));
        }
        let call = CallSite::new(slot, None, Vec::new(), Some(callable_idx), span);
        self.hir.calls.push(with_arg_count(call, arg_count));
        true
    }

    /// Gives an imported class used as a qualifier (`Foo.create()`, `Foo.create().run()`) a
    /// call-scoped type binding so the receiver resolves through the type index instead of the
    /// module import, without shadowing constructor calls (`Foo()`) elsewhere in the function or
    /// inside call arguments.
    fn shadow_imported_class(
        &mut self,
        object: AstNode<'_>,
        call_span: Span,
        args_span: Option<Span>,
    ) {
        let mut excluded: Vec<Span> = args_span.into_iter().collect();
        let Some(root) = self.qualifier_class_root(object, &mut excluded) else {
            return;
        };
        if !self.imported_classes.contains(&root) || self.local(&root).is_some() {
            return;
        }
        let Some(callable_idx) = self.scope().map(|scope| scope.callable) else {
            return;
        };
        let mut binding = Binding::new(
            root.clone(),
            BindingSource::ExplicitType { type_name: root },
            Some(callable_idx),
            call_span,
            call_span,
        );
        binding.exclusive_with.extend(excluded);
        self.hir.bindings.push(binding);
    }

    /// Returns the root identifier of a class-attribute qualifier chain (`Foo`, `Foo.make()`,
    /// `Foo.attr`), collecting any intermediate call argument spans to exclude from shadowing.
    /// Returns `None` when the root is a constructor call (`Foo(...)`), which must not be
    /// shadowed by a local binding.
    fn qualifier_class_root(
        &self,
        object: AstNode<'_>,
        excluded: &mut Vec<Span>,
    ) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let mut current = object;
        loop {
            let kind_id = current.kind_id();
            if kind_id == ks.identifier {
                return Some(self.text(current).to_owned());
            } else if kind_id == ks.parenthesized_expression {
                current = current.named_child(0)?;
            } else if kind_id == ks.attribute {
                current = current.child_by_field_id(fs.object)?;
            } else if kind_id == ks.call {
                let (func_opt, args_opt) = two_fields(current, fs.function, fs.arguments);
                if let Some(args) = args_opt {
                    excluded.push(args.span());
                }
                let func = func_opt?;
                if func.kind_id() != ks.attribute {
                    return None;
                }
                current = func.child_by_field_id(fs.object)?;
            } else {
                return None;
            }
        }
    }

    /// Emits callback/class-value references for arguments (`Depends(dep)`, `register(cls=Foo)`).
    fn callback_args(&mut self, args: AstNode<'_>, skip_first: bool) {
        if self.in_type_use > 0 {
            return;
        }
        let ks = kinds();
        let fs = fields();
        let mut first = true;
        for_each_named_child(args, |arg| {
            let kind_id = arg.kind_id();
            if kind_id == ks.comment {
                return;
            }
            if first {
                first = false;
                if skip_first {
                    return;
                }
            }
            let value = if kind_id == ks.keyword_argument {
                two_fields(arg, fs.name, fs.value).1
            } else {
                Some(arg)
            };
            if let Some(val) = value {
                self.emit_value_ref(val);
            }
        });
    }

    /// Emits a `function_ref` when `expr` (not inside a type-use position) names a visible
    /// function, class, bound method, or module/class attribute.
    fn emit_value_ref(&mut self, expr: AstNode<'_>) {
        if self.in_type_use > 0 {
            return;
        }
        let Some(callable_idx) = self.call_owner() else {
            return;
        };
        self.emit_value_ref_for(expr, callable_idx, false);
    }

    /// Worker for [`Self::emit_value_ref`] and [`Self::scan_dependency_calls`] emitting from
    /// `callable_idx`.
    fn emit_value_ref_for(
        &mut self,
        expr: AstNode<'_>,
        callable_idx: usize,
        include_imported_fn: bool,
    ) {
        let ks = kinds();
        let fs = fields();
        let val = unwrap_parens(expr);
        let kind_id = val.kind_id();
        if kind_id == ks.identifier {
            let name = self.text(val);
            let nested = if self
                .scopes
                .last()
                .is_some_and(|scope| val.start_byte_u32() < scope.body_start)
            {
                let outer_end = self.scopes.len().saturating_sub(1);
                self.scopes
                    .get(..outer_end)
                    .into_iter()
                    .flatten()
                    .rev()
                    .find_map(|scope| scope.nested.get(name).cloned())
            } else {
                self.nested_def(name)
            };
            let target = nested.or_else(|| {
                if self.shadows_module_def(name, val.start_byte_u32()) {
                    return None;
                }
                let known_module_def = self.module_defs.contains(name);
                let known_imported_class = self.imported_classes.contains(name);
                let known_imported_fn = (include_imported_fn || !self.used_as_module(name))
                    && self.imported_names.contains(name)
                    && !self.used_as_module(name)
                    && !is_all_caps_constant(name);
                let skip_builtin =
                    !known_module_def && (TYPING_NAMES.contains(&name) || is_builtin_name(name));
                (!skip_builtin && (known_module_def || known_imported_class || known_imported_fn))
                    .then(|| name.to_owned())
            });
            if let Some(callee) = target {
                self.hir.calls.push(
                    CallSite::new(callee, None, Vec::new(), Some(callable_idx), val.span())
                        .with_function_reference(true),
                );
            }
        } else if kind_id == ks.attribute {
            if self.bound_method_reference(val) {
                return;
            }
            if let (Some(raw_obj), Some(attr)) = two_fields(val, fs.object, fs.attribute) {
                let obj = unwrap_parens(raw_obj);
                let attr_name = self.text(attr).to_owned();
                if is_all_caps_constant(&attr_name) {
                    return;
                }
                let is_class_attr = obj.kind_id() == ks.identifier && {
                    let obj_name = self.text(obj);
                    !self.shadows_module_def(obj_name, obj.start_byte_u32())
                        && (self.module_classes.contains(obj_name)
                            || self.imported_classes.contains(obj_name))
                };
                if is_class_attr || self.is_module_ref_base(obj) {
                    self.register_module_chain_imports(val);
                    let qualifier = self.receiver_text(obj);
                    self.hir.calls.push(
                        CallSite::new(
                            attr_name,
                            Some(qualifier),
                            Vec::new(),
                            Some(callable_idx),
                            val.span(),
                        )
                        .with_function_reference(true),
                    );
                }
            }
        } else {
            // Other expression kinds are not bare value references.
        }
    }

    /// Returns `true` when `obj` is a dotted module path rooted at an imported module.
    fn is_module_ref_base(&self, obj: AstNode<'_>) -> bool {
        let Some(parts) = self.dotted_ident_parts(obj) else {
            return false;
        };
        let Some(&first) = parts.first() else {
            return false;
        };
        if self.local(first).is_some()
            || self
                .scope()
                .is_some_and(|scope| scope.param_types.contains_key(first))
        {
            return false;
        }
        self.imported_module_paths.contains_key(first)
            || self
                .scope()
                .is_some_and(|scope| scope.local_module_aliases.contains_key(first))
            || self.hir.imports.iter().any(|imp| {
                !imp.is_glob
                    && imp.symbol.is_none()
                    && imp
                        .alias
                        .as_deref()
                        .unwrap_or_else(|| imp.path.split('.').next().unwrap_or(&imp.path))
                        == first
            })
    }

    /// Emits a method reference for a bound-method argument (`register(self.on_event)`) naming a
    /// method of the enclosing class.
    fn bound_method_reference(&mut self, arg: AstNode<'_>) -> bool {
        let ks = kinds();
        let fs = fields();
        let (Some(object), Some(attr_node)) = two_fields(arg, fs.object, fs.attribute) else {
            return false;
        };
        let Some(scope) = self.scope() else {
            return false;
        };
        let callable_idx = scope.callable;
        if object.kind_id() != ks.identifier || scope.receiver.as_deref() != Some(self.text(object))
        {
            return false;
        }
        let attr = self.text(attr_node);
        let is_method = self
            .scopes
            .iter()
            .rev()
            .find_map(|outer| outer.class_ctx.as_ref())
            .is_some_and(|ctx| ctx.methods.contains(attr));
        if is_method {
            self.hir.calls.push(
                CallSite::new(
                    attr.to_owned(),
                    Some(self.text(object).to_owned()),
                    Vec::new(),
                    Some(callable_idx),
                    arg.span(),
                )
                .with_function_reference(true),
            );
            true
        } else {
            false
        }
    }

    /// Returns the class name when `expr` names a constructible class (`Foo` or `mod.Foo`).
    fn constructed_class_name(&self, expr: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let target = unwrap_parens(expr);
        if target.kind_id() == ks.identifier {
            let text = self.text(target);
            if self.shadows_module_def(text, target.start_byte_u32()) {
                return None;
            }
            if let Some(qualified) = self.nested_def(text)
                && self.hir.types.iter().any(|decl| decl.name == qualified)
            {
                return Some(qualified);
            }
            let is_known = self.module_classes.contains(text)
                || self.imported_classes.contains(text)
                || is_camel_case(text)
                || is_acronym_class(text);
            (is_known && self.constructible(text)).then(|| text.to_owned())
        } else if target.kind_id() == ks.attribute {
            let text = self.receiver_text(target);
            let last = last_segment(&text);
            (is_camel_case(last) || is_acronym_class(last)).then_some(text)
        } else {
            None
        }
    }

    /// Lowers an assignment inside a function body given its pre-extracted fields.
    fn assignment_parts(
        &mut self,
        node: AstNode<'_>,
        left_opt: Option<AstNode<'_>>,
        type_opt: Option<AstNode<'_>>,
        right_opt: Option<AstNode<'_>>,
    ) {
        let ks = kinds();
        let fs = fields();
        let Some(left) = left_opt else {
            return;
        };
        let right = right_opt.map(|mut rhs| {
            while rhs.kind_id() == ks.assignment {
                let Some(inner) = rhs.child_by_field_id(fs.right) else {
                    break;
                };
                rhs = inner;
            }
            rhs
        });
        let annotation = type_opt.map(|ann| self.text(ann).to_owned());
        let left_kind = left.kind_id();
        if left_kind == ks.identifier {
            let name = self.text(left).to_owned();
            if name != "_" {
                self.local_assignment(name, annotation, right, node.span());
            }
        } else if left_kind == ks.attribute {
            self.attribute_assignment(left, annotation, right);
        } else if left_kind == ks.pattern_list
            || left_kind == ks.tuple_pattern
            || left_kind == ks.list_pattern
        {
            self.bind_pattern(left, right, node.span());
        } else {
            // Other assignment target (e.g. subscript).
        }
    }

    /// Lowers a simple identifier local assignment `name [: T] = right` inside a function body.
    fn local_assignment(
        &mut self,
        name: String,
        annotation: Option<String>,
        right: Option<AstNode<'_>>,
        node_span: Span,
    ) {
        if let Some(rhs) = right {
            self.register_module_chain_imports(rhs);
        }
        if annotation.is_none()
            && let Some(rhs) = right
            && self.try_bind_local_module_chain(&name, rhs)
        {
            return;
        }
        if let Some(scope) = self.scopes.last_mut() {
            drop(scope.local_module_aliases.remove(&name));
            drop(scope.local_symbol_aliases.remove(&name));
        }
        self.record_function_table(&name, right, node_span);
        if annotation.is_none()
            && let Some(rhs) = right
            && let Some(class_name) = self.aliased_class_object(rhs)
        {
            self.bind_class_object_local(name, class_name, node_span);
            return;
        }
        let alternatives = right
            .filter(|_| annotation.is_none())
            .map_or_else(Vec::new, |value| self.function_alternatives(value));
        if !alternatives.is_empty() {
            if let Some(scope) = self.scopes.last_mut()
                && scope.class_objects.remove(&name)
            {
                drop(scope.param_types.remove(&name));
            }
            for source in alternatives {
                self.bind_local(&name, Some(source), node_span);
            }
            return;
        }
        let imported_table = right
            .filter(|_| annotation.is_none())
            .and_then(|rhs| self.imported_table_read(rhs));
        let has_annotation = annotation.is_some();
        let source = annotation.map_or_else(
            || self.classify_opt(right),
            |text| {
                let expanded = self.param_type(&text);
                (!is_dynamic_annotation(&expanded)).then_some(BindingSource::ExplicitType {
                    type_name: expanded,
                })
            },
        );
        if !has_annotation && self.preserves_typed_self_subscript(&name, source.as_ref(), right) {
            return;
        }
        let final_source = self.wrap_self_subscript_alias(&name, has_annotation, source);
        if let Some(scope) = self.scopes.last_mut()
            && scope.class_objects.remove(&name)
        {
            drop(scope.param_types.remove(&name));
        }
        if let (Some(BindingSource::ExplicitType { type_name }), Some(scope)) =
            (final_source.as_ref(), self.scopes.last_mut())
        {
            // `conv = Converter(...)` then `self._converter = conv` types the field.
            drop(scope.param_types.insert(name.clone(), type_name.clone()));
        }
        if !has_annotation && let Some(rhs) = right {
            self.record_unannotated_rhs_meta(&name, rhs, final_source.is_none(), node_span);
        }
        if let Some((table_expr, default_extra)) = imported_table {
            self.emit_local_imported_table_read(&name, &table_expr, default_extra, node_span);
            self.bind_local(&name, final_source, node_span);
            self.mark_local(&name, true);
        } else {
            self.bind_local(&name, final_source, node_span);
        }
    }

    /// Emits `#fn_table_read:` and optional fallback callable bindings for a local variable.
    fn emit_local_imported_table_read(
        &mut self,
        name: &str,
        table_expr: &str,
        default_extra: Option<BindingSource>,
        node_span: Span,
    ) {
        if let Some((scope_callable, scope_span)) =
            self.scope().map(|scope| (scope.callable, scope.span))
        {
            self.hir.bindings.push(Binding::new(
                name.to_owned(),
                BindingSource::FieldAccess {
                    expr: format!("{FN_TABLE_READ_PREFIX}{table_expr}"),
                },
                Some(scope_callable),
                scope_span,
                node_span,
            ));
            if let Some(extra) = default_extra {
                self.hir.bindings.push(
                    Binding::new(
                        name.to_owned(),
                        extra,
                        Some(scope_callable),
                        scope_span,
                        node_span,
                    )
                    .with_possible(Some(PossibleReason::ReassignableBinding)),
                );
            }
        }
    }

    /// Binds a local variable holding a class object (`cls = TargetClass`).
    fn bind_class_object_local(&mut self, name: String, class_name: String, span: Span) {
        self.bind_local(
            &name,
            Some(BindingSource::ExplicitType {
                type_name: class_name.clone(),
            }),
            span,
        );
        if let Some(scope) = self.scopes.last_mut() {
            let _: bool = scope.class_objects.insert(name.clone());
            drop(scope.param_types.insert(name, class_name));
        }
    }

    /// Binds a local module or symbol alias when `rhs` is a multi-hop imported module chain.
    fn try_bind_local_module_chain(&mut self, name: &str, rhs: AstNode<'_>) -> bool {
        let mod_alias_sym = self.dotted_ident_parts(rhs).and_then(|parts| {
            if let [head, tail] = parts.as_slice() {
                let mod_alias = self
                    .scope()
                    .and_then(|scope| scope.local_module_aliases.get(*head))
                    .cloned()?;
                return Some((mod_alias, (*tail).to_owned()));
            }
            None
        });
        if let Some((mod_alias, sym)) = mod_alias_sym {
            if let Some(scope) = self.scopes.last_mut() {
                drop(scope.local_module_aliases.remove(name));
                drop(
                    scope
                        .local_symbol_aliases
                        .insert(name.to_owned(), (mod_alias, sym)),
                );
            }
            return true;
        }
        let chain_binding = self.dotted_ident_parts(rhs).and_then(|parts| {
            let (path, sym, consumed) = self.module_chain_spec(&parts)?;
            let written = parts.get(..consumed)?.join(".");
            if consumed == parts.len() {
                Some((path, sym, None, written))
            } else if consumed.saturating_add(1) == parts.len() {
                let tail = (*parts.get(consumed)?).to_owned();
                Some((path, sym, Some(tail), written))
            } else {
                None
            }
        });
        if let Some((path, sym, tail_sym, written)) = chain_binding {
            let alias = self.ensure_synthetic_module_import(path, sym, &written, rhs.span());
            if let Some(tail) = tail_sym {
                if let Some(scope) = self.scopes.last_mut() {
                    drop(scope.local_module_aliases.remove(name));
                    drop(
                        scope
                            .local_symbol_aliases
                            .insert(name.to_owned(), (alias, tail)),
                    );
                }
            } else if let Some(scope) = self.scopes.last_mut() {
                drop(scope.local_symbol_aliases.remove(name));
                drop(scope.local_module_aliases.insert(name.to_owned(), alias));
            } else {
                // No active scope.
            }
            return true;
        }
        false
    }

    /// Wraps self-referential subscript reassignment (`x = x.map[k]`) in `OrFallback` so
    /// `find_binding_in_scope` excludes the binding from its own RHS evaluation.
    fn wrap_self_subscript_alias(
        &self,
        name: &str,
        has_annotation: bool,
        source: Option<BindingSource>,
    ) -> Option<BindingSource> {
        if !has_annotation
            && let Some(BindingSource::Alias { target }) = source.as_ref()
            && target.starts_with(name)
            && target
                .as_bytes()
                .get(name.len())
                .is_some_and(|&byte| byte == b'.' || byte == b'[')
            && target.contains('[')
        {
            let prev = self
                .scope()
                .and_then(|scope| scope.param_types.get(name).cloned());
            Some(BindingSource::OrFallback {
                declared: prev,
                fallback: Box::new(BindingSource::Alias {
                    target: target.clone(),
                }),
            })
        } else {
            source
        }
    }

    /// Records `isinstance` flags, comprehension element/tuple sources, and single-element
    /// list sources for an unannotated local assignment.
    fn record_unannotated_rhs_meta(
        &mut self,
        name: &str,
        rhs: AstNode<'_>,
        source_is_none: bool,
        node_span: Span,
    ) {
        let mut flag_tests = Vec::new();
        self.isinstance_tests(rhs, &mut flag_tests);
        if !flag_tests.is_empty()
            && let Some(scope) = self.scopes.last_mut()
        {
            drop(scope.isinstance_flags.insert(name.to_owned(), flag_tests));
        }
        if source_is_none {
            self.record_deferred_comp_binding(name, rhs, node_span);
            if let Some(elem_src) = self.comprehension_elem_source(rhs)
                && let Some(scope) = self.scopes.last_mut()
            {
                drop(scope.comp_elem_sources.insert(name.to_owned(), elem_src));
            } else if rhs.kind_id() == kinds().list {
                let items = collect_non_comment_children(rhs);
                if items.len() == 1
                    && let Some(elem) = items.first().copied()
                    && let Some(elem_src) = self.list_elem_binding_source(elem)
                    && let Some(scope) = self.scopes.last_mut()
                {
                    drop(scope.comp_elem_sources.insert(name.to_owned(), elem_src));
                }
            } else {
                // Other untyped RHS.
            }
        }
        if let Some(tuple_srcs) = self.comprehension_tuple_elem_sources(rhs)
            && let Some(scope) = self.scopes.last_mut()
        {
            drop(
                scope
                    .comp_tuple_elem_sources
                    .insert(name.to_owned(), tuple_srcs),
            );
        }
    }

    /// Records a local binding (or a bare local name when `source` is unknown).
    fn bind_local(&mut self, name: &str, source: Option<BindingSource>, span: Span) {
        // A call's result may be a function the called one returns (`is_valid_index =
        // is_valid_index_factory(LL)`), which the core finds through the
        // binding; once the name held some other value (`value = self.default`),
        // a call through it stays dynamic.
        let is_function = match source {
            Some(BindingSource::FunctionValue { target: _ }) => true,
            Some(BindingSource::CallReturn {
                expr: _,
                return_index: _,
            }) => self.local(name).is_none_or(|is_function| is_function),
            _ => false,
        };
        let imported_target = if let Some(BindingSource::FunctionValue { target }) = &source
            && self.imported_names.contains(target)
            && !self.module_defs.contains(target)
        {
            Some(target.clone())
        } else {
            None
        };
        let member_expr = if let Some(BindingSource::FieldAccess { expr }) = &source {
            Some(expr.clone())
        } else {
            None
        };
        let reads_member = member_expr.is_some();
        let member = reads_member
            && self.scope().is_some_and(|scope| {
                scope
                    .member_values
                    .get(name)
                    .copied()
                    .unwrap_or_else(|| !scope.locals.contains_key(name))
            });
        let had_local = self
            .scope()
            .is_some_and(|scope| scope.locals.contains_key(name));
        self.mark_local(name, is_function);
        if let Some(scope) = self.scopes.last_mut() {
            let _: Option<bool> = scope.member_values.insert(name.to_owned(), member);
            if member && let Some(expr) = member_expr {
                let targets = scope.member_targets.entry(name.to_owned()).or_default();
                if !targets.iter().any(|existing| existing == &expr) {
                    targets.push(expr);
                }
            } else {
                drop(scope.member_targets.remove(name));
            }
            let next_alias =
                imported_target.filter(|target| match scope.imported_fn_aliases.get(name) {
                    None => !had_local,
                    Some(Some(prev)) => prev == target,
                    Some(None) => false,
                });
            drop(
                scope
                    .imported_fn_aliases
                    .insert(name.to_owned(), next_alias),
            );
        }
        let Some((callable_idx, scope_span)) =
            self.scope().map(|scope| (scope.callable, scope.span))
        else {
            return;
        };
        if let Some(binding_source) = source {
            self.push_local(
                callable_idx,
                name.to_owned(),
                binding_source,
                scope_span,
                span,
            );
        }
    }

    /// Binds a destructuring assignment target (`a, b = f(...)`): emits key/value element
    /// bindings for `<map>.popitem(...)`, indexed [`BindingSource::CallReturn`] entries for
    /// other calls (except element-yielding builtins like `next(...)`), else marks the pattern
    /// identifiers as untyped.
    fn bind_pattern(&mut self, pattern: AstNode<'_>, right: Option<AstNode<'_>>, span: Span) {
        let ks = kinds();
        // Parallel tuple/list destructuring (`a, b = expr1, expr2` or `a, b = (expr1, expr2)`):
        // bind each target independently from its matching RHS element.
        if let Some(rhs) = right {
            let rhs_kind = rhs.kind_id();
            if rhs_kind == ks.tuple || rhs_kind == ks.expression_list || rhs_kind == ks.list {
                let targets = collect_named_children(pattern);
                let values = collect_named_children(rhs);
                if targets.len() == values.len() {
                    for (target, value) in targets.into_iter().zip(values) {
                        if target.kind_id() == ks.identifier {
                            let name = self.text(target).to_owned();
                            if name != "_" {
                                let source = self.classify_rhs(value);
                                self.bind_local(&name, source, span);
                            }
                        } else {
                            self.mark_pattern(target);
                        }
                    }
                    return;
                }
            }
        }
        let call = right.and_then(unwrap_call_expr);
        let Some(call_node) = call.filter(|node| self.element_of_call(*node).is_none()) else {
            if call.is_none()
                && let Some(rhs_node) = right.map(unwrap_parens)
                && self.bind_indexed_sequence_pattern(pattern, rhs_node, span)
            {
                return;
            }
            self.mark_pattern(pattern);
            return;
        };
        if let Some(base) = self.popitem_receiver(call_node) {
            let targets = collect_named_children(pattern);
            if let [first, second] = targets.as_slice() {
                for (target, suffix) in [(*first, "keys()"), (*second, "values()")] {
                    if target.kind_id() == ks.identifier {
                        let name = self.text(target).to_owned();
                        if name != "_" {
                            self.bind_local(
                                &name,
                                Some(BindingSource::CollectionElem {
                                    collection: format!("{base}.{suffix}"),
                                }),
                                span,
                            );
                        }
                    } else {
                        self.mark_pattern(target);
                    }
                }
                return;
            }
        }
        let expr_text = self.text(call_node).to_owned();
        let mut idx = 0_usize;
        for_each_named_child(pattern, |child| {
            if child.kind_id() == ks.identifier {
                let name = self.text(child).to_owned();
                if name != "_" {
                    // Under PEP 484, an explicitly annotated parameter/local keeps its
                    // declared type across unannotated tuple-unpacking reassignments
                    // (e.g. `ddl, params, opts = self._before_exec(ddl, ...)` returning `Tuple[Any, ...]`).
                    let has_explicit = self.scope().is_some_and(|scope| {
                        scope
                            .param_types
                            .get(&name)
                            .is_some_and(|ty| !is_dynamic_annotation(ty))
                    });
                    if !has_explicit {
                        let return_index = u32::try_from(idx).unwrap_or(u32::MAX);
                        self.bind_local(
                            &name,
                            Some(BindingSource::CallReturn {
                                expr: expr_text.clone(),
                                return_index,
                            }),
                            span,
                        );
                    }
                }
            } else {
                self.mark_pattern(child);
            }
            idx = idx.saturating_add(1);
        });
    }

    /// Binds `a, b = rhs` to `rhs[0]`, `rhs[1]` when `rhs` is a variable, attribute, or
    /// subscript expression.
    fn bind_indexed_sequence_pattern(
        &mut self,
        pattern: AstNode<'_>,
        rhs_node: AstNode<'_>,
        span: Span,
    ) -> bool {
        let ks = kinds();
        let kind_id = rhs_node.kind_id();
        if kind_id != ks.identifier && kind_id != ks.attribute && kind_id != ks.subscript {
            return false;
        }
        let rhs_text = self.receiver_text(rhs_node);
        let children = collect_named_children(pattern);
        let splat_pos = children
            .iter()
            .position(|child| child.kind_id() == ks.list_splat_pattern);
        for (idx, child) in children.into_iter().enumerate() {
            if child.kind_id() == ks.identifier && splat_pos.is_none_or(|sp| idx < sp) {
                let name = self.text(child).to_owned();
                if name != "_" {
                    let has_explicit = self.scope().is_some_and(|scope| {
                        scope
                            .param_types
                            .get(&name)
                            .is_some_and(|ty| !is_dynamic_annotation(ty))
                    });
                    if !has_explicit {
                        self.bind_local(
                            &name,
                            Some(BindingSource::Alias {
                                target: format!("{rhs_text}[{idx}]"),
                            }),
                            span,
                        );
                    }
                }
            } else {
                self.mark_pattern(child);
            }
        }
        true
    }

    /// Returns the receiver expression `<map>` for a `<map>.popitem(...)` call.
    fn popitem_receiver(&self, call: AstNode<'_>) -> Option<String> {
        let fs = fields();
        let func = call.child_by_field_id(fs.function)?;
        if func.kind_id() != kinds().attribute {
            return None;
        }
        let (obj_opt, attr_opt) = two_fields(func, fs.object, fs.attribute);
        if self.text(attr_opt?) != "popitem" {
            return None;
        }
        Some(self.text(obj_opt?).to_owned())
    }

    /// Records a deferred comprehension binding (`xs = [f(...) for ...]`) when the element
    /// expression calls a same-file function or `Class.method` (directly or through a single
    /// bound-method local alias) whose return type may be declared later in the file.
    fn record_deferred_comp_binding(&mut self, name: &str, rhs: AstNode<'_>, span: Span) {
        let ks = kinds();
        let fs = fields();
        let rhs_kind = rhs.kind_id();
        if rhs_kind != ks.list_comprehension
            && rhs_kind != ks.set_comprehension
            && rhs_kind != ks.generator_expression
        {
            return;
        }
        let Some(body) = rhs.child_by_field_id(fs.body).and_then(unwrap_call_expr) else {
            return;
        };
        let Some(func) = body.child_by_field_id(fs.function) else {
            return;
        };
        let Some(scope) = self.scope() else {
            return;
        };
        let func_kind = func.kind_id();
        let (owner, callee) = if func_kind == ks.identifier {
            let ident = self.text(func);
            if let Some(targets) = scope.member_targets.get(ident)
                && let [only] = targets.as_slice()
                && let Some((head, attr)) = only.rsplit_once('.')
                && self.module_classes.contains(head)
            {
                (Some(head.to_owned()), attr.to_owned())
            } else if self.module_defs.contains(ident) && !self.module_classes.contains(ident) {
                (None, ident.to_owned())
            } else {
                return;
            }
        } else if func_kind == ks.attribute {
            let (Some(obj), Some(attr_node)) = two_fields(func, fs.object, fs.attribute) else {
                return;
            };
            if obj.kind_id() != ks.identifier {
                return;
            }
            let head = self.text(obj);
            if !self.module_classes.contains(head) {
                return;
            }
            (Some(head.to_owned()), self.text(attr_node).to_owned())
        } else {
            return;
        };
        self.deferred_comp_bindings.push(DeferredCompBinding {
            callable_idx: scope.callable,
            name: name.to_owned(),
            scope_span: scope.span,
            span,
            owner,
            callee,
        });
    }

    /// Marks every identifier in a destructuring pattern as an untyped local.
    fn mark_pattern(&mut self, pattern: AstNode<'_>) {
        if pattern.kind_id() == kinds().identifier {
            let name = self.text(pattern).to_owned();
            self.mark_local(&name, false);
            return;
        }
        for_each_named_child(pattern, |child| self.mark_pattern(child));
    }

    /// Types `self.attr = ...` as a field of the enclosing class.
    fn attribute_assignment(
        &mut self,
        left: AstNode<'_>,
        annotation: Option<String>,
        right: Option<AstNode<'_>>,
    ) {
        let ks = kinds();
        let fs = fields();
        let Some(scope) = self.scope() else {
            return;
        };
        let (Some(ctx), Some(receiver)) = (scope.class_ctx.as_ref(), scope.receiver.as_deref())
        else {
            return;
        };
        let type_idx = ctx.type_idx;
        let (Some(object), Some(attr_node)) = two_fields(left, fs.object, fs.attribute) else {
            return;
        };
        if object.kind_id() != ks.identifier || self.text(object) != receiver {
            return;
        }
        let attr = self.text(attr_node).to_owned();
        let annotation_absent = annotation.is_none();
        let returned_by = annotation
            .is_none()
            .then(|| {
                let rhs = self.iterated(right?);
                self.receiver_method_call(rhs, receiver)
                    .or_else(|| self.or_receiver_method_call(rhs, receiver, &scope.param_types))
            })
            .flatten();
        // `self.factory = factory` from a `factory: type[T]` parameter holds a class object.
        let class_object = annotation.is_none()
            && right.is_some_and(|rhs| {
                rhs.kind_id() == ks.identifier && scope.class_objects.contains(self.text(rhs))
            });
        let type_text = annotation
            .or_else(|| self.value_type(right?, &scope.param_types))
            .or_else(|| {
                let rhs = self.iterated(right?);
                if rhs.kind_id() == ks.boolean_operator
                    && let (Some(op), Some(lhs), Some(rhs_branch)) =
                        three_fields(rhs, fs.operator, fs.left, fs.right)
                    && self.text(op) == "or"
                    && self.receiver_method_call(rhs_branch, receiver).is_some()
                {
                    self.value_type(lhs, &scope.param_types)
                } else {
                    None
                }
            });
        let value_call = (annotation_absent && type_text.is_none() && !class_object)
            .then(|| self.assigned_value(right?, receiver, &scope.param_types))
            .flatten();
        if class_object {
            let _: bool = self.class_object_fields.insert((type_idx, attr.clone()));
        } else if annotation_absent
            && let Some(rhs) = right
            && let Some(target) = self.aliased_class_object(rhs)
        {
            let key = (type_idx, attr.clone());
            match self.class_values.get(&key) {
                None => {
                    drop(self.class_values.insert(key, Some(target)));
                }
                Some(Some(prev)) if *prev == target => {}
                Some(_) => {
                    drop(self.class_values.insert(key, None));
                }
            }
        } else {
            // Non-class attribute assignment.
        }
        let _: bool = self
            .instance_attrs
            .entry(type_idx)
            .or_default()
            .insert(attr.clone());
        let left_span = left.span();
        if let Some(method) = returned_by {
            self.method_typed_attrs
                .push((type_idx, attr.clone(), method, left_span));
        }
        // `self.x = None` (lazy initialisation) and self-referential copies
        // (`self._uri_reference = url._uri_reference.copy_with(...)`) leave the value alone.
        let preserves_value = right
            .is_some_and(|rhs| rhs.kind_id() == ks.none_kw || self.is_same_attr_update(rhs, &attr));
        if !preserves_value {
            let key = (type_idx, attr.clone());
            let next = match (self.value_attrs.get(&key), value_call) {
                (None, Some(value)) => Some((value, left_span)),
                (Some(Some((prev, prev_span))), Some(value)) if *prev == value => {
                    Some((value, *prev_span))
                }
                _ => None,
            };
            drop(self.value_attrs.insert(key, next));
        }
        if let Some(text) = type_text {
            if annotation_absent {
                self.add_or_widen_field(type_idx, &attr, &text, left_span);
            } else {
                self.declare_field(type_idx, &attr, &text, left_span);
            }
        }
    }

    /// Declares the field `name: annotation`. An annotation wins over whatever unannotated
    /// assignments inferred for the attribute before it.
    fn declare_field(&mut self, type_idx: usize, name: &str, annotation: &str, span: Span) {
        if self.inferred_fields.remove(&(type_idx, name.to_owned()))
            && let Some(decl) = self.hir.types.get_mut(type_idx)
        {
            let nested = format!("{name}[");
            decl.fields.retain(|field| {
                field
                    .name
                    .as_deref()
                    .is_none_or(|known| known != name && !known.starts_with(&nested))
            });
        }
        self.add_field(type_idx, name, annotation, span);
    }

    /// The type unannotated assignments gave the attribute `name` in the nearest base class
    /// of this file that has one (`class Base: repo = NullRepo()`).
    fn inherited_inferred_field(&self, type_idx: usize, name: &str, depth: u8) -> Option<String> {
        if depth > 4 {
            return None;
        }
        let class = &self.hir.types.get(type_idx)?.name;
        let (_, bases) = self
            .class_base_lists
            .iter()
            .find(|(declared, _)| declared == class)?;
        bases.iter().find_map(|base| {
            let base_idx = self
                .hir
                .types
                .iter()
                .position(|decl| decl.name == type_head(base))?;
            if self.inferred_fields.contains(&(base_idx, name.to_owned())) {
                return self
                    .hir
                    .types
                    .get(base_idx)?
                    .fields
                    .iter()
                    .find(|field| field.name.as_deref() == Some(name))
                    .map(|field| field.type_name.clone());
            }
            self.inherited_inferred_field(base_idx, name, depth.saturating_add(1))
        })
    }

    /// Records an unannotated `self.attr = value` of type `text`: the field's type when it
    /// has none yet; otherwise, when only such assignments typed it, a union with what they
    /// gave (`if remote: self.store = S3Store() else: self.store = LocalStore()` types
    /// `store` as `S3Store | LocalStore`), since the attribute may hold any of them. A field an
    /// annotation declares keeps its declared type.
    fn add_or_widen_field(&mut self, type_idx: usize, name: &str, text: &str, span: Span) {
        let key = (type_idx, name.to_owned());
        let Some(decl) = self.hir.types.get_mut(type_idx) else {
            return;
        };
        let Some(existing) = decl
            .fields
            .iter_mut()
            .find(|field| field.name.as_deref() == Some(name))
        else {
            // What a base class of this file gave the attribute is held until this
            // assignment runs, so it stays an alternative.
            let inherited = self.inherited_inferred_field(type_idx, name, 0);
            let added = clean_annotation(text).unwrap_or_else(|| text.trim().to_owned());
            let widened = match inherited {
                Some(base) if !base.split('|').any(|member| member.trim() == added) => {
                    format!("{base} | {added}")
                }
                Some(_) | None => text.to_owned(),
            };
            self.add_field(type_idx, name, &widened, span);
            let _: bool = self.inferred_fields.insert(key);
            return;
        };
        if !self.inferred_fields.contains(&key) {
            return;
        }
        let added = clean_annotation(text).unwrap_or_else(|| text.trim().to_owned());
        if added.is_empty()
            || existing
                .type_name
                .split('|')
                .any(|member| member.trim() == added)
        {
            return;
        }
        existing.type_name = format!("{} | {added}", existing.type_name);
    }

    /// Returns `true` if `rhs` is a method call whose receiver chain reads `.<attr>`
    /// (`url._uri_reference.copy_with(**kwargs)`), updating/copying the same field.
    fn is_same_attr_update(&self, rhs: AstNode<'_>, attr: &str) -> bool {
        let ks = kinds();
        let fs = fields();
        if rhs.kind_id() != ks.call {
            return false;
        }
        // `self.field = copy.deepcopy(self.field)` keeps what the field holds.
        if let Some(copied) = self.copy_of_arg(rhs).map(unwrap_parens)
            && copied.kind_id() == ks.attribute
            && copied
                .child_by_field_id(fs.attribute)
                .is_some_and(|name| self.text(name) == attr)
        {
            return true;
        }
        let Some(func) = rhs.child_by_field_id(fs.function) else {
            return false;
        };
        if func.kind_id() != ks.attribute {
            return false;
        }
        let mut current = func.child_by_field_id(fs.object);
        while let Some(node) = current {
            if node.kind_id() == ks.attribute {
                let (obj_opt, attr_opt) = two_fields(node, fs.object, fs.attribute);
                if attr_opt.is_some_and(|attr_node| self.text(attr_node) == attr) {
                    return true;
                }
                current = obj_opt;
            } else {
                break;
            }
        }
        false
    }

    /// The value an untyped `self.attr = rhs` holds, for the core to type: a file-scope call
    /// (`get_console()`), `p or get_console()`, or a conditional whose branches have known
    /// types (`SystemPager() if pager is None else pager`).
    fn assigned_value(
        &self,
        rhs: AstNode<'_>,
        receiver: &str,
        known: &FxHashMap<String, String>,
    ) -> Option<BindingSource> {
        let ks = kinds();
        let fs = fields();
        let call = |node: AstNode<'_>| {
            let target = unwrap_factory_call(node);
            self.is_file_scope_call(target, receiver)
                .then(|| BindingSource::CallReturn {
                    expr: self.text(target).to_owned(),
                    return_index: 0,
                })
        };
        let kind_id = rhs.kind_id();
        if kind_id == ks.boolean_operator {
            let (op_opt, left_opt, right_opt) = three_fields(rhs, fs.operator, fs.left, fs.right);
            if op_opt.is_some_and(|op| self.text(op) == "or") {
                let fallback = call(right_opt?)?;
                let first = left_opt?;
                return Some(BindingSource::OrFallback {
                    declared: self.value_type(first, known),
                    fallback: Box::new(fallback),
                });
            }
        }
        if kind_id == ks.conditional_expression {
            self.either_arm(rhs, known, &|arm| call(arm))
                .or_else(|| self.typed_conditional_fallback(rhs, known))
        } else if kind_id == ks.parenthesized_expression {
            self.assigned_value(rhs.named_child(0)?, receiver, known)
        } else {
            call(rhs)
        }
    }

    /// Returns an [`BindingSource::OrFallback`] when both arms of a conditional expression
    /// have known types (`SystemPager() if pager is None else pager`).
    fn typed_conditional_fallback(
        &self,
        rhs: AstNode<'_>,
        known: &FxHashMap<String, String>,
    ) -> Option<BindingSource> {
        let (then_branch, else_branch) = conditional_branches(rhs)?;
        let then_ty = self.value_type(then_branch, known)?;
        let else_ty = self.value_type(else_branch, known)?;
        Some(BindingSource::OrFallback {
            declared: Some(then_ty),
            fallback: Box::new(BindingSource::ExplicitType { type_name: else_ty }),
        })
    }

    /// Returns `true` if `rhs` is a call the core can type from the declaring file alone: a
    /// function or `module.function` call whose root names no parameter, local or receiver.
    fn is_file_scope_call(&self, rhs: AstNode<'_>, receiver: &str) -> bool {
        let ks = kinds();
        let fs = fields();
        if rhs.kind_id() != ks.call {
            return false;
        }
        let Some(func) = rhs.child_by_field_id(fs.function) else {
            return false;
        };
        let mut root = func;
        while root.kind_id() == ks.attribute {
            let Some(object) = root.child_by_field_id(fs.object) else {
                return false;
            };
            root = object;
        }
        if root.kind_id() != ks.identifier {
            return false;
        }
        let name = self.text(root);
        name != receiver && !self.shadows_module_def(name, root.start_byte_u32())
    }

    /// Returns the class of a value expression: a `CamelCase(...)` constructor, a typed
    /// parameter or local, or a conditional whose branches agree
    /// (`URL(url) if params is None else URL(url, params=params)`).
    fn value_type(&self, rhs: AstNode<'_>, known: &FxHashMap<String, String>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let kind_id = rhs.kind_id();
        if kind_id == ks.call {
            self.local_class_object_call_type(rhs)
                .or_else(|| self.class_object_call_type(rhs))
                .or_else(|| self.factory_container_type(rhs))
                .or_else(|| self.constructor_type(rhs))
                .or_else(|| self.cast_type(rhs))
                .or_else(|| self.class_receiver_call_type(rhs))
                .or_else(|| {
                    let arg = self.type_of_arg(rhs).or_else(|| self.copy_of_arg(rhs))?;
                    self.value_type(arg, known)
                })
                .or_else(|| {
                    let inner = self.iterated(rhs);
                    (!inner.same_range(rhs))
                        .then(|| self.value_type(inner, known))
                        .flatten()
                })
                .or_else(|| self.same_file_method_call_type(rhs, known))
        } else if kind_id == ks.binary_operator {
            let lhs = self.path_join_base(rhs)?;
            self.value_type(lhs, known)
        } else if kind_id == ks.identifier {
            let text = self.text(rhs);
            known.get(text).cloned().or_else(|| {
                let scope = self.scope()?;
                if scope.receiver.as_deref() == Some(text) {
                    self.scopes
                        .iter()
                        .rev()
                        .find_map(|outer| outer.class_ctx.as_ref())
                        .map(|ctx| ctx.name.clone())
                } else {
                    None
                }
            })
        } else if kind_id == ks.boolean_operator {
            // `highlighter or self.HIGHLIGHTER_CLASS()`: either operand, so both must agree.
            let (op_opt, left_opt, right_opt) = three_fields(rhs, fs.operator, fs.left, fs.right);
            if op_opt.is_none_or(|op| self.text(op) != "or") {
                return None;
            }
            let left_node = left_opt?;
            let right_node = right_opt?;
            if is_empty_or_none(right_node) {
                return self.value_type(left_node, known);
            }
            if is_empty_or_none(left_node) {
                return self.value_type(right_node, known);
            }
            let left = self.value_type(left_node, known)?;
            let right = self.value_type(right_node, known)?;
            (left == right).then_some(left)
        } else if kind_id == ks.parenthesized_expression {
            self.value_type(rhs.named_child(0)?, known)
        } else if kind_id == ks.conditional_expression {
            let (then_branch, else_branch) = conditional_branches(rhs)?;
            // A `None` or empty-container branch adds no receiver or element type.
            match (is_empty_or_none(then_branch), is_empty_or_none(else_branch)) {
                (true, true) => None,
                (true, false) => self.value_type(else_branch, known),
                (false, true) => self.value_type(then_branch, known),
                (false, false) => {
                    let then_type = self.value_type(then_branch, known)?;
                    (self.value_type(else_branch, known)? == then_type).then_some(then_type)
                }
            }
        } else if kind_id == ks.attribute {
            let (obj_opt, attr_opt) = two_fields(rhs, fs.object, fs.attribute);
            let owner_ty = self.value_type(obj_opt?, known)?;
            let owner_head = type_head(&owner_ty);
            let attr_name = self.text(attr_opt?);
            self.hir.types.iter().rev().find_map(|decl| {
                if decl.name != owner_head && last_segment(&decl.name) != last_segment(owner_head) {
                    return None;
                }
                decl.fields.iter().find_map(|field| {
                    (field.name.as_deref() == Some(attr_name)
                        && !is_dynamic_annotation(&field.type_name))
                    .then(|| field.type_name.clone())
                })
            })
        } else {
            None
        }
    }

    /// Returns the return type of a method call `obj.method(...)` when `obj` has a known
    /// same-file class type and `method` is declared on that class (resolving `Self` to `obj`'s
    /// class, e.g. `self.query = query.enable_eagerloads(False)`).
    fn same_file_method_call_type(
        &self,
        call: AstNode<'_>,
        known: &FxHashMap<String, String>,
    ) -> Option<String> {
        let fs = fields();
        let func = unwrap_parens(call.child_by_field_id(fs.function)?);
        if func.kind_id() != kinds().attribute {
            return None;
        }
        let (obj_opt, attr_opt) = two_fields(func, fs.object, fs.attribute);
        let owner_ty = self.value_type(obj_opt?, known)?;
        let owner_head = type_head(&owner_ty);
        let method_name = self.text(attr_opt?);
        self.hir.callables.iter().rev().find_map(|callable| {
            let owner = callable.owner_type.as_deref()?;
            if (owner != owner_head && last_segment(owner) != last_segment(owner_head))
                || last_segment(&callable.name) != method_name
            {
                return None;
            }
            let ret = callable.return_types.first()?;
            if ret.is_empty() || is_dynamic_annotation(ret) {
                return None;
            }
            if is_self_annotation(ret) {
                Some(owner_ty.clone())
            } else {
                Some(ret.clone())
            }
        })
    }

    /// Returns the class name when `rhs` is an unshadowed identifier naming a class declared
    /// in or imported into this file (`_Align = Align`, `_Text = Text`).
    fn aliased_class_object(&self, rhs: AstNode<'_>) -> Option<String> {
        if rhs.kind_id() == kinds().subscript {
            // `IntBox = Box[int]`: the parametrized class is still the class (a local
            // class object is constructed by its bare name).
            return self.parametrized_class(rhs).filter(|class| {
                !crate::is_builtin_type_name(class)
                    && builtin_container(last_segment(class)).is_none()
                    && self.constructible(class)
            });
        }
        if rhs.kind_id() != kinds().identifier {
            return None;
        }
        let target = self.text(rhs);
        if self.shadows_module_def(target, rhs.start_byte_u32()) {
            return None;
        }
        let is_known_class = self.module_classes.contains(target)
            || self.imported_classes.contains(target)
            || (target.chars().next().is_some_and(char::is_uppercase)
                && !is_all_caps_constant(target)
                && self.hir.imports.iter().any(|imp| {
                    imp.alias.as_deref() == Some(target)
                        || (imp.alias.is_none() && imp.symbol.as_deref() == Some(target))
                }));
        (is_known_class && self.constructible(target)).then(|| target.to_owned())
    }

    /// The class `alias(...)` constructs when `alias` is a local class-object binding
    /// (`_Align = Align` or `cls: type[Align]`).
    fn local_class_object_call_type(&self, call: AstNode<'_>) -> Option<String> {
        let func = call.child_by_field_id(fields().function)?;
        if func.kind_id() != kinds().identifier {
            return None;
        }
        let name = self.text(func);
        let scope = self.scope()?;
        if !scope.class_objects.contains(name) {
            return None;
        }
        scope
            .param_types
            .get(name)
            .filter(|ty| self.constructible(ty))
            .cloned()
    }

    /// The class `self.__class__(...)` constructs inside a method of that class.
    fn self_class_call_type(&self, call: AstNode<'_>) -> Option<String> {
        let fs = fields();
        let func = call.child_by_field_id(fs.function)?;
        if func.kind_id() != kinds().attribute {
            return None;
        }
        let (obj_opt, attr_opt) = two_fields(func, fs.object, fs.attribute);
        if self.text(attr_opt?) != "__class__" {
            return None;
        }
        self.receiver_class(obj_opt?).map(|ctx| ctx.name.clone())
    }

    /// The class `cls(...)` constructs in a `@classmethod` of that class.
    fn class_receiver_call_type(&self, call: AstNode<'_>) -> Option<String> {
        let func = call.child_by_field_id(fields().function)?;
        let scope = self.scope()?;
        (func.kind_id() == kinds().identifier && scope.receiver.as_deref() == Some(self.text(func)))
            .then(|| scope.class_receiver.clone())
            .flatten()
    }

    /// The class instantiated by `cls.__new__(cls, ...)`, `object.__new__(cls)`, or
    /// `super().__new__(cls)`: the first positional argument names the constructed class.
    fn dunder_new_call_type(&self, call: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let (func_opt, args_opt) = two_fields(call, fs.function, fs.arguments);
        let func = func_opt?;
        if func.kind_id() != ks.attribute {
            return None;
        }
        let attr = func.child_by_field_id(fs.attribute)?;
        if self.text(attr) != "__new__" {
            return None;
        }
        let args = args_opt?;
        let mut first_arg = None;
        for_each_named_child(args, |child| {
            if first_arg.is_none() && child.kind_id() != ks.comment {
                first_arg = Some(child);
            }
        });
        let arg = first_arg?;
        if arg.kind_id() == ks.attribute {
            let text = self.receiver_text(arg);
            let tail = text.rsplit('.').next().unwrap_or(&text);
            return (is_type_reference(tail) && !is_dynamic_annotation(&text)).then_some(text);
        }
        if arg.kind_id() != ks.identifier {
            return None;
        }
        let name = self.text(arg);
        if let Some(scope) = self.scope() {
            if scope.receiver.as_deref() == Some(name)
                && let Some(class) = &scope.class_receiver
            {
                return Some(class.clone());
            }
            if scope.class_objects.contains(name)
                && let Some(ty) = scope.param_types.get(name)
            {
                return Some(ty.clone());
            }
        }
        self.constructible(name).then(|| name.to_owned())
    }

    /// Returns the value either arm of `a if cond else b` holds, for the core to type: an arm
    /// whose type the file names is the declared one, the other its `source`. A `None` arm is
    /// never called, so the value is the other arm's.
    fn either_arm(
        &self,
        rhs: AstNode<'_>,
        known: &FxHashMap<String, String>,
        source: &dyn Fn(AstNode<'_>) -> Option<BindingSource>,
    ) -> Option<BindingSource> {
        let none_kw = kinds().none_kw;
        let (then_branch, else_branch) = conditional_branches(rhs)?;
        match (
            then_branch.kind_id() == none_kw,
            else_branch.kind_id() == none_kw,
        ) {
            (true, true) => None,
            (true, false) => source(else_branch),
            (false, true) => source(then_branch),
            (false, false) => {
                let (declared, other) = self.value_type(then_branch, known).map_or_else(
                    || (self.value_type(else_branch, known), then_branch),
                    |ty| (Some(ty), else_branch),
                );
                Some(BindingSource::OrFallback {
                    declared,
                    fallback: Box::new(source(other)?),
                })
            }
        }
    }

    /// The class `self.factory()` constructs when the field holds a class object
    /// (`factory: type[T]`).
    fn class_object_call_type(&self, call: AstNode<'_>) -> Option<String> {
        let fs = fields();
        let func = call.child_by_field_id(fs.function)?;
        if func.kind_id() != kinds().attribute {
            return None;
        }
        let (obj_opt, attr_opt) = two_fields(func, fs.object, fs.attribute);
        let ctx = self.receiver_class(obj_opt?)?;
        self.class_object_result(ctx, self.text(attr_opt?))
    }

    /// The class `object.attr` holds when `object` is the enclosing method's receiver and the
    /// class gives `attr` one class object.
    fn receiver_class_object(&self, object: AstNode<'_>, attr: &str) -> Option<String> {
        self.class_object_target(self.receiver_class(object)?, attr)
    }

    /// The enclosing class, when `object` is the enclosing method's receiver.
    fn receiver_class(&self, object: AstNode<'_>) -> Option<&ClassCtx> {
        let scope = self.scope()?;
        if object.kind_id() != kinds().identifier
            || scope.receiver.as_deref() != Some(self.text(object))
        {
            return None;
        }
        self.scopes
            .iter()
            .rev()
            .find_map(|outer| outer.class_ctx.as_deref())
    }

    /// Emits the constructor call `class(...)` (`mod.Class(...)` for a dotted module path,
    /// keeping nested class names like `Outer.Inner` bare).
    fn emit_constructor(&mut self, class: &str, span: Span, arg_count: Option<u32>) {
        let Some(callable_idx) = self.call_owner() else {
            return;
        };
        let is_nested = self.nested_class_names.contains(class)
            || class.split_once('.').is_some_and(|(outer, inner)| {
                self.scopes.iter().rev().any(|scope| {
                    scope
                        .class_ctx
                        .as_ref()
                        .is_some_and(|ctx| ctx.name == outer && ctx.nested_classes.contains(inner))
                })
            });
        let (qualifier, callee) = if is_nested {
            (None, class)
        } else {
            class
                .rsplit_once('.')
                .map_or((None, class), |(head, last)| (Some(head.to_owned()), last))
        };
        let call = CallSite::new(
            callee.to_owned(),
            qualifier,
            Vec::new(),
            Some(callable_idx),
            span,
        );
        self.hir.calls.push(with_arg_count(call, arg_count));
    }

    /// Returns `method` for a `receiver.method(...)` call on the enclosing method's receiver.
    fn receiver_method_call(&self, rhs: AstNode<'_>, receiver: &str) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        if rhs.kind_id() != ks.call {
            return None;
        }
        let func = rhs.child_by_field_id(fs.function)?;
        if func.kind_id() != ks.attribute {
            return None;
        }
        let (obj_opt, attr_opt) = two_fields(func, fs.object, fs.attribute);
        let object = obj_opt?;
        if object.kind_id() != ks.identifier || self.text(object) != receiver {
            return None;
        }
        Some(self.text(attr_opt?).to_owned())
    }

    /// Returns `method` for `lhs or receiver.method(...)` when `lhs` has no known type
    /// (`self.columns = columns or self.get_default_columns()`).
    fn or_receiver_method_call(
        &self,
        rhs: AstNode<'_>,
        receiver: &str,
        known: &FxHashMap<String, String>,
    ) -> Option<String> {
        let fs = fields();
        if rhs.kind_id() != kinds().boolean_operator {
            return None;
        }
        let (op_opt, left_opt, right_opt) = three_fields(rhs, fs.operator, fs.left, fs.right);
        if op_opt.is_none_or(|op| self.text(op) != "or") {
            return None;
        }
        if self.value_type(left_opt?, known).is_some() {
            return None;
        }
        self.receiver_method_call(right_opt?, receiver)
    }

    /// Types each `self.attr = self.method(...)` attribute by the declared return type of the
    /// class's own `method` (`self._transport = self._init_transport(...)` with
    /// `def _init_transport(...) -> BaseTransport`).
    fn type_method_attrs(&mut self) {
        for (type_idx, attr, method, span) in mem::take(&mut self.method_typed_attrs) {
            let Some(owner) = self.hir.types.get(type_idx).map(|decl| decl.name.clone()) else {
                continue;
            };
            let Some(ret) = self
                .hir
                .callables
                .iter()
                .find(|callable| {
                    callable.name == method && callable.owner_type.as_deref() == Some(&owner)
                })
                .and_then(|callable| callable.return_types.first())
                .filter(|ret| !ret.starts_with("func(") && !is_self_annotation(ret))
                .cloned()
            else {
                continue;
            };
            self.add_field(type_idx, &attr, &ret, span);
        }
        // A field no annotation or constructor typed is typed by its one assigned call.
        for ((type_idx, attr), value) in mem::take(&mut self.value_attrs) {
            let (Some((source, span)), Some(decl)) = (value, self.hir.types.get_mut(type_idx))
            else {
                continue;
            };
            if decl
                .fields
                .iter()
                .any(|field| field.name.as_deref() == Some(attr.as_str()))
            {
                continue;
            }
            decl.fields.push(Field::from_value(attr, source, span));
        }
        for deferred in mem::take(&mut self.deferred_comp_bindings) {
            let Some(ret) = self
                .hir
                .callables
                .iter()
                .find(|callable| {
                    callable.name == deferred.callee
                        && callable.owner_type.as_deref() == deferred.owner.as_deref()
                })
                .and_then(|callable| callable.return_types.first())
                .filter(|ret| !is_dynamic_annotation(ret) && !ret.starts_with("func("))
                .and_then(|ret| {
                    if is_self_annotation(ret) {
                        deferred.owner.clone()
                    } else {
                        Some(ret.clone())
                    }
                })
            else {
                continue;
            };
            self.push_local(
                deferred.callable_idx,
                deferred.name,
                BindingSource::ExplicitType {
                    type_name: format!("list[{ret}]"),
                },
                deferred.scope_span,
                deferred.span,
            );
        }
    }

    /// The dotted name `written` names once the file's imports are read through (`dd` ->
    /// `collections.defaultdict` under `from collections import defaultdict as dd`, `c.deque`
    /// -> `collections.deque` under `import collections as c`). `None` when its first segment
    /// is not an imported name, or a definition or local of that name hides the import.
    fn imported_name(&self, written: &str) -> Option<String> {
        let (root, rest) = written
            .split_once('.')
            .map_or((written, None), |(head, tail)| (head, Some(tail)));
        if self.module_defs.contains(root)
            || self.scopes.iter().any(|scope| {
                scope.locals.contains_key(root)
                    || scope.param_types.contains_key(root)
                    || scope.nested.contains_key(root)
            })
        {
            return None;
        }
        let import = self.hir.imports.iter().rev().find(|import| {
            !import.is_glob
                && import
                    .alias
                    .as_deref()
                    .or(import.symbol.as_deref())
                    .unwrap_or(&import.path)
                    == root
        })?;
        let mut name = import.path.clone();
        for part in import.symbol.as_deref().into_iter().chain(rest) {
            name.push('.');
            name.push_str(part);
        }
        Some(name)
    }

    /// The type of the container a factory call builds: a `collections.defaultdict(F)` holds
    /// what `F()` makes, so it is a `dict[Any, F]` when `F` names a class (a builtin, one this
    /// file declares, a `CamelCase` name, or a `lambda` constructing one), and a `dict` of
    /// unknown values otherwise. `None` for any other call.
    fn factory_container_type(&self, call: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let func = call.child_by_field_id(fs.function)?;
        if func.kind_id() != ks.identifier && func.kind_id() != ks.attribute {
            return None;
        }
        if self.imported_name(self.text(func))? != "collections.defaultdict" {
            return None;
        }
        let factory = call
            .child_by_field_id(fs.arguments)
            .and_then(|args| args.named_child(0))
            .map(unwrap_parens);
        let made = factory.and_then(|arg| {
            let kind_id = arg.kind_id();
            if kind_id == ks.lambda {
                let body = unwrap_parens(arg.child_by_field_id(fs.body)?);
                return (body.kind_id() == ks.call)
                    .then(|| {
                        self.factory_container_type(body)
                            .or_else(|| self.constructor_type(body))
                    })
                    .flatten();
            }
            if kind_id != ks.identifier && kind_id != ks.attribute {
                return None;
            }
            let text = self.text(arg);
            let last = last_segment(text);
            let builtin = crate::is_builtin_type_name(text) && self.imported_name(text).is_none();
            (builtin
                || self.module_classes.contains(text)
                || is_camel_case(last)
                || is_acronym_class(last))
            .then(|| text.to_owned())
        });
        Some(format!("dict[Any, {}]", made.as_deref().unwrap_or("Any")))
    }

    /// Returns the class name of a `CamelCase(...)` constructor call.
    fn constructor_type(&self, call: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let func = call.child_by_field_id(fields().function)?;
        let func_kind = func.kind_id();
        if func_kind != ks.identifier && func_kind != ks.attribute {
            return None;
        }
        let text = self.text(func);
        let last = text.rsplit('.').next().unwrap_or(text);
        if !is_camel_case(last) && !is_acronym_class(last) {
            return None;
        }
        if func_kind == ks.identifier && self.nested_def(text).is_some() {
            return self.local_class_call_type(call);
        }
        // An import alias stays as written: the core resolves `HTTPBaseModel` through
        // `import HTTPBase as HTTPBaseModel`, while the bare symbol could name a different
        // class of this file.
        Some(text.to_owned())
    }

    /// Returns the function values a conditional may evaluate to
    /// (`op = cast(Callable, enumerate_reversed if rev else enumerate)`), when one branch is a
    /// workspace function. A branch that is not one becomes an opaque `<closure>`, so the
    /// function branches stay alternatives (possible edges); a `None` branch is never called.
    fn function_alternatives(&self, expr: AstNode<'_>) -> Vec<BindingSource> {
        let ks = kinds();
        let fs = fields();
        let kind_id = expr.kind_id();
        if let Some(entries) = self.table_entries_for_expr(expr)
            && (kind_id == ks.call || kind_id == ks.subscript)
        {
            return entries;
        }
        if kind_id == ks.parenthesized_expression {
            expr.named_child(0)
                .map_or_else(Vec::new, |inner| self.function_alternatives(inner))
        } else if kind_id == ks.call {
            let (func_opt, args_opt) = two_fields(expr, fs.function, fs.arguments);
            let callee = func_opt.map(|node| self.text(node));
            let args = args_opt.map_or_else(Vec::new, collect_named_children);
            match (callee, args.as_slice()) {
                (Some(name), [_, value])
                    if last_segment(name) == "cast" && value.kind_id() != ks.keyword_argument =>
                {
                    self.function_alternatives(*value)
                }
                // `getattr(obj, "name", default)` is the attribute when present (unknown),
                // else the default: a known callable default is only possibly called.
                (Some("getattr"), [_, _, default]) if default.kind_id() != ks.keyword_argument => {
                    self.callable_value(*default)
                        .map_or_else(Vec::new, |source| {
                            vec![
                                source,
                                BindingSource::FunctionValue {
                                    target: "<closure>".to_owned(),
                                },
                            ]
                        })
                }
                _ => Vec::new(),
            }
        } else if kind_id == ks.conditional_expression {
            let Some(branches) = conditional_branches(expr) else {
                return Vec::new();
            };
            let mut found = Vec::new();
            let mut opaque = false;
            for branch in <[AstNode<'_>; 2]>::from(branches) {
                if branch.kind_id() == ks.none_kw {
                    continue;
                }
                let nested = self.function_alternatives(branch);
                if !nested.is_empty() {
                    found.extend(nested);
                } else if let Some(source) = self.bound_method_value(branch) {
                    found.push(source);
                } else if let Some(source @ BindingSource::FunctionValue { target: _ }) =
                    self.classify_rhs(branch)
                {
                    found.push(source);
                } else {
                    opaque = true;
                }
            }
            if opaque && !found.is_empty() {
                found.push(BindingSource::FunctionValue {
                    target: "<closure>".to_owned(),
                });
            }
            found
        } else {
            Vec::new()
        }
    }

    /// Returns a [`BindingSource::FunctionValue`] for `self.method` when `expr` names a
    /// method of the enclosing class on the current receiver.
    fn bound_method_value(&self, expr: AstNode<'_>) -> Option<BindingSource> {
        let fs = fields();
        if expr.kind_id() != kinds().attribute {
            return None;
        }
        let (obj_opt, attr_opt) = two_fields(expr, fs.object, fs.attribute);
        let object = obj_opt?;
        let attr = self.text(attr_opt?);
        let ctx = self.receiver_class(object)?;
        let is_prop = self.hir.callables.iter().any(|callable| {
            callable.owner_type.as_deref() == Some(ctx.name.as_str())
                && callable.name == attr
                && callable.is_property
        });
        (ctx.methods.contains(attr) && !is_prop).then(|| BindingSource::FunctionValue {
            target: format!("{}.{attr}", self.text(object)),
        })
    }

    /// The function a callable value expression runs: a function value (`handler`,
    /// `self.render`), or `T.__call__` of a typed instance (`self.highlighter: Highlighter`).
    fn callable_value(&self, expr: AstNode<'_>) -> Option<BindingSource> {
        let ks = kinds();
        let fs = fields();
        if let Some(source) = self.bound_method_value(expr) {
            return Some(source);
        }
        if let Some(source @ BindingSource::FunctionValue { target: _ }) = self.classify_rhs(expr) {
            return Some(source);
        }
        if expr.kind_id() == ks.attribute
            && let Some((obj_opt, attr_opt)) = Some(two_fields(expr, fs.object, fs.attribute))
            && let (Some(obj), Some(attr)) = (obj_opt, attr_opt)
        {
            let text = self.receiver_text(expr);
            let root = self
                .text(unwrap_parens(obj))
                .split('.')
                .next()
                .unwrap_or("");
            let attr_name = self.text(attr);
            if self.local(root).is_none()
                && !self.module_defs.contains(root)
                && !is_camel_case(attr_name)
                && !is_acronym_class(attr_name)
                && !is_all_caps_constant(attr_name)
                && self
                    .imported_name(&text)
                    .is_some_and(|qual| !is_stdlib_module(qual.split('.').next().unwrap_or("")))
            {
                return Some(BindingSource::FunctionValue { target: text });
            }
        }
        let scope = self.scope()?;
        let kind_id = expr.kind_id();
        let instance = if kind_id == ks.identifier {
            let name = self.text(expr);
            !scope.class_objects.contains(name)
                && scope
                    .param_types
                    .get(name)
                    .is_some_and(|ty| is_instance_type(ty))
        } else if kind_id == ks.attribute {
            let (obj_opt, attr_opt) = two_fields(expr, fs.object, fs.attribute);
            let object = obj_opt?;
            let attr = self.text(attr_opt?);
            object.kind_id() == ks.identifier
                && scope.receiver.as_deref() == Some(self.text(object))
                && self
                    .field_type(attr)
                    .is_some_and(|ty| is_instance_type(&ty))
        } else {
            false
        };
        instance.then(|| BindingSource::FunctionValue {
            target: format!("{}.__call__", self.text(expr)),
        })
    }

    /// Returns the target type of `cast(T, expr)` / `typing.cast(T, expr)` (unwrapping
    /// forward-reference quotes and typing wrappers, skipping `Any` / `object`).
    fn cast_type(&self, call: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let (func_opt, args_opt) = two_fields(call, fs.function, fs.arguments);
        let func = func_opt?;
        let func_kind = func.kind_id();
        if (func_kind != ks.identifier && func_kind != ks.attribute)
            || last_segment(self.text(func)) != "cast"
        {
            return None;
        }
        if func_kind == ks.identifier
            && (self.module_defs.contains("cast") || self.local("cast").is_some())
        {
            return None;
        }
        let args = args_opt.map_or_else(Vec::new, collect_non_comment_children);
        let [typ, _val] = args.as_slice() else {
            return None;
        };
        let typ_kind = typ.kind_id();
        if typ_kind == ks.keyword_argument
            || typ_kind == ks.list_splat
            || typ_kind == ks.dictionary_splat
        {
            return None;
        }
        let raw = self.text(*typ);
        if is_dynamic_annotation(raw) {
            return None;
        }
        let cleaned = clean_annotation(raw)?;
        Some(self.type_aliases.get(&cleaned).cloned().unwrap_or(cleaned))
    }

    /// Returns the single positional argument `x` of a builtin `type(x)` call.
    fn type_of_arg<'tree>(&self, call: AstNode<'tree>) -> Option<AstNode<'tree>> {
        let ks = kinds();
        let fs = fields();
        let (func_opt, args_opt) = two_fields(call, fs.function, fs.arguments);
        let func = func_opt?;
        if func.kind_id() != ks.identifier
            || self.text(func) != "type"
            || self.module_defs.contains("type")
            || self.local("type").is_some()
        {
            return None;
        }
        let args = args_opt.map_or_else(Vec::new, collect_non_comment_children);
        match args.as_slice() {
            [only]
                if {
                    let kind_id = only.kind_id();
                    kind_id != ks.keyword_argument
                        && kind_id != ks.list_splat
                        && kind_id != ks.dictionary_splat
                } =>
            {
                Some(*only)
            }
            _ => None,
        }
    }

    /// Returns the copied argument `x` of `copy.copy(x)`, `copy.deepcopy(x[, memo])`, an
    /// unshadowed `copy(x)` / `deepcopy(x[, memo])`, or a zero-argument `x.copy()` method call.
    fn copy_of_arg<'tree>(&self, call: AstNode<'tree>) -> Option<AstNode<'tree>> {
        let ks = kinds();
        let fs = fields();
        let (func_opt, args_opt) = two_fields(call, fs.function, fs.arguments);
        let func = func_opt?;
        let args = args_opt.map_or_else(Vec::new, collect_non_comment_children);
        let func_kind = func.kind_id();
        if func_kind == ks.attribute {
            let (obj_opt, attr_opt) = two_fields(func, fs.object, fs.attribute);
            let attr = attr_opt.map(|attr_node| self.text(attr_node));
            if args.is_empty() && attr == Some("copy") {
                return obj_opt;
            }
            if matches!(
                attr,
                Some("union" | "intersection" | "difference" | "symmetric_difference")
            ) {
                return obj_opt;
            }
            let is_copy_mod = obj_opt
                .is_some_and(|obj| obj.kind_id() == ks.identifier && self.text(obj) == "copy");
            if !is_copy_mod || !matches!(attr, Some("copy" | "deepcopy")) {
                return None;
            }
        } else if func_kind == ks.identifier {
            let name = self.text(func);
            let is_seq_wrap = matches!(
                name,
                "list" | "tuple" | "set" | "frozenset" | "sorted" | "reversed"
            ) && (args.len() == 1
                || (name == "sorted"
                    && args.get(1..).is_some_and(|rest| {
                        rest.iter().all(|arg| arg.kind_id() == ks.keyword_argument)
                    })));
            if (!matches!(name, "copy" | "deepcopy") && !is_seq_wrap)
                || self.module_defs.contains(name)
                || self.local(name).is_some()
            {
                return None;
            }
        } else {
            return None;
        }
        let first = args.first().copied()?;
        let first_kind = first.kind_id();
        if first_kind == ks.keyword_argument
            || first_kind == ks.list_splat
            || first_kind == ks.dictionary_splat
            || args.len() > 2
        {
            return None;
        }
        Some(first)
    }

    /// Returns `(target, is_ref)` for `weakref.ref(x[, cb])` (`is_ref = true`) or
    /// `weakref.proxy(x[, cb])` (`is_ref = false`), as well as `from weakref import ref/proxy`.
    fn weakref_target<'tree>(&self, call: AstNode<'tree>) -> Option<(AstNode<'tree>, bool)> {
        let ks = kinds();
        let fs = fields();
        let (func_opt, args_opt) = two_fields(call, fs.function, fs.arguments);
        let func = func_opt?;
        let func_kind = func.kind_id();
        let is_ref = if func_kind == ks.attribute {
            let (obj_opt, attr_opt) = two_fields(func, fs.object, fs.attribute);
            let is_weakref_mod = obj_opt
                .is_some_and(|obj| obj.kind_id() == ks.identifier && self.text(obj) == "weakref");
            if !is_weakref_mod {
                return None;
            }
            match self.text(attr_opt?) {
                "ref" => true,
                "proxy" => false,
                _ => return None,
            }
        } else if func_kind == ks.identifier {
            let name = self.text(func);
            if self.module_defs.contains(name) || self.local(name).is_some() {
                return None;
            }
            let imported_sym = self.hir.imports.iter().find_map(|imp| {
                (imp.path == "weakref"
                    && (imp.alias.as_deref() == Some(name)
                        || (imp.alias.is_none() && imp.symbol.as_deref() == Some(name))))
                .then_some(imp.symbol.as_deref())
                .flatten()
            })?;
            match imported_sym {
                "ref" => true,
                "proxy" => false,
                _ => return None,
            }
        } else {
            return None;
        };
        let args = args_opt.map_or_else(Vec::new, collect_non_comment_children);
        let first = args.first().copied()?;
        let first_kind = first.kind_id();
        if first_kind == ks.keyword_argument
            || first_kind == ks.list_splat
            || first_kind == ks.dictionary_splat
            || args.len() > 2
        {
            return None;
        }
        Some((first, is_ref))
    }

    /// Returns the mapping argument of `dict.pop(mapping, key[, default])` or `dict.get(mapping, key[, default])`.
    fn unbound_dict_pop_target<'tree>(&self, call: AstNode<'tree>) -> Option<AstNode<'tree>> {
        let ks = kinds();
        let fs = fields();
        let (func_opt, args_opt) = two_fields(call, fs.function, fs.arguments);
        let func = func_opt?;
        if func.kind_id() != ks.attribute {
            return None;
        }
        let (Some(obj), Some(attr)) = two_fields(func, fs.object, fs.attribute) else {
            return None;
        };
        if obj.kind_id() != ks.identifier
            || self.text(obj) != "dict"
            || !matches!(self.text(attr), "pop" | "get")
            || self.local("dict").is_some()
        {
            return None;
        }
        let args = args_opt.map_or_else(Vec::new, collect_non_comment_children);
        let first = *args.first()?;
        let kind_id = first.kind_id();
        (kind_id != ks.keyword_argument
            && kind_id != ks.list_splat
            && kind_id != ks.dictionary_splat)
            .then_some(first)
    }

    /// Returns the collection argument `xs` of an unshadowed builtin `iter(xs)` call.
    fn iter_arg<'tree>(&self, call: AstNode<'tree>) -> Option<AstNode<'tree>> {
        let ks = kinds();
        let fs = fields();
        let (func_opt, args_opt) = two_fields(call, fs.function, fs.arguments);
        let func = func_opt?;
        if func.kind_id() != ks.identifier
            || self.text(func) != "iter"
            || self.module_defs.contains("iter")
            || self.local("iter").is_some()
        {
            return None;
        }
        let args = args_opt.map_or_else(Vec::new, collect_non_comment_children);
        match args.as_slice() {
            [only]
                if {
                    let kind_id = only.kind_id();
                    kind_id != ks.keyword_argument
                        && kind_id != ks.list_splat
                        && kind_id != ks.dictionary_splat
                } =>
            {
                Some(*only)
            }
            _ => None,
        }
    }

    /// Returns the collection whose element is returned by an unshadowed `next(it[, default])`
    /// or single-iterable `min(xs, ...)` / `max(xs, ...)` call.
    fn element_of_call<'tree>(&self, call: AstNode<'tree>) -> Option<AstNode<'tree>> {
        let ks = kinds();
        let fs = fields();
        let (func_opt, args_opt) = two_fields(call, fs.function, fs.arguments);
        let func = func_opt?;
        if func.kind_id() != ks.identifier {
            return None;
        }
        let name = self.text(func);
        if !matches!(name, "next" | "min" | "max")
            || self.module_defs.contains(name)
            || self.local(name).is_some()
        {
            return None;
        }
        let args = args_opt.map_or_else(Vec::new, collect_non_comment_children);
        if args.iter().any(|arg| {
            let kind_id = arg.kind_id();
            kind_id == ks.list_splat || kind_id == ks.dictionary_splat
        }) {
            return None;
        }
        let positional: Vec<AstNode<'tree>> = args
            .into_iter()
            .filter(|arg| arg.kind_id() != ks.keyword_argument)
            .collect();
        match (name, positional.as_slice()) {
            ("next", [first] | [first, _]) | ("min" | "max", [first]) => {
                Some(self.iterated(*first))
            }
            _ => None,
        }
    }

    /// Returns the leftmost operand of a `/` path-join expression (`a / b / c` -> `a`),
    /// returning `None` if `expr` is not a `/` binary operator or if any right-hand operand
    /// is a numeric literal (plain numeric division).
    fn path_join_base<'tree>(&self, expr: AstNode<'tree>) -> Option<AstNode<'tree>> {
        let ks = kinds();
        let fs = fields();
        if expr.kind_id() != ks.binary_operator {
            return None;
        }
        let mut current = expr;
        loop {
            let kind_id = current.kind_id();
            if kind_id == ks.parenthesized_expression {
                current = current.named_child(0)?;
            } else if kind_id == ks.binary_operator {
                let (op_opt, left_opt, right_opt) =
                    three_fields(current, fs.operator, fs.left, fs.right);
                let is_div = op_opt.is_some_and(|op| self.text(op) == "/");
                if !is_div {
                    return if current.same_range(expr) {
                        None
                    } else {
                        Some(current)
                    };
                }
                let right = right_opt?;
                let right_kind = right.kind_id();
                if right_kind == ks.integer
                    || right_kind == ks.float
                    || right_kind == ks.unary_operator
                {
                    return None;
                }
                current = left_opt?;
            } else {
                return Some(current);
            }
        }
    }

    /// Returns a deduplicated dotless synthetic import alias for `(path, symbol)`: the chain
    /// as `written` in the source with `__` for each `.` (`pkg__sub` for `pkg.sub`), which the
    /// core spells back as the source text when it reports a call through it.
    fn ensure_synthetic_module_import(
        &mut self,
        path: String,
        symbol: Option<String>,
        written: &str,
        span: Span,
    ) -> String {
        let key = (path.clone(), symbol.clone());
        if let Some(existing) = self.synthetic_module_imports.get(&key) {
            return existing.clone();
        }
        let spelled = written.replace('.', "__");
        let taken = |alias: &str| {
            self.synthetic_module_imports
                .values()
                .any(|used| used == alias)
        };
        // A one-name chain is spelled like the name itself, which the file may bind.
        let alias = if taken(&spelled) || !written.contains('.') {
            format!("{spelled}__{}", self.synthetic_module_imports.len())
        } else {
            spelled
        };
        self.hir
            .imports
            .push(Import::new(path, symbol, Some(alias.clone()), false, span));
        drop(self.synthetic_module_imports.insert(key, alias.clone()));
        alias
    }

    /// Collects identifier segments of a pure dotted attribute chain (`a.b.c` -> `["a", "b", "c"]`).
    fn dotted_ident_parts<'src>(&'src self, mut node: AstNode<'_>) -> Option<Vec<&'src str>> {
        let ks = kinds();
        let fs = fields();
        let mut parts = Vec::new();
        loop {
            let kind_id = node.kind_id();
            if kind_id == ks.attribute {
                let (obj, attr) = two_fields(node, fs.object, fs.attribute);
                parts.push(self.text(attr?));
                node = obj?;
            } else if kind_id == ks.identifier {
                parts.push(self.text(node));
                break;
            } else {
                return None;
            }
        }
        if parts.len() < 2 {
            return None;
        }
        parts.reverse();
        Some(parts)
    }

    /// Returns `(import_path, symbol, segments_consumed)` when `parts` begins with a workspace
    /// imported module followed by lowercase submodule/re-export attributes (`pkg.sub` or
    /// `pkg.sub.reexported_mod`).
    fn module_chain_spec(&self, parts: &[&str]) -> Option<(String, Option<String>, usize)> {
        let root = *parts.first()?;
        if root.starts_with('_') && parts.len() == 2 {
            return None;
        }
        if self
            .scope()
            .is_some_and(|scope| scope.locals.contains_key(root))
        {
            return None;
        }
        let mod_path = self.imported_module_paths.get(root)?;
        // `import a.b.c` loads the submodule `a.b.c`: the chain `a.b.c` names that module
        // (whatever `a/b/__init__.py` declares), the longest such imported prefix winning.
        for len in (2..=parts.len()).rev() {
            let tail = parts.get(1..len)?.join(".");
            let full = join_module_path(mod_path, &tail);
            if self
                .hir
                .imports
                .iter()
                .any(|imp| imp.path == full && imp.symbol.is_none() && !imp.is_glob)
            {
                return Some((full, None, len));
            }
        }
        let seg1 = *parts.get(1)?;
        if is_camel_case(seg1) || is_acronym_class(seg1) || seg1.starts_with('_') {
            return None;
        }
        let sub_path = if mod_path.ends_with('.') {
            format!("{mod_path}{seg1}")
        } else {
            format!("{mod_path}.{seg1}")
        };
        if let Some(&seg2) = parts.get(2)
            && !is_camel_case(seg2)
            && !is_acronym_class(seg2)
        {
            return Some((sub_path, Some(seg2.to_owned()), 3));
        }
        // If `mod_path.seg1` is already directly imported in this file (e.g. `import pkg;
        // from pkg.sub import Item`), leave `pkg.sub` intact so the resolver resolves the
        // loaded submodule rather than looking for `sub` as a symbol in `pkg/__init__.py`.
        let sub_prefix = format!("{sub_path}.");
        if self
            .hir
            .imports
            .iter()
            .any(|imp| imp.path == sub_path || imp.path.starts_with(&sub_prefix))
        {
            return None;
        }
        Some((mod_path.clone(), Some(seg1.to_owned()), 2))
    }

    /// Registers synthetic dotless imports for any multi-hop module attribute chain on the
    /// receiver spine of `node` so [`Self::receiver_text`] can rewrite them cleanly.
    fn register_module_chain_imports(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let kind_id = node.kind_id();
        if kind_id == ks.attribute {
            if let Some(parts) = self.dotted_ident_parts(node) {
                if let Some((path, sym, consumed)) = self.module_chain_spec(&parts) {
                    let written = parts.get(..consumed).unwrap_or(&parts).join(".");
                    drop(self.ensure_synthetic_module_import(path, sym, &written, node.span()));
                }
            } else if let Some(obj) = node.child_by_field_id(fs.object) {
                self.register_module_chain_imports(obj);
            } else {
                // Malformed attribute node.
            }
        } else if kind_id == ks.call {
            if let Some(func) = node.child_by_field_id(fs.function) {
                self.register_module_chain_imports(func);
            }
        } else if kind_id == ks.parenthesized_expression
            && let Some(inner) = node.named_child(0)
        {
            self.register_module_chain_imports(inner);
        } else {
            // Other expression kinds cannot host a module chain spine.
        }
    }

    /// Formats a method-call receiver expression, unwrapping parenthesized `/` path-join
    /// chains (`(docs_path / "a.md").read_text()` -> `docs_path`) so the receiver retains its
    /// `Path` type.
    fn receiver_text(&self, node: AstNode<'_>) -> String {
        let ks = kinds();
        let fs = fields();
        let kind_id = node.kind_id();
        if kind_id == ks.identifier {
            let text = self.text(node);
            if let Some(alias) = self
                .scope()
                .and_then(|scope| scope.local_module_aliases.get(text))
            {
                return alias.clone();
            }
            if let Some((mod_alias, sym)) = self
                .scope()
                .and_then(|scope| scope.local_symbol_aliases.get(text))
            {
                return format!("{mod_alias}.{sym}");
            }
            return text.to_owned();
        }
        if kind_id == ks.parenthesized_expression {
            node.named_child(0)
                .and_then(|inner| {
                    let inner_kind = inner.kind_id();
                    if inner_kind == ks.binary_operator {
                        self.path_join_base(inner)
                            .map(|base| self.receiver_text(base))
                    } else if inner_kind == ks.parenthesized_expression
                        || inner_kind == ks.identifier
                        || inner_kind == ks.attribute
                        || inner_kind == ks.subscript
                        || inner_kind == ks.call
                    {
                        Some(self.receiver_text(inner))
                    } else if inner_kind == ks.named_expression {
                        inner
                            .child_by_field_id(fs.name)
                            .filter(|name| name.kind_id() == ks.identifier)
                            .map(|name| self.text(name).to_owned())
                    } else {
                        None
                    }
                })
                .unwrap_or_else(|| self.text(node).to_owned())
        } else if kind_id == ks.binary_operator {
            self.path_join_base(node).map_or_else(
                || self.text(node).to_owned(),
                |base| self.receiver_text(base),
            )
        } else if kind_id == ks.attribute {
            if let Some(rewritten) = self.rewrite_dotted_attr_receiver(node) {
                return rewritten;
            }
            let (obj_opt, attr_opt) = two_fields(node, fs.object, fs.attribute);
            if let (Some(obj), Some(attr)) = (obj_opt, attr_opt) {
                format!(
                    "{}.{}",
                    self.receiver_text_for_attr_obj(obj),
                    self.text(attr)
                )
            } else {
                self.text(node).to_owned()
            }
        } else if kind_id == ks.call {
            let (func_opt, args_opt) = two_fields(node, fs.function, fs.arguments);
            if let (Some(func), Some(args)) = (func_opt, args_opt) {
                if func.kind_id() == ks.attribute {
                    format!("{}{}", self.receiver_text(func), self.text(args))
                } else if func.kind_id() == ks.identifier
                    && let Some(qualified) = self.nested_def(self.text(func))
                {
                    format!("{qualified}{}", self.text(args))
                } else {
                    self.text(node).to_owned()
                }
            } else {
                self.text(node).to_owned()
            }
        } else if kind_id == ks.subscript
            && let Some(td_access) = self.typed_dict_subscript_access(node)
        {
            td_access
        } else {
            self.text(node).to_owned()
        }
    }

    /// Rewrites a dotted attribute chain rooted at a local module/symbol alias or a synthetic
    /// multi-hop module import into a dotless-root receiver string.
    fn rewrite_dotted_attr_receiver(&self, node: AstNode<'_>) -> Option<String> {
        let parts = self.dotted_ident_parts(node)?;
        let (&first, rest) = parts.split_first()?;
        if let Some(mod_alias) = self
            .scope()
            .and_then(|scope| scope.local_module_aliases.get(first))
        {
            return Some(format!("{mod_alias}.{}", rest.join(".")));
        }
        if let Some((mod_alias, sym)) = self
            .scope()
            .and_then(|scope| scope.local_symbol_aliases.get(first))
        {
            return Some(format!("{mod_alias}.{sym}.{}", rest.join(".")));
        }
        if let Some((path, sym, consumed)) = self.module_chain_spec(&parts)
            && let Some(alias) = self.synthetic_module_imports.get(&(path, sym))
        {
            return if consumed == parts.len() {
                Some(alias.clone())
            } else {
                parts
                    .get(consumed..)
                    .map(|tail| format!("{alias}.{}", tail.join(".")))
            };
        }
        None
    }

    /// Rewrites `d["key"]` -> `d.key` when `d` is typed as a same-file `TypedDict`.
    fn typed_dict_subscript_access(&self, subscript: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let val = subscript.child_by_field_id(fs.value)?;
        if val.kind_id() != ks.identifier {
            return None;
        }
        let mut is_slice = false;
        let mut key_node = None;
        for_each_named_child(subscript, |child| {
            if !child.same_range(val) {
                if child.kind_id() == ks.slice {
                    is_slice = true;
                } else if key_node.is_none() {
                    key_node = Some(child);
                } else {
                    // Extra subscript child.
                }
            }
        });
        if is_slice {
            return None;
        }
        let key = key_node.filter(|node| node.kind_id() == ks.string)?;
        let ident = self.text(val);
        let is_typed_dict = self.scope().is_some_and(|scope| {
            scope.unpacked_params.contains(ident)
                || scope
                    .param_types
                    .get(ident)
                    .is_some_and(|ty| self.typed_dict_classes.contains(type_head(ty)))
        }) || self.scope().is_some_and(|scope| {
            self.hir
                .bindings
                .iter()
                .rev()
                .find(|binding| {
                    binding.enclosing_callable == Some(scope.callable) && binding.name == ident
                })
                .is_some_and(|binding| {
                    if let BindingSource::CallReturn {
                        expr,
                        return_index: _,
                    } = &binding.source
                    {
                        let callee = expr
                            .split('(')
                            .next()
                            .unwrap_or(expr)
                            .rsplit('.')
                            .next()
                            .unwrap_or("");
                        self.typed_dict_returning_methods.contains_key(callee)
                    } else {
                        false
                    }
                })
        });
        if !is_typed_dict {
            return None;
        }
        let key_name = unquote(self.text(key));
        (!key_name.is_empty()
            && key_name
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_'))
        .then(|| format!("{}.{key_name}", self.receiver_text(val)))
    }

    /// Formats the object of an attribute access (`obj.attr`), rewriting non-slice subscripts
    /// (`state.manager[key].impl` -> `state.manager#elem.impl`) so the core resolves element
    /// types in the middle of dotted chains while leaving top-level `xs[i].method()` intact.
    /// For a `TypedDict` variable (`d["impl"].run()`), a string-literal key rewrites to `d.impl`.
    fn receiver_text_for_attr_obj(&self, node: AstNode<'_>) -> String {
        let ks = kinds();
        let fs = fields();
        let inner = unwrap_parens(node);
        if inner.kind_id() == ks.subscript {
            let value_opt = inner.child_by_field_id(fs.value);
            let mut is_slice = false;
            let mut key_node = None;
            if let Some(val) = value_opt {
                for_each_named_child(inner, |child| {
                    if !child.same_range(val) {
                        if child.kind_id() == ks.slice {
                            is_slice = true;
                        } else if key_node.is_none() {
                            key_node = Some(child);
                        } else {
                            // Extra subscript child.
                        }
                    }
                });
            }
            if !is_slice && let Some(val) = value_opt {
                if val.kind_id() == ks.identifier
                    && let Some(key) = key_node.filter(|knode| knode.kind_id() == ks.string)
                    && let Some(scope) = self.scope()
                    && let ident = self.text(val)
                    && (scope.unpacked_params.contains(ident)
                        || scope
                            .param_types
                            .get(ident)
                            .is_some_and(|ty| self.typed_dict_classes.contains(type_head(ty))))
                {
                    let key_name = unquote(self.text(key));
                    if !key_name.is_empty()
                        && key_name
                            .bytes()
                            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
                    {
                        return format!("{}.{key_name}", self.receiver_text(val));
                    }
                }
                return format!("{}.#elem", self.receiver_text_for_attr_obj(val));
            }
        }
        self.receiver_text(node)
    }

    /// Classifies `functools.partial(target, ...)` and `partial(Class, ...)()` calls.
    fn classify_partial_call(&self, expr: AstNode<'_>) -> Option<BindingSource> {
        if let Some(target) = self.partial_target(expr) {
            if let Some(source) = self.bound_method_value(target) {
                return Some(source);
            }
            if let Some(source @ BindingSource::FunctionValue { target: _ }) =
                self.classify_rhs(target)
            {
                return Some(source);
            }
            if let Some(cls_name) = self.constructed_class_name(target) {
                return Some(BindingSource::FunctionValue { target: cls_name });
            }
            return self.classify_rhs(target);
        }
        let inner = expr
            .child_by_field_id(fields().function)
            .map(unwrap_parens)
            .and_then(|func| self.partial_target(func))?;
        self.constructed_class_name(inner)
            .map(|cls_name| BindingSource::ExplicitType {
                type_name: cls_name,
            })
    }

    /// Classifies a call expression right-hand side into a [`BindingSource`].
    fn classify_call_rhs(&self, expr: AstNode<'_>) -> Option<BindingSource> {
        let ks = kinds();
        if let Some(class) = expr
            .child_by_field_id(fields().function)
            .map(unwrap_parens)
            .filter(|func| func.kind_id() == ks.subscript)
            .and_then(|func| self.parametrized_class_type(func))
        {
            return Some(BindingSource::ExplicitType { type_name: class });
        }
        if let Some((fixture_name, _)) = self.getfixturevalue_arg(expr) {
            return Some(BindingSource::CallReturn {
                expr: format!("{FIXTURE_MARKER}.{fixture_name}()"),
                return_index: 0,
            });
        }
        if let Some(partial_source) = self.classify_partial_call(expr) {
            return Some(partial_source);
        }
        if let Some((arg, is_ref)) = self.weakref_target(expr) {
            return self.classify_weakref(arg, is_ref);
        }
        if let Some(arg) = self
            .type_of_arg(expr)
            .or_else(|| self.copy_of_arg(expr))
            .or_else(|| self.iter_arg(expr))
        {
            return self
                .classify_rhs(arg)
                .filter(|source| !matches!(source, BindingSource::FunctionValue { target: _ }));
        }
        if let Some(collection) = self.element_of_call(expr) {
            return Some(BindingSource::CollectionElem {
                collection: self.text(collection).to_owned(),
            });
        }
        if let Some(dict_obj) = self.unbound_dict_pop_target(expr) {
            return Some(BindingSource::CollectionElem {
                collection: format!("{}.values()", self.receiver_text(dict_obj)),
            });
        }
        if let Some(callee_fn) = unwrap_factory_call(expr).child_by_field_id(fields().function)
            && callee_fn.kind_id() == ks.attribute
            && let Some(obj) = callee_fn.child_by_field_id(fields().object)
            && self.cast_type(obj).is_some()
        {
            return None;
        }
        Some(
            self.self_class_call_type(expr)
                .or_else(|| self.local_class_object_call_type(expr))
                .or_else(|| self.class_object_call_type(expr))
                .or_else(|| self.factory_container_type(expr))
                .or_else(|| self.constructor_type(expr))
                .or_else(|| self.cast_type(expr))
                .or_else(|| self.class_receiver_call_type(expr))
                .or_else(|| self.dunder_new_call_type(expr))
                .map_or_else(
                    || {
                        let target = unwrap_factory_call(expr);
                        if let Some(callee_fn) = target.child_by_field_id(fields().function)
                            && callee_fn.kind_id() == ks.identifier
                        {
                            let callee_name = self.text(callee_fn);
                            if let Some(callable_idx) = self.scope().map(|scope| scope.callable)
                                && self.local(callee_name).is_some()
                                && self.nested_def(callee_name).is_none()
                                && !self.scope().is_some_and(|scope| {
                                    scope.member_values.get(callee_name) == Some(&true)
                                })
                                && self.is_call_return_local(callable_idx, callee_name)
                            {
                                return BindingSource::Alias {
                                    target: callee_name.to_owned(),
                                };
                            }
                        }
                        BindingSource::CallReturn {
                            expr: self
                                .callable_instance_call_expr(target)
                                .unwrap_or_else(|| self.receiver_text(target)),
                            return_index: 0,
                        }
                    },
                    |type_name| BindingSource::ExplicitType { type_name },
                ),
        )
    }

    /// Classifies an assignment right-hand side into a [`BindingSource`].
    fn classify_rhs(&self, expr: AstNode<'_>) -> Option<BindingSource> {
        let ks = kinds();
        let kind_id = expr.kind_id();
        if kind_id == ks.call {
            self.classify_call_rhs(expr)
        } else if kind_id == ks.list {
            self.homogeneous_list_type(expr)
                .or_else(|| Some(literal_type("list")))
        } else if let Some((_, name)) = [
            (ks.string, "str"),
            (ks.dictionary, "dict"),
            (ks.set, "set"),
            (ks.integer, "int"),
            (ks.float, "float"),
        ]
        .into_iter()
        .find(|&(kind, _)| kind == kind_id)
        {
            // A literal's value is a builtin: its methods are the language's own.
            Some(literal_type(name))
        } else if kind_id == ks.list_comprehension
            || kind_id == ks.set_comprehension
            || kind_id == ks.generator_expression
        {
            self.classify_comprehension(expr)
        } else if kind_id == ks.dictionary_comprehension {
            self.classify_dict_comprehension(expr)
        } else if kind_id == ks.binary_operator {
            self.path_join_base(expr)
                .and_then(|lhs| self.classify_rhs(lhs))
                .filter(|source| !matches!(source, BindingSource::FunctionValue { target: _ }))
                .or_else(|| self.operator_result(expr))
        } else if kind_id == ks.boolean_operator {
            self.classify_or(expr)
        } else if kind_id == ks.await_expr || kind_id == ks.parenthesized_expression {
            self.classify_rhs(expr.named_child(0)?)
        } else if kind_id == ks.subscript {
            self.classify_subscript(expr)
        } else if kind_id == ks.conditional_expression {
            let empty = FxHashMap::default();
            let known = self.scope().map_or(&empty, |scope| &scope.param_types);
            self.value_type(expr, known).map_or_else(
                || self.either_arm(expr, known, &|arm| self.classify_rhs(arm)),
                |type_name| Some(BindingSource::ExplicitType { type_name }),
            )
        } else if kind_id == ks.attribute {
            Some(BindingSource::FieldAccess {
                expr: self.receiver_text(expr),
            })
        } else if kind_id == ks.lambda {
            Some(BindingSource::FunctionValue {
                target: "<closure>".to_owned(),
            })
        } else if kind_id == ks.identifier {
            Some(self.classify_identifier_rhs(expr))
        } else {
            None
        }
    }

    /// Classifies `weakref.ref(arg)` as a callable returning `arg`'s type (`func(...) -> T`)
    /// and `weakref.proxy(arg)` as preserving `arg`'s type directly.
    fn classify_weakref(&self, arg: AstNode<'_>, is_ref: bool) -> Option<BindingSource> {
        if !is_ref {
            return self
                .classify_rhs(arg)
                .filter(|source| !matches!(source, BindingSource::FunctionValue { target: _ }));
        }
        let empty = FxHashMap::default();
        let known = self.scope().map_or(&empty, |scope| &scope.param_types);
        let target_ty = self.value_type(arg, known)?;
        if is_dynamic_annotation(&target_ty) {
            return None;
        }
        Some(BindingSource::ExplicitType {
            type_name: format!("{CALLABLE_TYPE} -> {target_ty}"),
        })
    }

    /// Classifies a comprehension (`[Foo(x) for x in xs]`) as `list[T]` when its element
    /// expression has a known non-dynamic type `T`.
    fn classify_comprehension(&self, expr: AstNode<'_>) -> Option<BindingSource> {
        let body = expr.child_by_field_id(fields().body)?;
        let empty = FxHashMap::default();
        let known = self.scope().map_or(&empty, |scope| &scope.param_types);
        let elem_ty = self.value_type(body, known)?;
        if is_dynamic_annotation(&elem_ty) {
            return None;
        }
        Some(BindingSource::ExplicitType {
            type_name: format!("list[{elem_ty}]"),
        })
    }

    /// Classifies a dictionary comprehension (`{k: Foo(x) for ...}`) as `dict[Any, T]` when its
    /// value expression has a known non-dynamic type `T`.
    fn classify_dict_comprehension(&self, expr: AstNode<'_>) -> Option<BindingSource> {
        let fs = fields();
        let pair = expr.child_by_field_id(fs.body)?;
        let value = pair.child_by_field_id(fs.value)?;
        let empty = FxHashMap::default();
        let known = self.scope().map_or(&empty, |scope| &scope.param_types);
        let val_ty = self.value_type(value, known)?;
        if is_dynamic_annotation(&val_ty) {
            return None;
        }
        Some(BindingSource::ExplicitType {
            type_name: format!("dict[Any, {val_ty}]"),
        })
    }

    /// Classifies `xs[i]` (or a slice `xs[a:b]`). Attributes (`self._tasks[id]`) and typed
    /// mappings (`convertors[key]`, module-level `_task_states[task]`) keep the full subscript
    /// so the core's `indexed_type_text` handles both sequences and mappings; untyped locals
    /// use `CollectionElem`.
    fn classify_subscript(&self, expr: AstNode<'_>) -> Option<BindingSource> {
        let ks = kinds();
        let value = expr.child_by_field_id(fields().value)?;
        let mut index_opt = None;
        let mut too_many = false;
        for_each_named_child(expr, |child| {
            if !child.same_range(value) {
                if index_opt.is_none() {
                    index_opt = Some(child);
                } else {
                    too_many = true;
                }
            }
        });
        if too_many {
            return None;
        }
        let index = index_opt?;
        if index.kind_id() == ks.slice {
            return Some(BindingSource::Alias {
                target: self.text(value).to_owned(),
            });
        }
        let is_mapping = |ty: &str| {
            let head = split_generic(ty).map_or(ty, |(name, _)| name);
            matches!(
                last_segment(head),
                "dict"
                    | "Dict"
                    | "Mapping"
                    | "MutableMapping"
                    | "defaultdict"
                    | "DefaultDict"
                    | "OrderedDict"
                    | "WeakKeyDictionary"
                    | "WeakValueDictionary"
                    | "ChainMap"
                    | "immutabledict"
            )
        };
        let value_kind = value.kind_id();
        if value_kind == ks.identifier
            && let Some(comp_src) = self.comp_elem_source_for(self.text(value))
        {
            return Some(comp_src);
        }
        let use_indexed = value_kind == ks.attribute
            || (value_kind == ks.identifier && {
                let ident = self.text(value);
                let local_mapping = self.scope().is_some_and(|scope| {
                    scope
                        .param_types
                        .get(ident)
                        .is_some_and(|ty| is_mapping(ty))
                        || (!scope.param_types.contains_key(ident)
                            && self.has_typed_local_binding(scope.callable, ident))
                });
                let module_mapping = !self.shadows_module_def(ident, value.start_byte_u32())
                    && (self
                        .module_types
                        .get(ident)
                        .is_some_and(|ty| is_mapping(ty))
                        || self.imported_names.contains(ident));
                local_mapping || module_mapping
            });
        if use_indexed {
            Some(BindingSource::Alias {
                target: self.text(expr).to_owned(),
            })
        } else {
            Some(BindingSource::CollectionElem {
                collection: self.text(value).to_owned(),
            })
        }
    }

    /// Returns `"<callee>.__call__()"` when `call` invokes a typed instance (`highlighter(...)`
    /// or `self.highlighter(...)`), so the core resolves its return type through `__call__`.
    fn callable_instance_call_expr(&self, call: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let func = call.child_by_field_id(fs.function)?;
        let scope = self.scope()?;
        let func_kind = func.kind_id();
        let is_instance = if func_kind == ks.identifier {
            let name = self.text(func);
            (scope.receiver.as_deref() == Some(name) && scope.class_receiver.is_none())
                || (!scope.class_objects.contains(name)
                    && scope
                        .param_types
                        .get(name)
                        .cloned()
                        .or_else(|| self.narrowed_local_type(name, func.span()))
                        .is_some_and(|ty| is_instance_type(&ty)))
        } else if func_kind == ks.attribute {
            let (obj_opt, attr_opt) = two_fields(func, fs.object, fs.attribute);
            let object = obj_opt?;
            let attr = self.text(attr_opt?);
            object.kind_id() == ks.identifier
                && scope.receiver.as_deref() == Some(self.text(object))
                && self
                    .field_type(attr)
                    .is_some_and(|ty| is_instance_type(&ty))
        } else {
            false
        };
        is_instance.then(|| format!("{}.__call__()", self.text(func)))
    }

    /// Returns a [`BindingSource`] describing an element appended to or placed into an untyped
    /// local list (`xs = [elem]`, `xs.append(elem)`).
    fn list_elem_binding_source(&self, elem: AstNode<'_>) -> Option<BindingSource> {
        let ks = kinds();
        let scope = self.scope()?;
        if elem.kind_id() == ks.identifier {
            let ident = self.text(elem);
            if let Some(ty) = scope.param_types.get(ident)
                && !is_dynamic_annotation(ty)
            {
                return Some(BindingSource::ExplicitType {
                    type_name: ty.clone(),
                });
            }
            return self
                .hir
                .bindings
                .iter()
                .rev()
                .find(|binding| {
                    binding.enclosing_callable == Some(scope.callable) && binding.name == ident
                })
                .filter(|binding| is_propagatable_elem_source(&binding.source))
                .map(|binding| binding.source.clone());
        }
        self.classify_rhs(elem).filter(is_propagatable_elem_source)
    }

    /// Returns `list[T]` when every element of a non-empty list literal shares one known
    /// type `T` (`lines = [_Line(node=self, is_root=True)]`).
    fn homogeneous_list_type(&self, list: AstNode<'_>) -> Option<BindingSource> {
        let comment_kind = kinds().comment;
        let empty = FxHashMap::default();
        let known = self.scope().map_or(&empty, |scope| &scope.param_types);
        let mut elem_type: Option<String> = None;
        let mut failed = false;
        for_each_named_child(list, |child| {
            if failed || child.kind_id() == comment_kind {
                return;
            }
            let Some(ty) = self.value_type(child, known) else {
                failed = true;
                return;
            };
            if is_dynamic_annotation(&ty) {
                failed = true;
                return;
            }
            match &elem_type {
                None => elem_type = Some(ty),
                Some(prev) if *prev == ty => {}
                Some(_) => failed = true,
            }
        });
        if failed {
            return None;
        }
        elem_type.map(|ty| BindingSource::ExplicitType {
            type_name: format!("list[{ty}]"),
        })
    }

    /// Classifies an identifier right-hand side: a nested def, an unshadowed module or
    /// imported function (`_cell_len = cell_len`), or an alias to another binding.
    fn classify_identifier_rhs(&self, expr: AstNode<'_>) -> BindingSource {
        let name = self.text(expr);
        self.nested_def(name).map_or_else(
            || {
                let unshadowed = !self.shadows_module_def(name, expr.start_byte_u32());
                let is_module_fn = unshadowed
                    && self.module_defs.contains(name)
                    && !self.module_classes.contains(name)
                    && !is_camel_case(name);
                let is_imported_fn = unshadowed
                    && self.imported_names.contains(name)
                    && !self.imported_classes.contains(name)
                    && !is_camel_case(name)
                    && !is_acronym_class(name)
                    && !is_all_caps_constant(name)
                    && !self.used_as_module(name);
                if is_module_fn || is_imported_fn {
                    BindingSource::FunctionValue {
                        target: name.to_owned(),
                    }
                } else {
                    BindingSource::Alias {
                        target: name.to_owned(),
                    }
                }
            },
            |target| BindingSource::FunctionValue { target },
        )
    }

    /// Classifies an `a or b` boolean expression (`_options = options or self.options`) into
    /// an [`BindingSource::ExplicitType`] or [`BindingSource::OrFallback`].
    fn classify_or(&self, expr: AstNode<'_>) -> Option<BindingSource> {
        let fs = fields();
        let (op_opt, left_opt, right_opt) = three_fields(expr, fs.operator, fs.left, fs.right);
        if op_opt.is_none_or(|op| self.text(op) != "or") {
            return None;
        }
        let left = left_opt?;
        let right = right_opt?;
        let empty = FxHashMap::default();
        let known = self.scope().map_or(&empty, |scope| &scope.param_types);
        if let Some(type_name) = self.value_type(expr, known) {
            return Some(BindingSource::ExplicitType { type_name });
        }
        if is_empty_or_none(right) {
            return self.classify_rhs(left);
        }
        if is_empty_or_none(left) {
            return self.classify_rhs(right);
        }
        let (declared, other) = self.value_type(left, known).map_or_else(
            || (self.value_type(right, known), left),
            |ty| (Some(ty), right),
        );
        let fallback = self.classify_rhs(other)?;
        if matches!(fallback, BindingSource::FunctionValue { target: _ }) {
            return None;
        }
        Some(BindingSource::OrFallback {
            declared,
            fallback: Box::new(fallback),
        })
    }

    /// Binds `for x in xs` (and comprehension) targets. A comprehension's targets are declared
    /// from the comprehension's start: `[p.f() for p in ps]` reads `p` before its `for`.
    fn for_binding(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let (Some(left), Some(right)) = two_fields(node, fs.left, fs.right) else {
            return;
        };
        let mut span = node.span();
        if node.kind_id() == ks.for_in_clause
            && let Some((start_line, start_byte)) = self.comprehension_start
        {
            span = Span::new(start_line, span.end_line, start_byte, span.end_byte);
        }
        if left.kind_id() != ks.identifier {
            self.mark_pattern(left);
            self.pair_bindings(left, right, span);
            return;
        }
        let name = self.text(left).to_owned();
        if name == "_" {
            return;
        }
        let iter_node = self.iterated(right);
        self.register_module_chain_imports(iter_node);
        let synthetic = self
            .synthetic_receiver_type(iter_node)
            .map(|ty| (ty, String::new()))
            .or_else(|| self.synthetic_chain_receiver_type(iter_node));
        if let Some((root_ty, suffix)) = synthetic
            && let Some(callable_idx) = self.scope().map(|scope| scope.callable)
        {
            let slot = format!("__cast_iter_{}", iter_node.start_byte());
            self.hir.bindings.push(Binding::new(
                slot.clone(),
                BindingSource::ExplicitType { type_name: root_ty },
                Some(callable_idx),
                span,
                iter_node.span(),
            ));
            self.bind_local(
                &name,
                Some(BindingSource::CollectionElem {
                    collection: format!("{slot}{suffix}"),
                }),
                span,
            );
            return;
        }
        let collection = self.receiver_text(iter_node);
        let element = self
            .scope()
            .and_then(|scope| scope.param_types.get(&collection))
            .and_then(|ty| element_type(ty))
            .or_else(|| self.dict_get_iter_element(iter_node))
            .or_else(|| self.callable_iter_element(iter_node));
        let source = element.map_or_else(
            || {
                self.comp_elem_source_for(&collection)
                    .unwrap_or(BindingSource::CollectionElem { collection })
            },
            |type_name| BindingSource::ExplicitType { type_name },
        );
        self.bind_local(&name, Some(source), span);
    }

    /// Returns the element type `T` when iterating `d.get(k, ())` (or a generator expression
    /// `mm for ... for mm in d[k]`) where `d` is a typed mapping whose value type is a
    /// collection of `T` (e.g. `Dict[K, Set[T]]`).
    fn dict_get_iter_element(&self, iter_node: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let kind_id = iter_node.kind_id();
        if kind_id == ks.call {
            let (Some(func), Some(args)) = two_fields(iter_node, fs.function, fs.arguments) else {
                return None;
            };
            if func.kind_id() != ks.attribute {
                return None;
            }
            let (Some(obj), Some(attr)) = two_fields(func, fs.object, fs.attribute) else {
                return None;
            };
            if self.text(attr) != "get" || collect_named_children(args).is_empty() {
                return None;
            }
            let map_ty = self.local_or_self_field_type(obj)?;
            let val_ty = mapping_value_type(&map_ty)?;
            return element_type(&val_ty);
        }
        if kind_id == ks.generator_expression
            || kind_id == ks.list_comprehension
            || kind_id == ks.set_comprehension
        {
            let body = iter_node.child_by_field_id(fs.body)?;
            if body.kind_id() == ks.identifier {
                let body_name = self.text(body);
                let mut found = None;
                for_each_named_child(iter_node, |child| {
                    if found.is_none()
                        && child.kind_id() == ks.for_in_clause
                        && let (Some(left), Some(right)) = two_fields(child, fs.left, fs.right)
                        && left.kind_id() == ks.identifier
                        && self.text(left) == body_name
                    {
                        let inner = unwrap_parens(right);
                        if inner.kind_id() == ks.subscript
                            && let Some(val) = inner.child_by_field_id(fs.value)
                            && let Some(map_ty) = self.local_or_self_field_type(val)
                            && let Some(val_ty) = mapping_value_type(&map_ty)
                        {
                            found = element_type(&val_ty);
                        }
                    }
                });
                return found;
            }
        }
        None
    }

    /// Returns the declared type of a local variable or `self.field` expression (also
    /// following a 1-hop `pi = self._proxy_index` field-access local).
    fn local_or_self_field_type(&self, expr: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let node = unwrap_parens(expr);
        if node.kind_id() == ks.attribute {
            let (Some(obj), Some(attr)) = two_fields(node, fs.object, fs.attribute) else {
                return None;
            };
            if obj.kind_id() == ks.identifier
                && self
                    .scope()
                    .is_some_and(|scope| scope.receiver.as_deref() == Some(self.text(obj)))
            {
                return self.field_type(self.text(attr));
            }
            return None;
        }
        if node.kind_id() == ks.identifier {
            let name = self.text(node);
            if let Some(ty) = self
                .scope()
                .and_then(|scope| scope.param_types.get(name).cloned())
            {
                return Some(ty);
            }
            if let Some(callable_idx) = self.scope().map(|scope| scope.callable)
                && let Some(BindingSource::FieldAccess { expr: field_expr }) = self
                    .hir
                    .bindings
                    .iter()
                    .rev()
                    .find(|binding| {
                        binding.enclosing_callable == Some(callable_idx) && binding.name == name
                    })
                    .map(|binding| &binding.source)
                && let Some((recv, attr)) = field_expr.split_once('.')
                && !attr.contains('.')
                && self
                    .scope()
                    .is_some_and(|scope| scope.receiver.as_deref() == Some(recv))
            {
                return self.field_type(attr);
            }
        }
        None
    }

    /// Returns the element type `T` when iterating `self.fn_field(...)` or `fn_local(...)`
    /// whose declared type is `Callable[..., Iterable[T]]` (normalized to `func(...) -> R`).
    fn callable_iter_element(&self, iter_node: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        if iter_node.kind_id() != ks.call {
            return None;
        }
        let func = iter_node.child_by_field_id(fs.function)?;
        let func_kind = func.kind_id();
        let fn_ty = if func_kind == ks.identifier {
            self.scope()?.param_types.get(self.text(func)).cloned()?
        } else if func_kind == ks.attribute {
            let (obj_opt, attr_opt) = two_fields(func, fs.object, fs.attribute);
            let object = obj_opt?;
            let attr = self.text(attr_opt?);
            if object.kind_id() == ks.identifier
                && self.scope()?.receiver.as_deref() == Some(self.text(object))
            {
                self.field_type(attr)?
            } else {
                return None;
            }
        } else {
            return None;
        };
        if !fn_ty.starts_with("func(") {
            return None;
        }
        let (_, ret) = fn_ty.split_once("->")?;
        element_type(ret.trim())
    }

    /// Returns the recorded element/value [`BindingSource`] for a comprehension-bound local
    /// (`xs`, or `m.values()` for a dict comprehension `m`).
    fn comp_elem_source_for(&self, collection: &str) -> Option<BindingSource> {
        let base = collection.strip_suffix(".values()").unwrap_or(collection);
        self.scopes
            .iter()
            .rev()
            .find_map(|scope| scope.comp_elem_sources.get(base))
            .cloned()
    }

    /// Extracts an element/value [`BindingSource`] from a comprehension whose body calls a
    /// method/function or passes through a loop variable from another tracked comprehension.
    fn comprehension_elem_source(&self, expr: AstNode<'_>) -> Option<BindingSource> {
        let ks = kinds();
        let fs = fields();
        let kind_id = expr.kind_id();
        let val = if kind_id == ks.list_comprehension
            || kind_id == ks.set_comprehension
            || kind_id == ks.generator_expression
        {
            expr.child_by_field_id(fs.body)?
        } else if kind_id == ks.dictionary_comprehension {
            let pair = expr.child_by_field_id(fs.body)?;
            pair.child_by_field_id(fs.value)?
        } else {
            return None;
        };
        if val.kind_id() == ks.identifier {
            let val_name = self.text(val);
            let mut inherited = None;
            for_each_named_child(expr, |child| {
                if inherited.is_none()
                    && child.kind_id() == ks.for_in_clause
                    && let (Some(left), Some(right)) = two_fields(child, fs.left, fs.right)
                {
                    if left.kind_id() == ks.identifier && self.text(left) == val_name {
                        let iter_text = self.text(self.iterated(right));
                        inherited = self.comp_elem_source_for(iter_text);
                    } else {
                        inherited = self.comp_clause_var_source(left, right, val_name);
                    }
                }
            });
            return inherited;
        }
        let src = self.classify_rhs(val)?;
        matches!(
            src,
            BindingSource::CallReturn {
                expr: _,
                return_index: _,
            } | BindingSource::FieldAccess { expr: _ }
                | BindingSource::ExplicitType { type_name: _ }
                | BindingSource::CollectionElem { collection: _ }
        )
        .then_some(src)
    }

    /// Resolves the [`BindingSource`] of loop variable `target_name` bound by a multi-target
    /// `for_in_clause` (`for k, v in d.items()` or `for a, b in tuple_comp`).
    fn comp_clause_var_source(
        &self,
        left: AstNode<'_>,
        right: AstNode<'_>,
        target_name: &str,
    ) -> Option<BindingSource> {
        let ks = kinds();
        let fs = fields();
        let names = collect_named_children(left);
        let pos = names
            .iter()
            .position(|n| n.kind_id() == ks.identifier && self.text(*n) == target_name)?;
        let iter_node = self.iterated(right);
        if iter_node.kind_id() == ks.identifier {
            let iter_name = self.text(iter_node);
            if let Some(slot_src) = self.scopes.iter().rev().find_map(|scope| {
                scope
                    .comp_tuple_elem_sources
                    .get(iter_name)
                    .and_then(|slots| slots.get(pos))
                    .and_then(Clone::clone)
            }) {
                return Some(slot_src);
            }
        }
        if names.len() == 2
            && iter_node.kind_id() == ks.call
            && let (Some(func), Some(args)) = two_fields(iter_node, fs.function, fs.arguments)
            && func.kind_id() == ks.attribute
            && collect_named_children(args).is_empty()
            && let (Some(obj), Some(attr)) = two_fields(func, fs.object, fs.attribute)
            && self.text(attr) == "items"
        {
            let base = self.receiver_text(obj);
            let suffix = if pos == 0 { "keys()" } else { "values()" };
            return Some(BindingSource::CollectionElem {
                collection: format!("{base}.{suffix}"),
            });
        }
        None
    }

    /// Extracts per-slot [`BindingSource`]s from a tuple-valued comprehension
    /// (`[(k, d[k], v) for k, v in m.items()]`).
    fn comprehension_tuple_elem_sources(
        &self,
        expr: AstNode<'_>,
    ) -> Option<Vec<Option<BindingSource>>> {
        let ks = kinds();
        let fs = fields();
        // `pairs = list(mapping.items())` / `tuple(mapping.items())` / `sorted(mapping.items())`
        let unwrapped = self.iterated(expr);
        if unwrapped.kind_id() == ks.call
            && let (Some(func), Some(args)) = two_fields(unwrapped, fs.function, fs.arguments)
            && func.kind_id() == ks.attribute
            && collect_non_comment_children(args).is_empty()
            && let (Some(obj), Some(attr_node)) = two_fields(func, fs.object, fs.attribute)
            && self.text(attr_node) == "items"
        {
            let base = self.receiver_text(obj);
            return Some(vec![
                Some(BindingSource::CollectionElem {
                    collection: base.clone(),
                }),
                Some(BindingSource::CollectionElem {
                    collection: format!("{base}.values()"),
                }),
            ]);
        }
        let kind_id = expr.kind_id();
        if kind_id != ks.list_comprehension
            && kind_id != ks.set_comprehension
            && kind_id != ks.generator_expression
        {
            return None;
        }
        let body = unwrap_parens(expr.child_by_field_id(fs.body)?);
        if body.kind_id() != ks.tuple {
            return None;
        }
        let mut clauses = Vec::new();
        for_each_named_child(expr, |child| {
            if child.kind_id() == ks.for_in_clause
                && let (Some(left), Some(right)) = two_fields(child, fs.left, fs.right)
            {
                clauses.push((left, right));
            }
        });
        let elems = collect_named_children(body);
        if elems.len() < 2 {
            return None;
        }
        let mut out = Vec::with_capacity(elems.len());
        let mut any_known = false;
        for elem in elems {
            let src = if elem.kind_id() == ks.identifier {
                let ident = self.text(elem);
                clauses
                    .iter()
                    .find_map(|&(left, right)| self.comp_clause_var_source(left, right, ident))
            } else {
                self.classify_rhs(elem).filter(|src| {
                    is_propagatable_elem_source(src)
                        || matches!(src, BindingSource::Alias { target } if target.contains('['))
                })
            };
            any_known |= src.is_some();
            out.push(src);
        }
        any_known.then_some(out)
    }

    /// Returns the collection whose elements an iterated expression yields: `list(xs)`,
    /// `sorted(xs)`, `reversed(xs)`, `tuple(xs)`, `set(xs)`, `iter(xs)` (unshadowed builtins
    /// called with one positional argument), parenthesized expressions, and `xs or []` /
    /// `xs or ()` / `xs or {}` / `xs or None` yield `xs`'s elements.
    fn iterated<'tree>(&self, expr: AstNode<'tree>) -> AstNode<'tree> {
        let ks = kinds();
        let fs = fields();
        let kind_id = expr.kind_id();
        if kind_id == ks.parenthesized_expression {
            expr.named_child(0)
                .map_or(expr, |inner| self.iterated(inner))
        } else if kind_id == ks.boolean_operator {
            let (op_opt, left_opt, right_opt) = three_fields(expr, fs.operator, fs.left, fs.right);
            if op_opt.is_some_and(|op| self.text(op) == "or")
                && let (Some(left), Some(right)) = (left_opt, right_opt)
            {
                if is_empty_or_none(right) {
                    return self.iterated(left);
                }
                if is_empty_or_none(left) {
                    return self.iterated(right);
                }
            }
            expr
        } else if kind_id == ks.call {
            let (Some(func), Some(args)) = two_fields(expr, fs.function, fs.arguments) else {
                return expr;
            };
            let arg_nodes = collect_named_children(args);
            let func_kind = func.kind_id();
            if func_kind == ks.attribute {
                let (obj_opt, attr_opt) = two_fields(func, fs.object, fs.attribute);
                let attr_name = attr_opt.map(|n| self.text(n));
                if let Some(object) = obj_opt
                    && matches!(
                        attr_name,
                        Some(
                            "copy"
                                | "union"
                                | "intersection"
                                | "difference"
                                | "symmetric_difference"
                        )
                    )
                {
                    return self.iterated(object);
                }
                return expr;
            }
            if func_kind == ks.identifier
                && let Some(first) = arg_nodes.first()
            {
                let name = self.text(func);
                let first_kind = first.kind_id();
                let rest_are_kwargs = arg_nodes.get(1..).is_some_and(|rest| {
                    rest.iter().all(|arg| arg.kind_id() == ks.keyword_argument)
                });
                let single_or_sorted =
                    arg_nodes.len() == 1 || (name == "sorted" && rest_are_kwargs);
                if single_or_sorted
                    && matches!(
                        name,
                        "list" | "sorted" | "reversed" | "tuple" | "set" | "frozenset" | "iter"
                    )
                    && first_kind != ks.keyword_argument
                    && first_kind != ks.list_splat
                    && first_kind != ks.dictionary_splat
                    && !self.module_defs.contains(name)
                    && self.local(name).is_none()
                {
                    return self.iterated(*first);
                }
            }
            expr
        } else {
            expr
        }
    }

    /// Types the names of a multi-name loop target: `for k, v in m.items()` binds the map's
    /// keys and values, `for i, x in enumerate(xs)` binds `xs`'s elements, and `for a, b in xs`
    /// over a typed collection of tuples (`list[tuple[A, B]]`) binds each element's type.
    fn pair_bindings(&mut self, left: AstNode<'_>, right: AstNode<'_>, span: Span) {
        let ks = kinds();
        let fs = fields();
        let iter_right = self.iterated(right);
        let names = collect_named_children(left);
        if iter_right.kind_id() == ks.identifier
            && self.bind_comp_tuple_slots(iter_right.text(self.src), &names, span)
        {
            return;
        }
        if let [first, second] = names.as_slice()
            && iter_right.kind_id() == ks.call
            && let (Some(func), Some(args)) = two_fields(iter_right, fs.function, fs.arguments)
        {
            let arg_nodes = collect_named_children(args);
            let func_kind = func.kind_id();
            if func_kind == ks.attribute
                && arg_nodes.is_empty()
                && let (Some(obj), Some(attr_node)) = two_fields(func, fs.object, fs.attribute)
                && self.text(attr_node) == "items"
                && (first.kind_id() == ks.tuple_pattern || first.kind_id() == ks.list_pattern)
            {
                self.bind_tuple_key_items(*first, *second, obj, span);
                return;
            }
            if func_kind == ks.identifier
                && let [only] = arg_nodes.as_slice()
                && self.text(func) == "enumerate"
                && only.kind_id() != ks.keyword_argument
                && !self.module_defs.contains("enumerate")
                && self.local("enumerate").is_none()
                && (second.kind_id() == ks.tuple_pattern || second.kind_id() == ks.list_pattern)
            {
                let inner_names = collect_named_children(*second);
                self.tuple_loop_bindings(&inner_names, *only, span);
                return;
            }
        }
        if let [first, second] = names.as_slice()
            && first.kind_id() == ks.identifier
            && second.kind_id() == ks.identifier
            && iter_right.kind_id() == ks.call
            && let (Some(func), Some(args)) = two_fields(iter_right, fs.function, fs.arguments)
        {
            let arg_nodes = collect_named_children(args);
            let func_kind = func.kind_id();
            let pairs: Option<Vec<(AstNode<'_>, String)>> =
                if func_kind == ks.attribute && arg_nodes.is_empty() {
                    let (obj_opt, attr_opt) = two_fields(func, fs.object, fs.attribute);
                    if attr_opt.is_some_and(|attr_node| self.text(attr_node) == "items") {
                        obj_opt.map(|object| {
                            let base = self.text(object).to_owned();
                            vec![
                                (*first, format!("{base}.keys()")),
                                (*second, format!("{base}.values()")),
                            ]
                        })
                    } else {
                        None
                    }
                } else if func_kind == ks.identifier
                    && let [only] = arg_nodes.as_slice()
                    && self.text(func) == "enumerate"
                    && only.kind_id() != ks.keyword_argument
                    && !self.module_defs.contains("enumerate")
                    && self.local("enumerate").is_none()
                {
                    Some(vec![(*second, self.text(self.iterated(*only)).to_owned())])
                } else {
                    None
                };
            if let Some(bound_pairs) = pairs {
                for (target, collection) in bound_pairs {
                    let name = self.text(target).to_owned();
                    if name != "_" {
                        let source = self
                            .comp_elem_source_for(&collection)
                            .unwrap_or(BindingSource::CollectionElem { collection });
                        self.bind_local(&name, Some(source), span);
                    }
                }
                return;
            }
        }
        if self.bind_zip_loop(&names, iter_right, span) {
            return;
        }
        self.tuple_loop_bindings(&names, iter_right, span);
    }

    /// Binds targets of `for a, b, ... in pairs:` when `pairs` recorded per-slot sources.
    fn bind_comp_tuple_slots(&mut self, ident: &str, names: &[AstNode<'_>], span: Span) -> bool {
        let ident_kind = kinds().identifier;
        let Some(slots) = self
            .scopes
            .iter()
            .rev()
            .find_map(|scope| scope.comp_tuple_elem_sources.get(ident).cloned())
            .filter(|slots| slots.len() == names.len())
        else {
            return false;
        };
        for (target, slot_src) in names.iter().zip(slots) {
            if target.kind_id() == ident_kind
                && let Some(src) = slot_src
            {
                let name = self.text(*target).to_owned();
                if name != "_" {
                    self.bind_local(&name, Some(src), span);
                }
            }
        }
        true
    }

    /// Binds `for (k1, k2), v in mapping.items():` value and tuple-key targets.
    fn bind_tuple_key_items(
        &mut self,
        first: AstNode<'_>,
        second: AstNode<'_>,
        obj: AstNode<'_>,
        span: Span,
    ) {
        let ident_kind = kinds().identifier;
        if second.kind_id() == ident_kind {
            let vname = self.text(second).to_owned();
            if vname != "_" {
                let base = self.receiver_text(obj);
                self.bind_local(
                    &vname,
                    Some(BindingSource::CollectionElem {
                        collection: format!("{base}.values()"),
                    }),
                    span,
                );
            }
        }
        if let Some(map_ty) = self.local_or_self_field_type(obj)
            && let Some(key_ty) = mapping_key_type(&map_ty)
            && let Some(tuple_elems) = tuple_elements(&key_ty)
        {
            let key_names = collect_named_children(first);
            if key_names.len() == tuple_elems.len() {
                for (key_target, maybe_ty) in key_names.iter().zip(tuple_elems) {
                    if key_target.kind_id() == ident_kind
                        && let Some(ty) = maybe_ty
                        && !is_dynamic_annotation(&ty)
                    {
                        let kname = self.text(*key_target).to_owned();
                        if kname != "_" {
                            self.bind_local(
                                &kname,
                                Some(BindingSource::ExplicitType { type_name: ty }),
                                span,
                            );
                        }
                    }
                }
            }
        }
    }

    /// Binds `for a, b, ... in zip(xs, ys, ...):` by pairing each target identifier with the
    /// element type of its corresponding `zip` argument.
    fn bind_zip_loop(&mut self, names: &[AstNode<'_>], right: AstNode<'_>, span: Span) -> bool {
        let ks = kinds();
        let fs = fields();
        if right.kind_id() != ks.call
            || self.module_defs.contains("zip")
            || self.local("zip").is_some()
        {
            return false;
        }
        let (Some(func), Some(args)) = two_fields(right, fs.function, fs.arguments) else {
            return false;
        };
        if func.kind_id() != ks.identifier || self.text(func) != "zip" {
            return false;
        }
        let positional: Vec<AstNode<'_>> = collect_named_children(args)
            .into_iter()
            .filter(|arg| arg.kind_id() != ks.keyword_argument)
            .collect();
        if positional.len() != names.len() {
            return false;
        }
        for (target, arg) in names.iter().zip(positional) {
            if target.kind_id() != ks.identifier {
                continue;
            }
            let name = self.text(*target).to_owned();
            if name == "_" {
                continue;
            }
            let iter_node = self.iterated(arg);
            let source = self.comprehension_elem_source(iter_node).or_else(|| {
                let text = self.receiver_text(iter_node);
                self.comp_elem_source_for(&text)
                    .or(Some(BindingSource::CollectionElem { collection: text }))
            });
            self.bind_local(&name, source, span);
        }
        true
    }

    /// Returns `true` when an unannotated self-subscript reassignment
    /// (`type_ = type_._variant_mapping[k]`) should preserve `name`'s existing explicit type.
    fn preserves_typed_self_subscript(
        &self,
        name: &str,
        source: Option<&BindingSource>,
        right: Option<AstNode<'_>>,
    ) -> bool {
        matches!(
            source,
            None | Some(
                BindingSource::FieldAccess { expr: _ }
                    | BindingSource::CollectionElem { collection: _ }
            )
        ) && self.scope().is_some_and(|scope| {
            scope
                .param_types
                .get(name)
                .is_some_and(|ty| !is_dynamic_annotation(ty))
        }) && right.is_some_and(|rhs| {
            unwrap_parens(rhs).kind_id() == kinds().subscript
                && self.expr_rooted_at_ident(rhs, name)
        })
    }

    /// Returns `true` if `expr` is a call, attribute, or subscript chain rooted at `ident`
    /// (e.g. `q.options(...)` or `type_._variant_mapping[k]`).
    fn expr_rooted_at_ident(&self, expr: AstNode<'_>, ident: &str) -> bool {
        let ks = kinds();
        let fs = fields();
        let mut cur = unwrap_parens(expr);
        loop {
            let kind_id = cur.kind_id();
            if kind_id == ks.identifier {
                return self.text(cur) == ident;
            }
            if kind_id == ks.attribute {
                let Some(obj) = cur.child_by_field_id(fs.object) else {
                    return false;
                };
                cur = unwrap_parens(obj);
            } else if kind_id == ks.call {
                let Some(func) = cur.child_by_field_id(fs.function) else {
                    return false;
                };
                cur = unwrap_parens(func);
            } else if kind_id == ks.subscript {
                let Some(val) = cur.child_by_field_id(fs.value) else {
                    return false;
                };
                cur = unwrap_parens(val);
            } else {
                return false;
            }
        }
    }

    /// Binds `for a, b, ... in xs:` when `xs` has a known iterable-of-tuple annotation
    /// (`list[tuple[A, B]]`) matching `names.len()`.
    fn tuple_loop_bindings(&mut self, names: &[AstNode<'_>], right: AstNode<'_>, span: Span) {
        if names.is_empty() {
            return;
        }
        let ks = kinds();
        let fs = fields();
        let iter_expr = self.iterated(right);
        let (target_expr, unwrapped_values) = if iter_expr.kind_id() == ks.call
            && let (Some(func), Some(args)) = two_fields(iter_expr, fs.function, fs.arguments)
            && func.kind_id() == ks.attribute
            && collect_named_children(args).is_empty()
            && let (Some(obj), Some(attr_node)) = two_fields(func, fs.object, fs.attribute)
            && self.text(attr_node) == "values"
        {
            (obj, true)
        } else {
            (iter_expr, false)
        };
        let target_kind = target_expr.kind_id();
        let coll_type = if target_kind == ks.identifier {
            let ident = self.text(target_expr);
            self.scope()
                .and_then(|scope| scope.param_types.get(ident).cloned())
                .or_else(|| {
                    (!self.shadows_module_def(ident, target_expr.start_byte_u32()))
                        .then(|| self.module_types.get(ident).cloned())
                        .flatten()
                })
        } else if target_kind == ks.attribute {
            let (Some(obj), Some(attr_node)) = two_fields(target_expr, fs.object, fs.attribute)
            else {
                return;
            };
            if obj.kind_id() == ks.identifier
                && self
                    .scope()
                    .is_some_and(|scope| scope.receiver.as_deref() == Some(self.text(obj)))
            {
                self.field_type(self.text(attr_node))
            } else {
                None
            }
        } else {
            None
        };
        let Some(elem_ty) = coll_type.as_deref().and_then(|ty| {
            if unwrapped_values {
                mapping_value_type(ty)
            } else {
                element_type(ty)
            }
        }) else {
            return;
        };
        let Some(tuple_elems) = tuple_elements(&elem_ty) else {
            return;
        };
        if tuple_elems.len() != names.len() {
            return;
        }
        for (target, maybe_ty) in names.iter().zip(tuple_elems) {
            if target.kind_id() != ks.identifier {
                continue;
            }
            let name = self.text(*target).to_owned();
            if name == "_" {
                continue;
            }
            if let Some(raw_ty) = maybe_ty.filter(|ty| !is_dynamic_annotation(ty)) {
                let type_name = match self.type_vars.get(type_head(&raw_ty)) {
                    Some(Some(bound)) => bound.clone(),
                    Some(None) => continue,
                    None => raw_ty,
                };
                if let Some(scope) = self.scopes.last_mut() {
                    drop(scope.param_types.insert(name.clone(), type_name.clone()));
                }
                self.bind_local(&name, Some(BindingSource::ExplicitType { type_name }), span);
            }
        }
    }

    /// Lowers one `with` item (`with expr as name` / `with expr`): the statement calls the
    /// context manager's `__enter__` and `__exit__` (`__aenter__` / `__aexit__` under
    /// `async with`), and `name` is bound to what `__enter__` returns.
    ///
    /// Only a context manager of a known class (a constructor call, or a variable or
    /// attribute holding an instance) is lowered that way. A call of a function
    /// (`with session_scope() as s`, `with open(p) as f`) may be an `@contextmanager`
    /// generator, whose return type the extractor records as the value it yields: its
    /// `__enter__` is library code, and `name` is bound to the call's return as before.
    fn with_binding(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let Some(value) = node.child_by_field_id(fs.value) else {
            return;
        };
        let (expr, alias_opt) = if value.kind_id() == ks.as_pattern {
            let (Some(expr), Some(alias)) =
                (value.named_child(0), value.child_by_field_id(fs.alias))
            else {
                return;
            };
            (expr, Some(alias))
        } else {
            (value, None)
        };
        let source = self.classify_rhs(expr);
        let manager = unwrap_parens(expr);
        let manager_kind = manager.kind_id();
        let instance = if manager_kind == ks.call {
            matches!(source, Some(BindingSource::ExplicitType { type_name: _ }))
        } else {
            (manager_kind == ks.identifier || manager_kind == ks.attribute)
                && !matches!(source, Some(BindingSource::FunctionValue { target: _ }))
                && self.local(self.text(manager)) != Some(true)
        };
        let (enter, exit) = if self.async_with {
            ("__aenter__", "__aexit__")
        } else {
            ("__enter__", "__exit__")
        };
        let entered = instance.then(|| {
            let receiver = if let Some(BindingSource::ExplicitType { type_name }) = &source
                && let Some((callable_idx, scope_span)) =
                    self.scope().map(|scope| (scope.callable, scope.span))
            {
                // The constructed manager, held where `__enter__` runs on it.
                let slot = format!("__with_{}", manager.start_byte());
                self.push_local(
                    callable_idx,
                    slot.clone(),
                    BindingSource::ExplicitType {
                        type_name: type_name.clone(),
                    },
                    scope_span,
                    manager.span(),
                );
                slot
            } else {
                self.receiver_text(manager)
            };
            self.emit_method(manager, enter.to_owned(), manager.span(), None, Some(0));
            self.emit_method(manager, exit.to_owned(), manager.span(), None, Some(3));
            BindingSource::CallReturn {
                expr: format!("{receiver}.{enter}()"),
                return_index: 0,
            }
        });
        let Some(alias) = alias_opt else {
            return;
        };
        let target = alias.named_child(0).unwrap_or(alias);
        if target.kind_id() != ks.identifier {
            self.mark_pattern(target);
            return;
        }
        let name = self.text(target).to_owned();
        self.bind_local(&name, entered.or(source), node.span());
    }

    /// Binds `except E as e`.
    fn except_binding(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let mut pattern_opt = None;
        for_each_named_child(node, |child| {
            if pattern_opt.is_none() && child.kind_id() == ks.as_pattern {
                pattern_opt = Some(child);
            }
        });
        let Some(pattern) = pattern_opt else {
            return;
        };
        let (Some(exc), Some(alias)) =
            (pattern.named_child(0), pattern.child_by_field_id(fs.alias))
        else {
            return;
        };
        let target = alias.named_child(0).unwrap_or(alias);
        if target.kind_id() != ks.identifier {
            return;
        }
        let name = self.text(target).to_owned();
        let exc_kind = exc.kind_id();
        let source = (exc_kind == ks.identifier || exc_kind == ks.attribute).then(|| {
            BindingSource::ExplicitType {
                type_name: self.text(exc).to_owned(),
            }
        });
        self.bind_local(&name, source, node.span());
    }

    /// Binds `name := value`.
    fn named_expression(&mut self, node: AstNode<'_>) {
        let fs = fields();
        let (name_opt, value_opt) = two_fields(node, fs.name, fs.value);
        let Some(name_node) = name_opt else {
            return;
        };
        let name = self.text(name_node).to_owned();
        let source = value_opt.and_then(|value| self.classify_rhs(value));
        self.bind_local(&name, source, node.span());
    }

    /// Marks lambda parameters as locals.
    fn lambda_params(&mut self, node: AstNode<'_>) {
        if let Some(params) = node.child_by_field_id(fields().parameters) {
            self.mark_pattern(params);
        }
    }
}

/// Joins a module prefix and child symbol into a dotted path (`"."` + `"sub"` -> `".sub"`).
fn join_module_path(module_text: &str, symbol: &str) -> String {
    if module_text.ends_with('.') {
        format!("{module_text}{symbol}")
    } else {
        format!("{module_text}.{symbol}")
    }
}

/// Copies non-shadowed scope maps from `parent_scope` into a nested `scope`.
fn inherit_scope_maps(scope: &mut FnScope, parent_scope: &FnScope, param_names: &BTreeSet<&str>) {
    scope.receiver.clone_from(&parent_scope.receiver);
    scope
        .class_receiver
        .clone_from(&parent_scope.class_receiver);
    scope.locals.extend(
        parent_scope
            .locals
            .iter()
            .filter(|(key, _)| !param_names.contains(key.as_str()))
            .map(|(key, val)| (key.clone(), *val)),
    );
    scope.member_values.extend(
        parent_scope
            .member_values
            .iter()
            .filter(|(key, _)| !param_names.contains(key.as_str()))
            .map(|(key, val)| (key.clone(), *val)),
    );
    scope.member_targets.extend(
        parent_scope
            .member_targets
            .iter()
            .filter(|(key, _)| !param_names.contains(key.as_str()))
            .map(|(key, val)| (key.clone(), val.clone())),
    );
    scope.param_types.extend(
        parent_scope
            .param_types
            .iter()
            .filter(|(key, _)| !param_names.contains(key.as_str()))
            .map(|(key, val)| (key.clone(), val.clone())),
    );
    scope.imported_fn_aliases.extend(
        parent_scope
            .imported_fn_aliases
            .iter()
            .filter(|(key, _)| !param_names.contains(key.as_str()))
            .map(|(key, val)| (key.clone(), val.clone())),
    );
    scope.local_module_aliases.extend(
        parent_scope
            .local_module_aliases
            .iter()
            .filter(|(key, _)| !param_names.contains(key.as_str()))
            .map(|(key, val)| (key.clone(), val.clone())),
    );
    scope.local_symbol_aliases.extend(
        parent_scope
            .local_symbol_aliases
            .iter()
            .filter(|(key, _)| !param_names.contains(key.as_str()))
            .map(|(key, val)| (key.clone(), val.clone())),
    );
    scope.class_objects.extend(
        parent_scope
            .class_objects
            .iter()
            .filter(|key| !param_names.contains(key.as_str()))
            .cloned(),
    );
}

/// Returns `true` for [`BindingSource`] variants that can safely propagate as element types.
const fn is_propagatable_elem_source(source: &BindingSource) -> bool {
    matches!(
        source,
        BindingSource::ExplicitType { type_name: _ }
            | BindingSource::CollectionElem { collection: _ }
            | BindingSource::FieldAccess { expr: _ }
            | BindingSource::CallReturn {
                expr: _,
                return_index: _,
            }
    )
}

/// Unwraps surrounding `parenthesized_expression` nodes around an expression.
fn unwrap_parens(mut node: AstNode<'_>) -> AstNode<'_> {
    let paren = kinds().parenthesized_expression;
    while node.kind_id() == paren {
        let Some(inner) = node.named_child(0) else {
            break;
        };
        node = inner;
    }
    node
}

/// Returns `true` when `block` unconditionally exits the enclosing control flow
/// (its last non-comment statement is `raise`, `return`, `continue`, or `break`).
fn block_always_exits(block: AstNode<'_>) -> bool {
    let ks = kinds();
    let mut last = None;
    for_each_named_child(block, |child| {
        if child.kind_id() != ks.comment {
            last = Some(child.kind_id());
        }
    });
    matches!(
        last,
        Some(kind)
            if kind == ks.raise_statement
                || kind == ks.return_statement
                || kind == ks.continue_statement
                || kind == ks.break_statement
    )
}

/// Appends a synthetic `#elem` field to `bases` when any base is a generic container.
fn with_container_elem_field(mut bases: Vec<Field>, span: Span) -> Vec<Field> {
    if let Some(elem_ty) = container_base_elem_type(&bases) {
        bases.push(Field::new(Some("#elem".to_owned()), elem_ty, span));
    }
    bases
}

/// Extracts the element/value type from a generic container base class (`Dict[K, V]` -> `V`,
/// `Mapping[K, V]` -> `V`, `Sequence[T]` -> `T`, `List[T]` -> `T`, etc.).
fn container_base_elem_type(bases: &[Field]) -> Option<String> {
    for base in bases {
        let Some((head, inner)) = split_generic(base.type_name.trim()) else {
            continue;
        };
        let head_name = last_segment(head);
        let raw_elem = if matches!(
            head_name,
            "dict"
                | "Dict"
                | "Mapping"
                | "MutableMapping"
                | "DefaultDict"
                | "defaultdict"
                | "OrderedDict"
                | "ChainMap"
        ) {
            split_top_level(inner, ',').get(1).copied()
        } else if matches!(
            head_name,
            "list"
                | "List"
                | "Sequence"
                | "MutableSequence"
                | "set"
                | "Set"
                | "MutableSet"
                | "AbstractSet"
                | "frozenset"
                | "FrozenSet"
                | "Iterable"
                | "Iterator"
                | "Collection"
                | "deque"
                | "Deque"
        ) {
            split_top_level(inner, ',').first().copied()
        } else {
            None
        };
        if let Some(elem) = raw_elem.and_then(clean_annotation)
            && !is_dynamic_annotation(&elem)
        {
            return Some(elem);
        }
    }
    None
}

/// Unwraps a chained assignment (`a = b = expr`) to its innermost value expression (`expr`).
fn unwrap_chained_assignment(mut node: AstNode<'_>) -> AstNode<'_> {
    let assign_kind = kinds().assignment;
    let right_field = fields().right;
    while node.kind_id() == assign_kind {
        let Some(right) = node.child_by_field_id(right_field) else {
            break;
        };
        node = right;
    }
    node
}

/// Unwraps a factory-invocation double call (`get_cls(x)(args...)`) to the inner factory call
/// (`get_cls(x)`) so `CallReturn` resolves its `type[T]` or `Callable[..., T]` return type.
fn unwrap_factory_call(node: AstNode<'_>) -> AstNode<'_> {
    let call_kind = kinds().call;
    if node.kind_id() == call_kind
        && let Some(func) = node.child_by_field_id(fields().function)
        && func.kind_id() == call_kind
    {
        return func;
    }
    node
}

/// Whether a decorator name marks a property/descriptor getter (`@property`,
/// `@cached_property`, `@memoized_property`, `@ro_non_memoized_property`, etc.).
fn is_property_getter_decorator(name: &str) -> bool {
    name.ends_with("property") || name.ends_with("memoized_attribute")
}

/// Whether a setterless `@property` getter is annotated as returning a `Callable` (`func(...)`),
/// so invoking `self.prop(arg)` should resolve to the getter without letting property stores
/// (`self.size = n`) match non-callable getters.
fn is_callable_property_getter(
    decorator_names: &[String],
    return_types: &[String],
    direct_class: Option<&ClassCtx>,
    short_name: &str,
) -> bool {
    let returns_callable = return_types.iter().any(|ty| {
        ty.starts_with("func(") || {
            let head = split_generic(ty).map_or(ty.as_str(), |(head_name, _)| head_name);
            last_segment(head) == "Callable"
        }
    });
    returns_callable
        && decorator_names
            .iter()
            .any(|deco| is_property_getter_decorator(deco))
        && !direct_class.is_some_and(|ctx| ctx.setters.contains(short_name))
}

/// Whether the decorators make a callable a property getter or setter (`@name.setter`).
fn is_property(decorator_names: &[String]) -> bool {
    decorator_names
        .iter()
        .any(|name| name == "setter" || is_property_getter_decorator(name))
}

/// Whether the decorators make the function a pytest fixture (`@pytest.fixture`,
/// `@pytest_asyncio.fixture(scope="module")`).
fn is_fixture(decorator_names: &[String]) -> bool {
    decorator_names.iter().any(|name| name == "fixture")
}

/// The type an `@(async)contextmanager` generator declared `Iterator[T]` /
/// `Generator[T, ...]` (or their async forms) hands to `with f() as x`: the yielded `T`.
/// The call returns a context manager, but its value is only ever entered, and `x` is what
/// a receiver names. A generator `@pytest.fixture` likewise: pytest alone calls it, and a
/// parameter of its name holds what it yields.
fn context_manager_return(
    decorator_names: &[String],
    is_fixture_fn: bool,
    declared: &str,
) -> Option<String> {
    if !is_fixture_fn
        && !is_fixture(decorator_names)
        && !decorator_names
            .iter()
            .any(|name| name == "contextmanager" || name == "asynccontextmanager")
    {
        return None;
    }
    let open = declared.find('[')?;
    let head = declared.get(..open)?.trim();
    let head_name = head.rsplit('.').next().unwrap_or(head);
    if !matches!(
        head_name,
        "Iterator" | "Generator" | "AsyncIterator" | "AsyncGenerator"
    ) {
        return None;
    }
    let inner = declared.get(open.saturating_add(1)..)?.strip_suffix(']')?;
    let yielded = split_top_level(inner, ',').into_iter().next()?.trim();
    (!yielded.is_empty()).then(|| yielded.to_owned())
}

/// Whether the decorators mark a `@typing.overload` signature.
fn is_overload(decorator_names: &[String]) -> bool {
    decorator_names.iter().any(|name| name == "overload")
}

/// Whether a definition only declares a signature: an `@overload` stub, or a stubbed
/// protocol method or `@abstractmethod`.
fn is_declaration_only(decorator_names: &[String], in_protocol: bool, stub_body: bool) -> bool {
    let has = |wanted: &str| decorator_names.iter().any(|name| name == wanted);
    has("overload") || stub_body && (in_protocol || has("abstractmethod"))
}

/// `_name` (not a dunder) is private to its module by convention.
fn name_visibility(name: &str) -> Visibility {
    if name.starts_with('_') && !name.ends_with("__") {
        Visibility::Module
    } else {
        Visibility::Public
    }
}

/// Attaches the argument count to `call`, when known.
const fn with_arg_count(call: CallSite, arg_count: Option<u32>) -> CallSite {
    match arg_count {
        Some(count) => call.with_arg_count(count),
        None => call,
    }
}

/// Positional and keyword parameters a callable accepts beyond its fixed ones.
#[derive(Debug, Clone, Default)]
struct Arity {
    /// `*args` or `**kwargs` is declared.
    is_variadic: bool,
    /// Parameters with default values.
    optional: u32,
    /// Parameters annotated as class objects (`type[T]`): calling one constructs `T`.
    class_objects: FxHashSet<String>,
    /// `**kw: Unpack[TD]` parameters whose string-key subscripts read `TD` fields.
    unpacked_params: FxHashSet<String>,
    /// Typed variadic parameters (`*args: T` -> `list[T]`, `**kwargs: T` -> `dict[str, T]`).
    variadic_params: Vec<(String, String)>,
}

/// Number of arguments in a call's argument list; `None` when `*xs` / `**kw` is splatted.
fn arg_count(args: AstNode<'_>) -> Option<u32> {
    let ks = kinds();
    if args.kind_id() != ks.argument_list {
        // `f(x for x in xs)`: a lone generator argument.
        return Some(1);
    }
    let mut count: u32 = 0;
    let mut has_splat = false;
    for_each_named_child(args, |arg| {
        if has_splat {
            return;
        }
        let arg_kind = arg.kind_id();
        if arg_kind == ks.list_splat || arg_kind == ks.dictionary_splat {
            has_splat = true;
        } else if arg_kind == ks.comment {
            // Ignore comments in argument list.
        } else {
            count = count.saturating_add(1);
        }
    });
    (!has_splat).then_some(count)
}

/// Converts a dotted module path to slash form (`a.b.c` -> `a/b/c`).
fn slash_path(dotted: &str) -> String {
    dotted.replace('.', "/")
}

/// Whether `name` matches a generated Python gRPC servicer registration helper
/// (`add_<Service>Servicer_to_server`).
fn is_servicer_registrar_name(name: &str) -> bool {
    name.starts_with("add_") && name.ends_with("_to_server")
}

/// Returns `true` for `CamelCase` names (classes by PEP 8 convention), not `ALL_CAPS`.
fn is_camel_case(name: &str) -> bool {
    let trimmed = name.trim_start_matches('_');
    trimmed.chars().next().is_some_and(char::is_uppercase)
        && trimmed.chars().any(char::is_lowercase)
}

/// Returns `true` for `None` or an empty container literal (`[]`, `()`, `{}`).
fn is_empty_or_none(node: AstNode<'_>) -> bool {
    let ks = kinds();
    let kind_id = node.kind_id();
    if kind_id == ks.none_kw {
        true
    } else if kind_id == ks.list || kind_id == ks.tuple || kind_id == ks.dictionary {
        node.named_child_count() == 0
    } else {
        false
    }
}

/// Unwraps `await` and parenthesized wrappers around a `call` node.
fn unwrap_call_expr(mut node: AstNode<'_>) -> Option<AstNode<'_>> {
    let ks = kinds();
    loop {
        let kind_id = node.kind_id();
        if kind_id == ks.call {
            return Some(node);
        } else if kind_id == ks.await_expr || kind_id == ks.parenthesized_expression {
            node = node.named_child(0)?;
        } else {
            return None;
        }
    }
}

/// Returns `true` for an `ALL_CAPS` constant name (`DEFAULT_THEME`, `MAX_RETRIES`).
fn is_all_caps_constant(name: &str) -> bool {
    let trimmed = name.trim_start_matches('_');
    !trimmed.is_empty()
        && trimmed.chars().any(char::is_uppercase)
        && trimmed
            .chars()
            .all(|ch| ch.is_ascii_uppercase() || ch.is_ascii_digit() || ch == '_')
}

/// Returns `true` for an all-caps name without inner underscores (`URL`, `C`, `DD`): called
/// as a constructor, it names a class (constants are `SNAKE_CAPS` and never called).
fn is_acronym_class(name: &str) -> bool {
    let trimmed = name.trim_start_matches('_');
    trimmed.chars().next().is_some_and(char::is_uppercase)
        && trimmed
            .chars()
            .all(|ch| ch.is_ascii_uppercase() || ch.is_ascii_digit())
}

/// Returns `true` if `name` may name a project class (not a `typing` construct or builtin).
fn is_type_reference(name: &str) -> bool {
    let last = last_segment(name);
    is_camel_case(last) && !TYPING_NAMES.contains(&last)
}

/// Returns `true` if a name inside an annotation may name a project class: any capitalized
/// name (`C`, `DD`, `HTTPClient`), since annotation positions only hold types. Names that
/// are not indexed classes (type variables, constants) simply never resolve.
fn is_annotation_type_name(name: &str) -> bool {
    let last = last_segment(name);
    last.trim_start_matches('_')
        .chars()
        .next()
        .is_some_and(char::is_uppercase)
        && !TYPING_NAMES.contains(&last)
}

/// Returns the head of a type expression (`Foo[int]` -> `Foo`).
fn type_head(text: &str) -> &str {
    text.split('[').next().unwrap_or(text).trim()
}

/// Strips surrounding quotes from a forward-reference annotation. `"URL", str, "Proxy"` is
/// a list of arguments, not one quoted reference: its inner text holds the quote again.
fn unquote(text: &str) -> &str {
    let trimmed = text.trim();
    for quote in ["\"", "'"] {
        if let Some(inner) = trimmed
            .strip_prefix(quote)
            .and_then(|rest| rest.strip_suffix(quote))
            .filter(|inner| !inner.contains(quote))
        {
            return inner.trim();
        }
    }
    trimmed
}

/// Splits `text` on top-level occurrences of `sep` (outside brackets and parentheses).
fn split_top_level(text: &str, sep: char) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth: u32 = 0;
    let mut start = 0;
    for (idx, ch) in text.char_indices() {
        match ch {
            '[' | '(' | '{' => depth = depth.saturating_add(1),
            ']' | ')' | '}' => depth = depth.saturating_sub(1),
            _ if ch == sep && depth == 0 => {
                parts.push(text.get(start..idx).unwrap_or("").trim());
                start = idx.saturating_add(ch.len_utf8());
            }
            _ => {}
        }
    }
    parts.push(text.get(start..).unwrap_or("").trim());
    parts
}

/// Splits `Head[args]` into `("Head", "args")`.
fn split_generic(text: &str) -> Option<(&str, &str)> {
    let open = text.find('[')?;
    let inner = text.get(open.saturating_add(1)..)?.strip_suffix(']')?;
    Some((text.get(..open)?.trim(), inner))
}

/// The builtin container a `typing` / stdlib alias with no builtin-equivalent spelling the
/// core reads denotes (`Dict[K, V]`, `WeakKeyDictionary[K, V]`, `OrderedDict[K, V]` -> `dict`),
/// so its keys, values and elements are typed.
fn builtin_container(head: &str) -> Option<&'static str> {
    match head {
        "Dict"
        | "DefaultDict"
        | "defaultdict"
        | "MutableMapping"
        | "OrderedDict"
        | "WeakKeyDictionary"
        | "WeakValueDictionary"
        | "ChainMap" => Some("dict"),
        "FrozenSet" => Some("frozenset"),
        "Set" | "MutableSet" | "AbstractSet" | "WeakSet" => Some("set"),
        // `typing.List` as a call's return type would otherwise resolve the elements' methods
        // to the `typing` module.
        "List" | "MutableSequence" => Some("list"),
        _ => None,
    }
}

/// Strips balanced outer parentheses (`(A | None)` -> `A | None`), leaving `(A) | (B)` intact.
fn strip_outer_parens(mut text: &str) -> &str {
    loop {
        let trimmed = text.trim();
        let Some(inner) = trimmed
            .strip_prefix('(')
            .and_then(|rest| rest.strip_suffix(')'))
        else {
            return trimmed;
        };
        let mut depth: u32 = 0;
        let mut balanced = true;
        for ch in inner.chars() {
            match ch {
                '(' | '[' | '{' => depth = depth.saturating_add(1),
                ')' | ']' | '}' => {
                    if depth == 0 {
                        balanced = false;
                        break;
                    }
                    depth = depth.saturating_sub(1);
                }
                _ => {}
            }
        }
        if balanced && depth == 0 {
            text = inner;
        } else {
            return trimmed;
        }
    }
}

/// Returns the cleaned element types of a fixed-arity `tuple[A, B, ...]` annotation, or `None`
/// for non-tuple or variadic `tuple[T, ...]` annotations.
fn tuple_elements(annotation: &str) -> Option<Vec<Option<String>>> {
    let (head, inner) = split_generic(annotation)?;
    if !matches!(last_segment(head), "tuple" | "Tuple") {
        return None;
    }
    let parts = split_top_level(inner, ',');
    if matches!(parts.as_slice(), [_, "..."]) || parts.is_empty() {
        return None;
    }
    Some(parts.into_iter().map(clean_annotation).collect())
}

/// Returns `true` for PEP 484 / PEP 646 `TypeVar` / `TypeVarTuple` identifiers imported from
/// another module (`T`, `K`, `V`, `_T`, `_TP`, `_T_co`, `_CE`) so generic class bases record
/// their type parameters even when the `TypeVar` was declared in a shared `_typing` module.
fn is_likely_imported_type_var(name: &str) -> bool {
    if name.is_empty()
        || matches!(name, "Any" | "None" | "Self" | "NoReturn" | "Never")
        || name.contains(['.', '[', ']'])
    {
        return false;
    }
    let bytes = name.as_bytes();
    if let [only] = bytes {
        return only.is_ascii_uppercase();
    }
    if name == "Ts" {
        return true;
    }
    let Some(stripped) = name.strip_prefix('_') else {
        return false;
    };
    let core = stripped
        .strip_suffix("_co")
        .or_else(|| stripped.strip_suffix("_contra"))
        .or_else(|| stripped.strip_suffix('s'))
        .unwrap_or(stripped);
    !core.is_empty()
        && core.len() <= 4
        && core.as_bytes().first().is_some_and(u8::is_ascii_uppercase)
        && core
            .bytes()
            .all(|byte| byte.is_ascii_uppercase() || byte.is_ascii_digit() || byte == b'_')
}

/// Whether `text` contains `word` as a whole identifier.
fn contains_word(text: &str, word: &str) -> bool {
    let is_word = |ch: char| ch.is_alphanumeric() || ch == '_';
    text.match_indices(word).any(|(at, _)| {
        let before = text.get(..at).and_then(|head| head.chars().next_back());
        let after = text
            .get(at.saturating_add(word.len())..)
            .and_then(|tail| tail.chars().next());
        !before.is_some_and(is_word) && !after.is_some_and(is_word)
    })
}

/// The name inside the special method of a binary operator (`+` -> `add` of `__add__`,
/// `__radd__` and `__iadd__`), or `None` for a token that is no such operator.
fn binary_operator_method(symbol: &str) -> Option<&'static str> {
    Some(match symbol {
        "+" => "add",
        "-" => "sub",
        "*" => "mul",
        "/" => "truediv",
        "//" => "floordiv",
        "%" => "mod",
        "**" => "pow",
        "@" => "matmul",
        "<<" => "lshift",
        ">>" => "rshift",
        "&" => "and",
        "|" => "or",
        "^" => "xor",
        _ => return None,
    })
}

/// Whether `node` is a literal of a builtin type (a number, a string, a container display),
/// which has no workspace method an operator could run.
fn is_literal_operand(node: AstNode<'_>) -> bool {
    let ks = kinds();
    let kind_id = node.kind_id();
    kind_id == ks.integer
        || kind_id == ks.float
        || kind_id == ks.string
        || kind_id == ks.list
        || kind_id == ks.tuple
        || kind_id == ks.dictionary
        || kind_id == ks.set
        || kind_id == ks.true_kw
        || kind_id == ks.false_kw
        || kind_id == ks.none_kw
}

/// The builtin type of an untyped splat parameter: `*args` is a `tuple`, `**kwargs` a `dict`.
const fn splat_type(is_list: bool) -> &'static str {
    if is_list { "tuple" } else { "dict" }
}

/// What the pattern of one `case` clause binds.
#[derive(Default)]
struct PatternCaptures {
    /// The class the whole pattern tests the subject for (`Circle` in `case Circle(r=x):`
    /// and `case Circle() as c:`), when it is one class pattern.
    class: Option<String>,
    /// Each captured name, with the class an `as` gives it (`Circle() as c`) and the
    /// attribute of the subject it reads (`radius` for `r` in `Circle(radius=r)`).
    names: Vec<(String, Option<String>, Option<String>)>,
}

/// Reads the names the head of a `case` clause (`case Circle(radius=r) as c if r > 0:`)
/// captures. A dotted name is a value, a name before `(` a class and one before `=` an
/// attribute; `_`, literals and the guard capture nothing.
fn pattern_captures(head: &str) -> PatternCaptures {
    let mut out = PatternCaptures::default();
    let clause = head.trim().strip_prefix("case").unwrap_or(head).trim();
    let text = clause.strip_suffix(':').unwrap_or(clause).trim();
    // The guard starts at the first top-level ` if `.
    let pattern = split_top_level_word(text, "if").unwrap_or(text).trim();
    let bytes = pattern.as_bytes();
    // The class of each open `(`, the last group closed, and the attribute a `name=` awaits.
    let mut open: Vec<Option<String>> = Vec::new();
    let mut closed: Option<String> = None;
    let mut attr: Option<String> = None;
    let mut after_as = false;
    let mut alternatives = false;
    // The nesting depth of the alternatives (`A() | B()`) an `as` at that depth names.
    let mut alt_level: Option<usize> = None;
    let mut pos = 0_usize;
    while let Some(&byte) = bytes.get(pos) {
        let ch = char::from(byte);
        if ch == '"' || ch == '\'' {
            pos = pattern
                .get(pos.saturating_add(1)..)
                .and_then(|rest| rest.find(ch))
                .map_or(bytes.len(), |end| pos.saturating_add(end).saturating_add(2));
            continue;
        }
        if !(ch.is_ascii_alphabetic() || ch == '_') {
            match ch {
                '(' | '[' | '{' => open.push(None),
                ')' | ']' | '}' => {
                    closed = open.pop().flatten().filter(|_| ch == ')');
                    alt_level = alt_level.filter(|level| *level <= open.len());
                }
                // Alternatives and a bare sequence test the subject for no one class.
                '|' | ',' => {
                    alternatives |= open.is_empty();
                    attr = None;
                    alt_level = (ch == '|').then_some(open.len());
                }
                _ => {}
            }
            pos = pos.saturating_add(1);
            continue;
        }
        let end = pattern
            .get(pos..)
            .and_then(|rest| {
                rest.find(|next: char| !(next.is_alphanumeric() || next == '_' || next == '.'))
            })
            .map_or(bytes.len(), |len| pos.saturating_add(len));
        let word = pattern.get(pos..end).unwrap_or_default();
        let next = pattern.get(end..).unwrap_or_default().trim_start();
        pos = end;
        if next.starts_with(['"', '\'']) {
            // A string prefix (`b"..."`).
            continue;
        }
        if word == "as" {
            after_as = true;
            continue;
        }
        if next.starts_with('(') {
            // A class pattern: the whole pattern's class when it opens at the top level.
            if open.is_empty() && out.class.is_none() && out.names.is_empty() {
                out.class = Some(word.to_owned());
            }
            pos = pattern.len().saturating_sub(next.len()).saturating_add(1);
            open.push(Some(word.to_owned()));
            continue;
        }
        if next.starts_with('=') && !next.starts_with("==") {
            attr = Some(word.to_owned());
            continue;
        }
        if matches!(word, "_" | "None" | "True" | "False") || word.contains('.') {
            after_as = false;
            continue;
        }
        let class = if after_as && alt_level != Some(open.len()) {
            closed.take()
        } else {
            None
        };
        // Only an attribute of the subject's own class pattern reads the subject.
        let read = attr.take().filter(|_| open.len() == 1 && !after_as);
        out.names.push((word.to_owned(), class, read));
        after_as = false;
    }
    if alternatives {
        out.class = None;
        for capture in &mut out.names {
            capture.2 = None;
        }
    }
    out
}

/// The part of `text` before the first top-level occurrence of the keyword `word` (outside
/// brackets and strings), or `None` when there is none.
fn split_top_level_word<'text>(text: &'text str, word: &str) -> Option<&'text str> {
    let mut depth = 0_u32;
    let mut quote: Option<char> = None;
    let mut prev = ' ';
    for (idx, ch) in text.char_indices() {
        if let Some(open) = quote {
            if ch == open {
                quote = None;
            }
        } else if ch == '"' || ch == '\'' {
            quote = Some(ch);
        } else if matches!(ch, '(' | '[' | '{') {
            depth = depth.saturating_add(1);
        } else if matches!(ch, ')' | ']' | '}') {
            depth = depth.saturating_sub(1);
        } else if depth == 0
            && prev.is_whitespace()
            && text.get(idx..).is_some_and(|rest| {
                rest.strip_prefix(word)
                    .is_some_and(|after| after.starts_with(char::is_whitespace))
            })
        {
            return text.get(..idx);
        } else {
            // Any other character is part of the pattern.
        }
        prev = ch;
    }
    None
}

/// The type `super().method()` reaches past a class's workspace bases: the builtin class it
/// lists as a base (`builtins.dict`), or `builtins.object` for a method `object` declares
/// (`__init__`), which runs no workspace code. Any other method `object` lacks belongs to a
/// class the file cannot see (a cooperative mixin's next class), so the receiver is untyped.
fn super_floor(builtin_base: Option<&str>, method: &str) -> String {
    builtin_base.map_or_else(
        || {
            if is_object_method(method) {
                "builtins.object".to_owned()
            } else {
                "object".to_owned()
            }
        },
        |base| format!("builtins.{base}"),
    )
}

/// Returns the last dotted segment (`typing.Optional` -> `Optional`).
fn last_segment(text: &str) -> &str {
    text.rsplit('.').next().unwrap_or(text).trim()
}

/// Whether a cleaned annotation is `typing.Self`: bare, or through a module (`te.Self`,
/// `typing_extensions.Self`), as typing wrappers are matched by their last segment.
fn is_self_annotation(written: &str) -> bool {
    written == "Self" || written.strip_suffix(".Self").is_some_and(is_dotted_name)
}

/// Reduces an annotation to the receiver type it denotes.
///
/// Unwraps `Optional[T]`, `Annotated[T, ...]`, `T | None`, `Union[T, None]`, and quoted
/// forward references. Returns `None` for `None`, and for unions of several types.
fn clean_annotation(raw: &str) -> Option<String> {
    let text = unquote(strip_outer_parens(unquote(raw)));
    if text.is_empty() || text == "None" {
        return None;
    }
    let union: Vec<&str> = split_top_level(text, '|')
        .into_iter()
        .filter(|part| *part != "None")
        .collect();
    if union.len() > 1 {
        return None;
    }
    let single = union.first().copied().unwrap_or(text);
    if single != text {
        return clean_annotation(single);
    }
    if let Some((head, inner)) = split_generic(text) {
        let head_name = last_segment(head);
        if TRANSPARENT_WRAPPERS.contains(&head_name) {
            return clean_annotation(inner);
        }
        if head_name == "Callable" {
            let parts = split_top_level(inner, ',');
            let params_prefix = parts
                .first()
                .and_then(|raw_params| {
                    let trimmed = raw_params.trim();
                    let list_inner = trimmed.strip_prefix('[')?.strip_suffix(']')?;
                    let cleaned_params: Vec<String> = split_top_level(list_inner, ',')
                        .into_iter()
                        .map(|param_ty| {
                            clean_annotation(param_ty)
                                .filter(|ty| !is_dynamic_annotation(ty))
                                .unwrap_or_else(|| "_".to_owned())
                        })
                        .collect();
                    if cleaned_params.is_empty()
                        || cleaned_params.iter().all(|param_ty| param_ty == "_")
                    {
                        None
                    } else {
                        Some(format!("func({})", cleaned_params.join(", ")))
                    }
                })
                .unwrap_or_else(|| CALLABLE_TYPE.to_owned());
            let ret = parts
                .get(1)
                .and_then(|part| clean_annotation(part))
                .filter(|ty| !is_dynamic_annotation(ty));
            return Some(ret.map_or_else(
                || params_prefix.clone(),
                |ty| format!("{params_prefix} -> {ty}"),
            ));
        }
        if head_name == "Annotated" {
            return split_top_level(inner, ',')
                .first()
                .and_then(|first| clean_annotation(first));
        }
        if head_name == "Literal" {
            return Some(literal_annotation_type(inner));
        }
        if matches!(head_name, "tuple" | "Tuple") {
            let parts = split_top_level(inner, ',');
            if let [first, "..."] = parts.as_slice()
                && let Some(elem) = clean_annotation(first)
            {
                return Some(format!("list[{elem}]"));
            }
        }
        if let Some(builtin) = builtin_container(head_name) {
            return clean_annotation(&format!("{builtin}[{inner}]"));
        }
        if head_name == "Union" {
            let members: Vec<&str> = split_top_level(inner, ',')
                .into_iter()
                .filter(|part| *part != "None")
                .collect();
            return match members.as_slice() {
                [only] => clean_annotation(only),
                _ => None,
            };
        }
    }
    if last_segment(text) == "Callable" {
        return Some(CALLABLE_TYPE.to_owned());
    }
    // Forward references nested in generic arguments (`List['Field']`) name the same type as
    // the bare name; only a `Literal[...]` argument is a real string.
    if text.contains(['\'', '"']) && !text.contains("Literal[") {
        return Some(text.replace(['\'', '"'], ""));
    }
    Some(text.to_owned())
}

/// Returns the narrowed target type `T` when `raw` is a `TypeGuard[T]` or `TypeIs[T]`
/// annotation (including `typing.TypeGuard[T]`, `typing_extensions.TypeIs[T]`).
fn type_guard_target(raw: &str) -> Option<String> {
    let trimmed = unquote(strip_outer_parens(unquote(raw)));
    let (head, inner) = split_generic(trimmed)?;
    if !matches!(last_segment(head), "TypeGuard" | "TypeIs") {
        return None;
    }
    let cleaned = clean_annotation(inner)?;
    (!is_dynamic_annotation(&cleaned)).then_some(cleaned)
}

/// Returns the element type of an iterable annotation (`List[Foo]` -> `Foo`).
fn element_type(annotation: &str) -> Option<String> {
    let (head, inner) = split_generic(annotation)?;
    if !ELEMENT_CONTAINERS.contains(&last_segment(head)) {
        return None;
    }
    clean_annotation(split_top_level(inner, ',').first()?)
}

/// Returns the key type of a mapping annotation (`Dict[K, V]` -> `K`).
fn mapping_key_type(annotation: &str) -> Option<String> {
    let (head, inner) = split_generic(annotation)?;
    if !MAPPING_CONTAINERS.contains(&last_segment(head)) {
        return None;
    }
    clean_annotation(split_top_level(inner, ',').first()?)
}

/// Returns the value type of a mapping annotation (`Dict[K, V]` -> `V`).
fn mapping_value_type(annotation: &str) -> Option<String> {
    let (head, inner) = split_generic(annotation)?;
    if !MAPPING_CONTAINERS.contains(&last_segment(head)) {
        return None;
    }
    clean_annotation(split_top_level(inner, ',').get(1)?)
}

/// Collects every type name referenced by an annotation, skipping `Literal[...]` values
/// and `Annotated[...]` metadata.
fn type_references(raw: &str) -> Vec<String> {
    let mut out = Vec::new();
    collect_type_references(unquote(raw), &mut out);
    out
}

/// Recursive worker for [`type_references`].
fn collect_type_references(text: &str, out: &mut Vec<String>) {
    let trimmed = unquote(strip_outer_parens(unquote(text)));
    if trimmed.is_empty() {
        return;
    }
    let union = split_top_level(trimmed, '|');
    if union.len() > 1 {
        for part in union {
            collect_type_references(part, out);
        }
        return;
    }
    let list = split_top_level(trimmed, ',');
    if list.len() > 1 {
        for part in list {
            collect_type_references(part, out);
        }
        return;
    }
    if let Some(inner) = trimmed
        .strip_prefix('[')
        .and_then(|rest| rest.strip_suffix(']'))
    {
        collect_type_references(inner, out);
        return;
    }
    if let Some((head, inner)) = split_generic(trimmed) {
        let head_name = last_segment(head);
        match head_name {
            "Literal" => {}
            "Annotated" => {
                if let Some(first) = split_top_level(inner, ',').first() {
                    collect_type_references(first, out);
                }
            }
            _ => {
                push_type_name(head, out);
                collect_type_references(inner, out);
            }
        }
        return;
    }
    push_type_name(trimmed, out);
}

/// Pushes `name` if it is a plain (possibly dotted) identifier.
fn push_type_name(name: &str, out: &mut Vec<String>) {
    let trimmed = name.trim();
    let is_ident = !trimmed.is_empty()
        && trimmed
            .chars()
            .all(|ch| ch.is_alphanumeric() || ch == '_' || ch == '.')
        && !trimmed.starts_with(|ch: char| ch.is_ascii_digit());
    if is_ident && trimmed != "None" && !out.iter().any(|seen| seen == trimmed) {
        out.push(trimmed.to_owned());
    }
}

/// Whether a value annotated `ty` is an instance whose call runs `ty.__call__`: not a
/// `Callable`, a class object (`type[T]`), `Any` / `object`, or a builtin.
fn is_instance_type(ty: &str) -> bool {
    let head = type_head(ty);
    let last = head.rsplit('.').next().unwrap_or(head);
    !is_dynamic_annotation(ty)
        && !is_builtin_name(last)
        && !matches!(last, "Callable" | "Type" | "type" | "Union" | "Protocol")
        && last
            .trim_start_matches('_')
            .chars()
            .next()
            .is_some_and(char::is_uppercase)
}

/// Whether `text` is a plain dotted name (`Session`, `models.Session`).
fn is_dotted_name(text: &str) -> bool {
    !text.is_empty()
        && text.split('.').all(|part| {
            part.chars()
                .next()
                .is_some_and(|ch| ch.is_alphabetic() || ch == '_')
                && part.chars().all(|ch| ch.is_alphanumeric() || ch == '_')
        })
}

/// Whether an annotation names a class object: `type[T]` / `Type[T]`, possibly inside
/// `Optional[...]`, `ClassVar[...]` or a union.
fn is_class_object_annotation(annotation: &str) -> bool {
    let text = unquote(annotation);
    ["Type[", "type["].iter().any(|marker| {
        text.match_indices(marker).any(|(at, _)| {
            text.get(..at)
                .and_then(|before| before.chars().next_back())
                .is_none_or(|prev| !(prev.is_alphanumeric() || prev == '_'))
        })
    })
}

/// Whether an annotation is a type qualifier written with no type (`x: Final = Cache()`,
/// `count: ClassVar = 0`, `t.Final`): it declares nothing about the value, whose type is
/// then inferred from what is assigned, as for an unannotated name.
fn is_bare_qualifier(annotation: &str) -> bool {
    let text = unquote(strip_outer_parens(unquote(annotation)));
    is_dotted_name(text) && matches!(last_segment(text), "Final" | "ClassVar")
}

/// The type every value of a `Literal[...]` annotation has: the builtin type of its
/// literals (`Literal["a", "b"]` -> `str`), or the enum of its members
/// (`Literal[Color.RED]` -> `Color`). Values of several types say nothing a call could be
/// resolved on (`object`).
fn literal_annotation_type(inner: &str) -> String {
    let mut found: Option<&str> = None;
    for value in split_top_level(inner, ',') {
        let text = value.trim();
        let first = text.chars().next().unwrap_or(' ');
        let ty = if text.contains(['"', '\'']) {
            if text.starts_with(['b', 'B']) {
                "bytes"
            } else {
                "str"
            }
        } else if matches!(text, "True" | "False") {
            "bool"
        } else if first.is_ascii_digit() || first == '-' {
            "int"
        } else if let Some((owner, _)) = text.rsplit_once('.').filter(|_| is_dotted_name(text)) {
            owner
        } else {
            "object"
        };
        if found.is_some_and(|seen| seen != ty) {
            return "object".to_owned();
        }
        found = Some(ty);
    }
    found.unwrap_or("object").to_owned()
}

/// Returns whether an annotation is `Any` or `object` (also `Optional[Any]`), or a bare
/// `type` (any class object at all): such a value can be anything, so a method call on it
/// must not resolve to the `typing` module or to the builtin class.
fn is_dynamic_annotation(annotation: &str) -> bool {
    let cleaned = clean_annotation(annotation).unwrap_or_else(|| annotation.trim().to_owned());
    let head = cleaned.rsplit('.').next().unwrap_or(&cleaned);
    matches!(head, "Any" | "object" | "type" | "Type")
}

/// Builds the binding for an annotated name: the cleaned receiver type, or the raw text.
fn annotation_binding(annotation: &str) -> BindingSource {
    BindingSource::ExplicitType {
        type_name: clean_annotation(annotation).unwrap_or_else(|| annotation.trim().to_owned()),
    }
}

/// Qualifies the names of `ctx`'s nested classes in a class-body annotation: the class body
/// sees `Config` of `class Config` defined in it, which is named `Outer.Config`.
fn qualify_nested(annotation: &str, ctx: &ClassCtx) -> String {
    if ctx.nested_classes.is_empty() {
        return annotation.to_owned();
    }
    let mut out = String::with_capacity(annotation.len());
    let mut word = String::new();
    let mut after_dot = false;
    let flush = |pending: &mut String, text: &mut String, qualified: bool| {
        if !qualified && ctx.nested_classes.contains(pending.as_str()) {
            text.push_str(&ctx.name);
            text.push('.');
        }
        text.push_str(pending);
        pending.clear();
    };
    for ch in annotation.chars() {
        if ch.is_alphanumeric() || ch == '_' {
            word.push(ch);
            continue;
        }
        flush(&mut word, &mut out, after_dot);
        after_dot = ch == '.';
        out.push(ch);
    }
    flush(&mut word, &mut out, after_dot);
    out
}

#[cfg(test)]
mod tests {
    use alloc::collections::BTreeSet;

    use uhdiff_hir::edge::PossibleReason;
    use uhdiff_hir::hir::{self, BindingSource, CallableKind, TypeKind, Visibility};

    use super::{FIXTURE_MARKER, clean_annotation, element_type, file, type_references};

    #[test]
    fn extracts_python_imports_classes_methods_bindings_and_calls() {
        let source = concat!(
            "import os\n",
            "from pathlib import Path as P\n",
            "\n",
            "class Service(BaseService):\n",
            "    def __init__(self, store: Store):\n",
            "        self.store = store\n",
            "\n",
            "    def run(self, items: list[Item]) -> int:\n",
            "        client = make_client()\n",
            "        for item in items:\n",
            "            client.send(item)\n",
            "        return 0\n",
        );

        let hir = file(source).expect("valid Python should extract");

        assert_eq!(hir.imports.len(), 2);
        assert_eq!(hir.imports[0].path, "os");
        assert_eq!(hir.imports[1].path, "pathlib");
        assert_eq!(hir.imports[1].symbol.as_deref(), Some("Path"));
        assert_eq!(hir.imports[1].alias.as_deref(), Some("P"));

        assert_eq!(hir.types.len(), 1);
        assert_eq!(hir.types[0].kind, TypeKind::Class);
        assert_eq!(hir.types[0].fields[0].type_name, "BaseService");
        assert!(
            hir.types[0]
                .fields
                .iter()
                .any(|field| field.name.as_deref() == Some("store") && field.type_name == "Store")
        );

        assert_eq!(hir.callables.len(), 2);
        assert_eq!(hir.callables[0].kind, CallableKind::Constructor);
        assert_eq!(hir.callables[1].kind, CallableKind::Method);
        assert_eq!(hir.callables[1].return_types, ["int"]);

        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "client"
                && binding.source
                    == BindingSource::CallReturn {
                        expr: "make_client()".to_owned(),
                        return_index: 0,
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "item"
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "Item".to_owned(),
                    }
        }));
        assert!(
            hir.calls.iter().any(|call| {
                call.qualifier.as_deref() == Some("client") && call.callee == "send"
            })
        );
    }

    #[test]
    fn records_class_value_references_and_alias_forms() {
        let source = concat!(
            "from .wrappers import Response\n",
            "from .models import HTTPBase as HTTPBaseModel\n",
            "\n",
            "HeaderValue = str | list[str]\n",
            "Scheme = APIKey | OAuth2\n",
            "Setup = t.Callable[[State], None]\n",
            "Models = set[Model]\n",
            "Flags = Perm.READ | Perm.WRITE\n",
            "\n",
            "class Session:\n",
            "    session_class = SecureSession\n",
            "    testing = ConfigAttribute[bool](\"TESTING\")\n",
            "    name = \"session\"\n",
            "\n",
            "    def __init__(self):\n",
            "        self.model = HTTPBaseModel()\n",
        );
        let hir = file(source).expect("valid Python should extract");
        let aliases: Vec<&str> = hir
            .types
            .iter()
            .filter(|decl| decl.kind == TypeKind::Alias)
            .map(|decl| decl.name.as_str())
            .collect();
        assert_eq!(aliases, ["HeaderValue", "Scheme", "Setup", "Models"]);
        let session = hir
            .types
            .iter()
            .find(|decl| decl.name == "Session")
            .expect("class Session");
        let fields: Vec<(Option<&str>, &str)> = session
            .fields
            .iter()
            .map(|field| (field.name.as_deref(), field.type_name.as_str()))
            .collect();
        assert_eq!(
            fields,
            [
                (Some("session_class[SecureSession]"), "SecureSession"),
                (Some("testing[ConfigAttribute]"), "ConfigAttribute"),
                (Some("model"), "HTTPBaseModel"),
            ]
        );
    }

    #[test]
    fn lowers_import_paths_to_dotted_modules() {
        let source = concat!(
            "import a.b.c\n",
            "from web.routing import APIRouter, get_route\n",
            "from web import routing\n",
            "from . import utils\n",
            "from .models import Response\n",
            "from .compat import urlparse\n",
            "from .. import sub\n",
            "sub.run()\n",
        );
        let hir = file(source).expect("valid Python should extract");
        let paths: Vec<(&str, Option<&str>, Option<&str>)> = hir
            .imports
            .iter()
            .map(|imp| {
                (
                    imp.path.as_str(),
                    imp.symbol.as_deref(),
                    imp.alias.as_deref(),
                )
            })
            .collect();
        assert_eq!(
            paths,
            [
                ("a", None, None),
                ("a.b.c", None, Some("a.b.c")),
                ("web.routing", Some("APIRouter"), None),
                ("web.routing", Some("get_route"), None),
                ("web", Some("routing"), None),
                (".", Some("utils"), None),
                (".models", Some("Response"), None),
                (".compat", Some("urlparse"), None),
                ("..sub", None, Some("sub")),
            ]
        );
    }

    #[test]
    fn parameters_and_local_imports_shadow_module_defs() {
        let source = concat!(
            "def prompt(t):\n",
            "    return t\n",
            "def g(x):\n",
            "    return x\n",
            "def hidden(prompt: str):\n",
            "    return g(prompt)\n",
            "def scoped(prompt: Annotated[str, g(prompt)]):\n",
            "    return prompt\n",
            "def get_pager():\n",
            "    from .impl import get_pager\n",
            "    return get_pager()\n",
        );
        let hir = file(source).expect("valid Python should extract");
        let mut calls: Vec<(&str, u32)> = hir
            .calls
            .iter()
            .map(|call| (call.callee.as_str(), call.span.start_line))
            .collect();
        calls.sort_unstable();
        // `hidden`'s annotated `prompt` is the parameter; `scoped`'s annotation is evaluated
        // outside the body and names the function; the lazy import hides the module's
        // `get_pager`, so the call is the imported one, which the core binds by the import's
        // place in the body.
        assert_eq!(
            calls,
            [("g", 6), ("g", 7), ("get_pager", 11), ("prompt", 7)]
        );
    }

    #[test]
    fn unannotated_fields_carry_their_one_assigned_call() {
        let source = concat!(
            "class Portal:\n",
            "    def __init__(self, make):\n",
            "        self.group = create_task_group()\n",
            "        self.theme = Syntax.get_theme('x')\n",
            "        self.lazy = None\n",
            "        self.param = make()\n",
            "        self.own = self.build()\n",
            "        self.mixed = first()\n",
            "    def start(self):\n",
            "        self.lazy = later()\n",
            "        self.mixed = second()\n",
        );
        let hir = file(source).expect("valid Python should extract");
        let mut values: Vec<(&str, &BindingSource)> = hir.types[0]
            .fields
            .iter()
            .filter_map(|field| Some((field.name.as_deref()?, field.value.as_ref()?)))
            .collect();
        values.sort_unstable_by_key(|(name, _)| *name);
        let call = |expr: &str| BindingSource::CallReturn {
            expr: expr.to_owned(),
            return_index: 0,
        };
        // A parameter or receiver call cannot be typed outside the method, and an attribute
        // assigned two different calls has no one value; `None` is lazy initialisation.
        assert_eq!(
            values,
            [
                ("group", &call("create_task_group()")),
                ("lazy", &call("later()")),
                ("theme", &call("Syntax.get_theme('x')")),
            ]
        );
    }

    #[test]
    fn keeps_relative_glob_imports_as_dotted_specs() {
        // Package `__init__.py` files often re-export their API with `from ._client import *`.
        let source = concat!(
            "from os.path import *\n",
            "from ._client import *\n",
            "from .. import *\n",
        );
        let hir = file(source).expect("valid Python should extract");
        let globs: Vec<(&str, bool)> = hir
            .imports
            .iter()
            .map(|imp| (imp.path.as_str(), imp.is_glob))
            .collect();
        assert_eq!(globs, [("os/path", true), ("._client", true), ("..", true)]);
    }

    #[test]
    fn attributes_decorators_defaults_and_nested_defs() {
        let source = concat!(
            "from web import WebApp, Depends\n",
            "from . import utils\n",
            "app = WebApp()\n",
            "def dep():\n",
            "    return 1\n",
            "@app.get('/')\n",
            "@staticmethod\n",
            "def read(x=Depends(dep)):\n",
            "    def inner():\n",
            "        utils.helper()\n",
            "    inner()\n",
            "    print(x)\n",
            "    x()\n",
        );
        let hir = file(source).expect("valid Python should extract");
        let names: Vec<&str> = hir
            .callables
            .iter()
            .map(|callable| callable.name.as_str())
            .collect();
        // `app = WebApp()` runs at import: the module's synthetic initializer holds it.
        assert_eq!(names, ["dep", "read", "read.inner", "module-init"]);
        let calls: Vec<(Option<&str>, &str, Option<usize>)> = hir
            .calls
            .iter()
            .map(|call| {
                (
                    call.qualifier.as_deref(),
                    call.callee.as_str(),
                    call.enclosing_callable,
                )
            })
            .collect();
        assert_eq!(
            calls,
            [
                (None, "dep", Some(1)),
                (None, "read.inner", Some(1)),
                // Calling the untyped parameter `x` is a call site of unknown target (the
                // resolver reports it), never dropped: its default is no type.
                (Some("x"), "__call__", Some(1)),
                (Some("utils"), "helper", Some(2)),
                (None, "WebApp", Some(3)),
                // The decorator and the default run when the `def` statement does, at import.
                (Some("app"), "get", Some(3)),
                // `@app.get('/')` is handed `read`: a function reference of the initializer.
                (None, "read", Some(3)),
                (None, "Depends", Some(3)),
                (None, "dep", Some(3)),
            ]
        );
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "app"
                && binding.enclosing_callable.is_none()
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "WebApp".to_owned(),
                    }
        }));
    }

    #[test]
    fn marks_properties_statics_arity_visibility_and_property_reads() {
        let source = concat!(
            "class A:\n",
            "    @property\n",
            "    def name(self):\n",
            "        return 1\n",
            "    @name.setter\n",
            "    def name(self, value):\n",
            "        pass\n",
            "    @staticmethod\n",
            "    def make(*args: int, **kw):\n",
            "        pass\n",
            "    def run(self, a, b=1, *, c=2):\n",
            "        self.name = 3\n",
            "        x = self.name\n",
            "        y = A.name\n",
            "        del self.name\n",
            "        self._helper(a, *a)\n",
            "        return self.make(a, b=2)\n",
            "    def _helper(self):\n",
            "        pass\n",
        );
        let hir = file(source).expect("valid Python should extract");
        let flags: Vec<(&str, bool, bool, bool, u32, Visibility)> = hir
            .callables
            .iter()
            .map(|callable| {
                (
                    callable.name.as_str(),
                    callable.is_property,
                    callable.is_static,
                    callable.is_variadic,
                    callable.optional_params,
                    callable.visibility,
                )
            })
            .collect();
        assert_eq!(
            flags,
            [
                ("name", true, false, false, 0, Visibility::Public),
                ("name", true, false, false, 0, Visibility::Public),
                ("make", false, false, true, 0, Visibility::Public),
                ("run", false, false, false, 2, Visibility::Public),
                ("_helper", false, false, false, 0, Visibility::Module),
            ]
        );
        let calls: Vec<(&str, &str, bool, Option<u32>)> = hir
            .calls
            .iter()
            .map(|call| {
                (
                    call.qualifier.as_deref().unwrap_or_default(),
                    call.callee.as_str(),
                    call.is_property_access,
                    call.arg_count,
                )
            })
            .collect();
        assert_eq!(
            calls,
            [
                ("self", "name", true, Some(1)),
                ("self", "name", true, Some(0)),
                ("self", "_helper", false, None),
                // `*a` iterates `a` (PY4-1).
                ("a", "#__iter__>__next__,__getitem__", false, None),
                ("self", "make", false, Some(2)),
            ]
        );
    }

    #[test]
    fn types_receivers_from_super_fields_and_annotations() {
        let source = concat!(
            "class Child(Generic[T], Base):\n",
            "    name: Optional[List['Item']] = None\n",
            "    def __init__(self, router: Annotated[Router, Doc('x')]) -> None:\n",
            "        super().__init__()\n",
            "        self.router = router\n",
            "        self.cache = Cache()\n",
        );
        let hir = file(source).expect("valid Python should extract");
        let fields: Vec<(Option<&str>, &str)> = hir.types[0]
            .fields
            .iter()
            .map(|field| (field.name.as_deref(), field.type_name.as_str()))
            .collect();
        assert_eq!(hir.types[0].type_params, ["T"]);
        assert_eq!(
            fields,
            [
                (None, "Base"),
                (Some("name"), "list[Item]"),
                (Some("name[Item]"), "Item"),
                (Some("router"), "Router"),
                (Some("cache"), "Cache"),
            ]
        );
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "super()"
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "Base".to_owned(),
                    }
        }));
        assert!(
            hir.calls
                .iter()
                .any(|call| call.qualifier.as_deref() == Some("super()")
                    && call.callee == "__init__")
        );
    }

    #[test]
    fn types_fields_from_constructors_locals_and_method_returns() {
        let source = concat!(
            "from ._urls import URL\n",
            "\n",
            "class Client:\n",
            "    def __init__(self, url: str, conv: object, flag: bool):\n",
            "        converter = Converter(conv)\n",
            "        self._converter = converter\n",
            "        self._url = URL(url) if flag else URL('x')\n",
            "        self._pool = self._make_pool()\n",
            "        self.items: list[C] = []\n",
            "\n",
            "    def _make_pool(self) -> Pool:\n",
            "        return Pool()\n",
            "\n",
            "    @overload\n",
            "    def get(self, key: int) -> int: ...\n",
            "    def get(self, key):\n",
            "        return key\n",
        );

        let hir = file(source).expect("valid Python should extract");

        assert_eq!(hir.imports[0].symbol.as_deref(), Some("URL"));
        let field_type = |name: &str| {
            hir.types[0]
                .fields
                .iter()
                .find(|field| field.name.as_deref() == Some(name))
                .map(|field| field.type_name.clone())
        };
        assert_eq!(field_type("_converter").as_deref(), Some("Converter"));
        assert_eq!(field_type("_url").as_deref(), Some("URL"));
        assert_eq!(field_type("_pool").as_deref(), Some("Pool"));
        assert_eq!(field_type("items[C]").as_deref(), Some("C"));

        let bodies: Vec<bool> = hir
            .callables
            .iter()
            .filter(|callable| callable.name == "get")
            .map(|callable| callable.has_body)
            .collect();
        assert_eq!(bodies, [true]);
    }

    #[test]
    fn overload_stubs_own_no_calls() {
        let source = concat!(
            "@transform(fields=(make(),))\n",
            "@overload\n",
            "def dataclass(x: int = build()) -> int: ...\n",
            "@transform(fields=(make(),))\n",
            "def dataclass(x):\n",
            "    return x\n",
        );

        let hir = file(source).expect("valid Python should extract");

        let defs: Vec<_> = hir
            .callables
            .iter()
            .filter(|callable| callable.name == "dataclass")
            .collect();
        assert_eq!(defs.len(), 1);
        assert!(defs[0].has_body);
        // The stub is no node, yet its `def` statement runs at import: its decorators and
        // defaults are the module initializer's calls, as the implementation's are.
        let init = hir
            .callables
            .iter()
            .position(|callable| callable.is_initializer);
        assert!(init.is_some());
        for callee in ["build", "transform", "make"] {
            assert!(hir.calls.iter().any(|call| call.callee == callee));
            assert!(
                hir.calls
                    .iter()
                    .filter(|call| call.callee == callee)
                    .all(|call| call.enclosing_callable == init)
            );
        }
    }

    #[test]
    fn a_comprehension_target_is_declared_from_the_comprehension_start() {
        let source = concat!(
            "def run(ps: List[P], d: Dict[str, P]):\n",
            "    a = [p.f() for p in ps]\n",
            "    b = {k: v.f() for k, v in d.items()}\n",
            "    for q in ps:\n",
            "        q.f()\n",
        );
        let hir = file(source).expect("valid Python should extract");
        let start_of = |name: &str| {
            hir.bindings
                .iter()
                .find(|binding| binding.name == name)
                .map(|binding| binding.span.start_byte)
        };
        let at = |text: &str| {
            u32::try_from(source.find(text).expect("text in source")).expect("small source")
        };
        // `[p.f() for p in ps]` reads `p` in the element written before its `for`.
        assert_eq!(start_of("p"), Some(at("[p.f()")));
        assert_eq!(start_of("k"), Some(at("{k: v")));
        assert_eq!(start_of("v"), Some(at("{k: v")));
        // A `for` statement's target is declared at the statement.
        assert_eq!(start_of("q"), Some(at("for q")));
    }

    #[test]
    fn binds_pairs_optionals_and_skips_any() {
        let source = concat!(
            "from typing import Any, Dict\n",
            "def run(d: Dict[str, F], other: Any, xs: List['F']):\n",
            "    for k, v in d.items():\n",
            "        v.go()\n",
            "    for i, x in enumerate(xs):\n",
            "        x.go()\n",
            "    y = F() if d else None\n",
            "    other.go()\n",
        );

        let hir = file(source).expect("valid Python should extract");

        let source_of = |name: &str| {
            hir.bindings
                .iter()
                .find(|binding| binding.name == name)
                .map(|binding| binding.source.clone())
        };
        let elem = |collection: &str| {
            Some(BindingSource::CollectionElem {
                collection: collection.to_owned(),
            })
        };
        let typed = |type_name: &str| {
            Some(BindingSource::ExplicitType {
                type_name: type_name.to_owned(),
            })
        };
        assert_eq!(source_of("d"), typed("dict[str, F]"));
        assert_eq!(source_of("xs"), typed("list[F]"));
        assert_eq!(source_of("k"), elem("d.keys()"));
        assert_eq!(source_of("v"), elem("d.values()"));
        assert_eq!(source_of("x"), elem("xs"));
        assert_eq!(source_of("i"), None);
        assert_eq!(source_of("y"), typed("F"));
        // `other: Any` types nothing: an untyped local (`""`) that only shadows.
        assert_eq!(source_of("other"), typed(""));
    }

    #[test]
    fn binds_type_vars_subscripts_copies_and_and_narrowing() {
        let source = concat!(
            "from typing import TypeVar\n",
            "B = TypeVar('B', bound='Base')\n",
            "T = TypeVar('T')\n",
            "def run(b: B, t: T, xs: list[F], n: Base):\n",
            "    for c in list(xs):\n",
            "        c.go()\n",
            "    e = xs[0]\n",
            "    s = xs[1:]\n",
            "    ok = isinstance(n, Leaf) and n.lf()\n",
        );

        let hir = file(source).expect("valid Python should extract");

        let sources_of = |name: &str| {
            hir.bindings
                .iter()
                .filter(|binding| binding.name == name)
                .map(|binding| binding.source.clone())
                .collect::<Vec<_>>()
        };
        let typed = |type_name: &str| BindingSource::ExplicitType {
            type_name: type_name.to_owned(),
        };
        let run = hir
            .callables
            .iter()
            .find(|callable| callable.name == "run")
            .expect("run is lowered");
        assert_eq!(run.type_params, vec!["B".to_owned(), "T".to_owned()]);
        assert_eq!(sources_of("b"), vec![typed("Base")]);
        // An unbounded `TypeVar` parameter types nothing: an untyped local that only shadows.
        assert_eq!(sources_of("t"), vec![typed("")]);
        assert_eq!(sources_of("c"), vec![typed("F")]);
        assert_eq!(
            sources_of("e"),
            vec![BindingSource::CollectionElem {
                collection: "xs".to_owned()
            }]
        );
        assert_eq!(
            sources_of("s"),
            vec![BindingSource::Alias {
                target: "xs".to_owned()
            }]
        );
        assert_eq!(sources_of("n"), vec![typed("Base"), typed("Leaf")]);
    }

    #[test]
    fn names_nested_classes_and_types_properties_as_fields() {
        let source = concat!(
            "class Settings:\n",
            "    class Config(Base):\n",
            "        def prepare(cls): pass\n",
            "    __config__: ClassVar[Type[Config]]\n",
            "    other: mod.Config\n",
            "    @property\n",
            "    def color(self) -> Color | None: pass\n",
            "    @property\n",
            "    def raw(self) -> Any: pass\n",
        );

        let hir = file(source).expect("valid Python should extract");

        let types: Vec<&str> = hir.types.iter().map(|decl| decl.name.as_str()).collect();
        assert_eq!(types, vec!["Settings", "Settings.Config"]);
        assert!(
            hir.callables
                .iter()
                .any(|callable| callable.owner_type.as_deref() == Some("Settings.Config"))
        );
        let settings = hir.types.first().expect("Settings is lowered");
        let field_type = |name: &str| {
            settings
                .fields
                .iter()
                .find(|field| field.name.as_deref() == Some(name))
                .map(|field| field.type_name.as_str())
        };
        assert_eq!(field_type("__config__"), Some("Settings.Config"));
        assert_eq!(field_type("other"), Some("mod.Config"));
        assert_eq!(field_type("color"), Some("Color"));
        assert_eq!(field_type("raw"), None);
    }

    #[test]
    fn lowers_definitions_in_else_and_except_bodies() {
        let source = concat!(
            "import sys\n",
            "if sys.platform == 'win32':\n",
            "    def getch(): pass\n",
            "else:\n",
            "    def getch(): pass\n",
            "try:\n",
            "    from fast import speedup\n",
            "except ImportError:\n",
            "    def speedup(): pass\n",
        );

        let hir = file(source).expect("valid Python should extract");

        let lines: Vec<(&str, u32)> = hir
            .callables
            .iter()
            .map(|callable| (callable.name.as_str(), callable.span.start_line))
            .collect();
        assert_eq!(lines, [("getch", 3), ("getch", 5), ("speedup", 9)]);
    }

    #[test]
    fn lowers_receiver_class_and_narrowed_calls() {
        let source = concat!(
            "class URL(Base):\n",
            "    def __init__(self, url=None):\n",
            "        if isinstance(url, URL) and url:\n",
            "            url.copy()\n",
            "        Base.setup(self, url)\n",
            "        Other.setup(self, url)\n",
            "        self.prop = url\n",
            "        send(self, wrapper=self.copy)\n",
            "    @classmethod\n",
            "    def make(cls):\n",
            "        return cls()\n",
            "    def copy(self): pass\n",
        );

        let hir = file(source).expect("valid Python should extract");

        let calls: Vec<(Option<&str>, &str, Option<u32>, bool)> = hir
            .calls
            .iter()
            .map(|call| {
                (
                    call.qualifier.as_deref(),
                    call.callee.as_str(),
                    call.arg_count,
                    call.is_property_access,
                )
            })
            .collect();
        assert!(!calls.contains(&(None, "URL", None, false)), "{calls:?}");
        assert!(calls.contains(&(Some("Base"), "setup", Some(1), false)));
        assert!(calls.contains(&(Some("Other"), "setup", Some(2), false)));
        assert!(calls.contains(&(Some("self"), "prop", Some(1), true)));
        assert!(calls.contains(&(Some("self"), "copy", None, false)));
        assert!(calls.contains(&(None, "URL", Some(0), false)));
        let narrowed = hir.bindings.iter().any(|binding| {
            binding.name == "url"
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "URL".to_owned(),
                    }
        });
        assert!(narrowed);
    }

    #[test]
    fn lowers_protocols_as_interfaces_with_stub_requirements() {
        let source = concat!(
            "from typing import Protocol\n",
            "import abc\n",
            "class Readable(Protocol):\n",
            "    def read(self) -> bytes: ...\n",
            "    def readall(self) -> bytes:\n",
            "        return self.read()\n",
            "class Base(abc.ABC):\n",
            "    @abc.abstractmethod\n",
            "    def run(self):\n",
            "        \"\"\"Runs.\"\"\"\n",
            "        raise NotImplementedError\n",
            "    def stop(self):\n",
            "        pass\n",
        );

        let hir = file(source).expect("valid Python should extract");

        let kinds: Vec<TypeKind> = hir.types.iter().map(|decl| decl.kind).collect();
        assert_eq!(kinds, [TypeKind::Interface, TypeKind::Class]);
        let bodies: Vec<(&str, bool)> = hir
            .callables
            .iter()
            .map(|callable| (callable.name.as_str(), callable.has_body))
            .collect();
        assert_eq!(
            bodies,
            [
                ("read", false),
                ("readall", true),
                ("run", false),
                ("stop", true)
            ]
        );
    }

    #[test]
    fn cleans_annotations() {
        assert_eq!(clean_annotation("Optional[Foo]").as_deref(), Some("Foo"));
        assert_eq!(clean_annotation("Foo | None").as_deref(), Some("Foo"));
        assert_eq!(
            clean_annotation("Annotated[Foo, Depends(x)]").as_deref(),
            Some("Foo")
        );
        assert_eq!(clean_annotation("'mod.Foo'").as_deref(), Some("mod.Foo"));
        assert_eq!(clean_annotation("Union[A, B]"), None);
        assert_eq!(element_type("Sequence[Foo]").as_deref(), Some("Foo"));
        assert_eq!(
            type_references("Dict[str, Union[A, 'B']] | Literal['x']"),
            ["Dict", "str", "Union", "A", "B"]
        );
        assert_eq!(
            type_references("Union[\"URL\", str, \"Proxy\"]"),
            ["Union", "URL", "str", "Proxy"]
        );
    }

    #[test]
    fn wrapped_calls_and_conditional_function_values_bind_alternatives() {
        let source = concat!(
            "@cli.command()\n",
            "def main(x):\n",
            "    pass\n",
            "\n",
            "def rev(x):\n",
            "    pass\n",
            "\n",
            "def fwd(x):\n",
            "    pass\n",
            "\n",
            "def run(r):\n",
            "    main()\n",
            "    op = cast(Callable, rev if r else fwd)\n",
            "    op(1)\n",
        );

        let hir = file(source).expect("valid Python should extract");

        let targets = |name: &str| -> Vec<String> {
            hir.bindings
                .iter()
                .filter(|binding| binding.name == name)
                .filter_map(|binding| {
                    if let BindingSource::FunctionValue { target } = &binding.source {
                        Some(target.clone())
                    } else {
                        None
                    }
                })
                .collect()
        };
        assert_eq!(targets("main"), ["main"]);
        let wrapped = hir.bindings.iter().find(|binding| binding.name == "main");
        assert_eq!(
            wrapped.and_then(|binding| binding.possible),
            Some(PossibleReason::DecoratorWrapped)
        );
        assert_eq!(targets("op"), ["rev", "fwd"]);
        let main_call = hir.calls.iter().find(|call| call.callee == "main");
        assert_eq!(main_call.map(|call| call.arg_count), Some(None));
    }

    #[test]
    fn calling_a_local_bound_to_an_attribute_calls_the_member() {
        let source = concat!(
            "class C:\n",
            "    def run(self, cb, items):\n",
            "        advance = self.advance\n",
            "        advance(1)\n",
            "        cb = self.refresh\n",
            "        cb()\n",
            "        mixed = self.a\n",
            "        mixed = make()\n",
            "        mixed()\n",
            "        cls = self.factory\n",
            "        if cls is None:\n",
            "            from .testing import Client as cls\n",
            "        cls()\n",
            "        for each in items:\n",
            "            each = self.b\n",
            "            each()\n",
            "\n",
            "    def advance(self, n):\n",
            "        pass\n",
        );

        let hir = file(source).expect("valid Python should extract");

        let callees: Vec<&str> = hir.calls.iter().map(|call| call.callee.as_str()).collect();
        assert!(callees.contains(&"advance"), "{callees:?}");
        assert!(callees.contains(&"cls"), "{callees:?}");
        for dynamic in ["cb", "mixed", "each"] {
            assert!(!callees.contains(&dynamic), "{dynamic} in {callees:?}");
        }
    }

    #[test]
    fn getattr_with_a_callable_default_binds_it_as_an_alternative() {
        let source = concat!(
            "def fallback(x):\n",
            "    pass\n",
            "\n",
            "class C:\n",
            "    h: H\n",
            "\n",
            "    def run(self, record):\n",
            "        a = getattr(record, 'f', fallback)\n",
            "        b = getattr(record, 'g', self.h)\n",
            "        c = getattr(record, 'z', None)\n",
        );

        let hir = file(source).expect("valid Python should extract");

        let targets = |name: &str| -> Vec<String> {
            hir.bindings
                .iter()
                .filter(|binding| binding.name == name)
                .filter_map(|binding| {
                    if let BindingSource::FunctionValue { target } = &binding.source {
                        Some(target.clone())
                    } else {
                        None
                    }
                })
                .collect()
        };
        assert_eq!(targets("a"), ["fallback", "<closure>"]);
        assert_eq!(targets("b"), ["self.h.__call__", "<closure>"]);
        assert_eq!(targets("c"), Vec::<String>::new());
    }

    #[test]
    fn calls_on_typed_instances_run_dunder_call() {
        let source = concat!(
            "class C:\n",
            "    h: H\n",
            "    j: ClassVar[type[H]]\n",
            "\n",
            "    def __init__(self, k: Type[H]):\n",
            "        self.k = k\n",
            "\n",
            "    def run(self, g: G, f: Callable[[], None], t: \"type[G]\"):\n",
            "        g(1)\n",
            "        self.h(2)\n",
            "        f()\n",
            "        t()\n",
            "        self.j()\n",
            "        self.k()\n",
        );

        let hir = file(source).expect("valid Python should extract");

        let dunder: Vec<_> = hir
            .calls
            .iter()
            .filter(|call| call.callee == "__call__")
            .map(|call| call.qualifier.as_deref())
            .collect();
        assert_eq!(dunder, [Some("g"), Some("self.h")]);
    }

    #[test]
    fn context_manager_generator_returns_what_it_yields() {
        let source = concat!(
            "from contextlib import asynccontextmanager, contextmanager\n",
            "\n",
            "@contextmanager\n",
            "def opened() -> Iterator[Handle]:\n",
            "    yield Handle()\n",
            "\n",
            "@asynccontextmanager\n",
            "async def stream() -> typing.AsyncGenerator[Response, None]:\n",
            "    yield Response()\n",
            "\n",
            "def plain() -> Iterator[Handle]:\n",
            "    yield Handle()\n",
        );
        let hir = file(source).expect("valid Python should extract");
        let returns = |name: &str| {
            hir.callables
                .iter()
                .find(|callable| callable.name == name)
                .map(|callable| callable.return_types.clone())
        };
        assert_eq!(returns("opened"), Some(vec!["Handle".to_owned()]));
        assert_eq!(returns("stream"), Some(vec!["Response".to_owned()]));
        assert_eq!(returns("plain"), Some(vec!["Iterator[Handle]".to_owned()]));
    }

    #[test]
    fn returned_names_are_recorded_and_calls_through_call_results_are_emitted() {
        // Factory returning an inner callable bound via call result.
        let source = concat!(
            "def make(seq):\n",
            "    def inner(i):\n",
            "        return 0 <= i < len(seq)\n",
            "    return inner\n",
            "\n",
            "def pick(flag, obj):\n",
            "    if flag:\n",
            "        return (make if flag else obj.handler)\n",
            "    return None\n",
            "\n",
            "def opaque():\n",
            "    return lambda: 0\n",
            "\n",
            "def use(ctx):\n",
            "    valid = make([])\n",
            "    valid(0)\n",
            "    value = ctx.lookup()\n",
            "    value = ctx.default\n",
            "    value = value()\n",
            "    value()\n",
        );
        let hir = file(source).expect("valid Python should extract");
        let returned = |name: &str| -> Vec<(Option<String>, Option<String>)> {
            hir.callables
                .iter()
                .find(|callable| callable.name == name)
                .expect("the callable")
                .returned_values
                .iter()
                .map(|value| (value.qualifier.clone(), value.name.clone()))
                .collect()
        };
        assert_eq!(
            returned("make"),
            vec![(None, Some("make.inner".to_owned()))]
        );
        assert_eq!(
            returned("pick"),
            vec![
                (None, Some("make".to_owned())),
                (Some("obj".to_owned()), Some("handler".to_owned()))
            ]
        );
        // Only values no name reaches: nothing to resolve.
        assert_eq!(returned("opaque"), Vec::new());
        let bare: Vec<(&str, u32)> = hir
            .calls
            .iter()
            .filter(|call| call.qualifier.is_none())
            .map(|call| (call.callee.as_str(), call.span.start_line))
            .collect();
        assert!(bare.contains(&("valid", 16)), "{bare:?}");
        // `value` held a field's value first: a call through it stays dynamic.
        assert!(
            !bare.iter().any(|&(callee, _)| callee == "value"),
            "{bare:?}"
        );
    }

    #[test]
    fn a_binding_made_in_an_if_arm_excludes_its_sibling_arms() {
        let source = concat!(
            "def merge(jar: Jar, c):\n",
            "    if c:\n",
            "        jar = ReqJar()\n",
            "    elif c > 1:\n",
            "        jar.set_cookie(2)\n",
            "    else:\n",
            "        jar.set_cookie(1)\n",
            "    return jar\n",
        );
        let hir = file(source).expect("valid Python should extract");
        let assigned = hir
            .bindings
            .iter()
            .find(|binding| binding.name == "jar" && binding.span.start_line == 3)
            .expect("the arm's `jar` binding");
        let lines: Vec<(u32, u32)> = assigned
            .exclusive_with
            .iter()
            .map(|arm| (arm.start_line, arm.end_line))
            .collect();
        assert_eq!(lines, vec![(4, 5), (6, 7)]);
    }

    #[test]
    fn self_cls_and_conditional_values_carry_their_types() {
        // `Cache.read(...) -> Self`, `cls(...)` and `a if c else b` locals.
        let source = concat!(
            "class Cache:\n",
            "    @classmethod\n",
            "    def read(cls) -> Self:\n",
            "        made = cls()\n",
            "        return made\n",
            "    def copy(self) -> te.Self:\n",
            "        return self\n",
            "    def clone(self) -> 'typing_extensions.Self':\n",
            "        return self\n",
            "\n",
            "def show(c, fallback):\n",
            "    styled = (Cache() if c else fallback.make())\n",
            "    either = Cache() if c else None\n",
            "    styled = fallback.wrap(styled) if c else Cache()\n",
            "    styled = styled.wrap() if c else Cache()\n",
            "    fallback = fallback.next if c else Cache()\n",
            "    c = self.c if c else Cache()\n",
        );
        let hir = file(source).expect("valid Python should extract");
        let read = hir
            .callables
            .iter()
            .find(|callable| callable.name == "read");
        assert_eq!(
            read.map(|callable| callable.return_types.clone()),
            Some(vec!["Self".to_owned()])
        );
        // `def copy(self) -> te.Self` under `import typing_extensions as te`.
        for name in ["copy", "clone"] {
            let ret = hir
                .callables
                .iter()
                .find(|callable| callable.name == name)
                .map(|callable| callable.return_types.clone());
            assert_eq!(ret, Some(vec!["Self".to_owned()]), "{name}");
        }
        let sources = |name: &str| -> Vec<&BindingSource> {
            hir.bindings
                .iter()
                .filter(|binding| binding.name == name)
                .map(|binding| &binding.source)
                .collect()
        };
        let cache = BindingSource::ExplicitType {
            type_name: "Cache".to_owned(),
        };
        assert_eq!(sources("made"), [&cache]);
        let receiver_field = BindingSource::OrFallback {
            declared: Some("Cache".to_owned()),
            fallback: Box::new(BindingSource::FieldAccess {
                expr: "self.c".to_owned(),
            }),
        };
        // The untyped parameter `c` is an untyped local (`""`) before its rebinding.
        let untyped = BindingSource::ExplicitType {
            type_name: String::new(),
        };
        assert_eq!(sources("c"), [&untyped, &receiver_field]);
        // An arm reading the name it rebinds is still the core's to type: it reads the
        // binding before this one.
        let or_cache = |fallback: BindingSource| BindingSource::OrFallback {
            declared: Some("Cache".to_owned()),
            fallback: Box::new(fallback),
        };
        assert_eq!(
            sources("fallback"),
            [
                &untyped,
                &or_cache(BindingSource::FieldAccess {
                    expr: "fallback.next".to_owned(),
                })
            ]
        );
        assert_eq!(sources("either"), [&cache]);
        // The arm the file cannot type stays the core's to resolve, so calls on it are possible.
        let call = |expr: &str| BindingSource::CallReturn {
            expr: expr.to_owned(),
            return_index: 0,
        };
        assert_eq!(
            sources("styled"),
            [
                &or_cache(call("fallback.make()")),
                &or_cache(call("fallback.wrap(styled)")),
                &or_cache(call("styled.wrap()")),
            ]
        );
    }

    #[test]
    fn calling_a_class_object_constructs_its_one_class() {
        // `session_class = SecureCookieSession`,
        // `formatter_class: type[HelpFormatter] = HelpFormatter`, `tag_class: type[JSONTag]`.
        let source = concat!(
            "T = TypeVar('T', bound=Base)\n",
            "U = TypeVar('U')\n",
            "class Iface:\n",
            "    session_class = Session\n",
            "    provider_class: type[Base] = Default\n",
            "    plain_class: type[Base]\n",
            "    open_class: type[T]\n",
            "    unbounded_class: type[U]\n",
            "    swapped_class = Session\n",
            "    twice_class = Session\n",
            "    twice_class = Other\n",
            "    def open(self, kind: type[Base], any_kind: type[T], unb_kind: type[U]):\n",
            "        made = self.session_class()\n",
            "        self.provider_class()\n",
            "        self.plain_class()\n",
            "        self.open_class()\n",
            "        self.unbounded_class()\n",
            "        self.swapped_class()\n",
            "        self.twice_class()\n",
            "        kind()\n",
            "        any_kind()\n",
            "        unb_kind()\n",
            "    def swap(self):\n",
            "        self.swapped_class = Other\n",
            "def build(any_kind: type[T]):\n",
            "    def inner():\n",
            "        any_kind()\n",
        );
        let hir = file(source).expect("valid Python should extract");
        let calls: Vec<(&str, Option<&str>)> = hir
            .calls
            .iter()
            .map(|call| (call.callee.as_str(), call.qualifier.as_deref()))
            .collect();
        // The class-body value wins over the annotation; a bounded type variable constructs its
        // bound, while an unbounded type variable, a reassigned or a receiver-stored attribute
        // names no one class.
        assert_eq!(
            calls,
            [
                ("Session", None),
                ("Default", None),
                ("Base", None),
                ("Base", None),
                ("swapped_class", Some("self")),
                ("twice_class", Some("self")),
                ("Base", None),
                ("Base", None),
                ("__call__", Some("unb_kind")),
                // `self.swapped_class = Other` may run a property setter.
                ("swapped_class", Some("self")),
                ("Base", None),
                // `T` / `U = TypeVar(..)` run at import, in the module's initializer.
                ("TypeVar", None),
                ("TypeVar", None),
            ]
        );
        let made: Vec<&BindingSource> = hir
            .bindings
            .iter()
            .filter(|binding| binding.name == "made")
            .map(|binding| &binding.source)
            .collect();
        assert_eq!(
            made,
            [&BindingSource::ExplicitType {
                type_name: "Session".to_owned(),
            }]
        );
    }

    #[test]
    fn types_cast_path_join_and_type_of_expressions() {
        let source = concat!(
            "from contextlib import AsyncExitStack\n",
            "from pathlib import Path\n",
            "import typing\n",
            "\n",
            "def run(docs_path: Path, lang: str, count: int, field_info: FieldInfo, raw):\n",
            "    stack = cast(AsyncExitStack, raw)\n",
            "    fwd = typing.cast('AsyncExitStack', raw)\n",
            "    dyn = cast(typing.Any, raw)\n",
            "    banner = docs_path / 'agent-banner.md'\n",
            "    nested = Path('docs') / lang / 'index.md'\n",
            "    half = count / 2\n",
            "    (docs_path / 'missing-translation.md').read_text()\n",
            "    (docs_path / lang).parent.mkdir()\n",
            "    cls = type(field_info)\n",
            "    cls.from_annotation(raw)\n",
            "    attr_cls = type(field_info.default)\n",
        );
        let hir = file(source).expect("valid Python should extract");
        let source_of = |name: &str| {
            hir.bindings
                .iter()
                .find(|binding| binding.name == name)
                .map(|binding| binding.source.clone())
        };
        assert_eq!(
            source_of("stack"),
            Some(BindingSource::ExplicitType {
                type_name: "AsyncExitStack".to_owned(),
            })
        );
        assert_eq!(
            source_of("fwd"),
            Some(BindingSource::ExplicitType {
                type_name: "AsyncExitStack".to_owned(),
            })
        );
        assert_eq!(
            source_of("dyn"),
            Some(BindingSource::CallReturn {
                expr: "cast(typing.Any, raw)".to_owned(),
                return_index: 0,
            })
        );
        assert_eq!(
            source_of("banner"),
            Some(BindingSource::Alias {
                target: "docs_path".to_owned(),
            })
        );
        assert_eq!(
            source_of("nested"),
            Some(BindingSource::ExplicitType {
                type_name: "Path".to_owned(),
            })
        );
        // Numeric division is no path join: its value is what the left operand's
        // `__truediv__` returns (PY3-11), never the left operand's own type.
        assert_eq!(
            source_of("half"),
            Some(BindingSource::CallReturn {
                expr: "count.__truediv__()".to_owned(),
                return_index: 0,
            })
        );
        assert_eq!(
            source_of("cls"),
            Some(BindingSource::Alias {
                target: "field_info".to_owned(),
            })
        );
        assert_eq!(
            source_of("attr_cls"),
            Some(BindingSource::FieldAccess {
                expr: "field_info.default".to_owned(),
            })
        );
        let calls: Vec<(Option<&str>, &str)> = hir
            .calls
            .iter()
            .filter(|call| !call.is_property_access)
            .map(|call| (call.qualifier.as_deref(), call.callee.as_str()))
            .collect();
        assert!(
            calls.contains(&(Some("docs_path"), "read_text")),
            "{calls:?}"
        );
        assert!(
            calls.contains(&(Some("docs_path.parent"), "mkdir")),
            "{calls:?}"
        );
        assert!(
            calls.contains(&(Some("cls"), "from_annotation")),
            "{calls:?}"
        );
    }

    #[test]
    fn conditional_bound_method_attributes_preserve_all_branches() {
        let source = concat!(
            "def fallback_a(val):\n",
            "    return val\n",
            "\n",
            "def fallback_b(val):\n",
            "    return val\n",
            "\n",
            "mod_op = fallback_a if True else fallback_b\n",
            "\n",
            "class Builder:\n",
            "    def use_before_init(self, item):\n",
            "        self._dunders(item)\n",
            "        self._expr_dunders(item)\n",
            "        self._only(item)\n",
            "        self._mixed(item)\n",
            "        local_op = self._safe if item else self._unsafe\n",
            "        local_op(item)\n",
            "\n",
            "    def __init__(self, flag, custom):\n",
            "        if flag:\n",
            "            self._dunders = self._safe\n",
            "        else:\n",
            "            self._dunders = self._unsafe\n",
            "        self._expr_dunders = self._unsafe if flag else self._safe\n",
            "        self._only = self._safe\n",
            "        self._mixed = self._safe if flag else custom\n",
            "\n",
            "    def attach(self):\n",
            "        def inner(val):\n",
            "            return self._dunders(val)\n",
            "        return inner\n",
            "\n",
            "    def _safe(self, val):\n",
            "        return val\n",
            "\n",
            "    def _unsafe(self, val):\n",
            "        return val\n",
        );

        let hir = file(source).expect("valid Python should extract");

        let targets = |name: &str| -> Vec<String> {
            hir.bindings
                .iter()
                .filter(|binding| binding.name == name)
                .filter_map(|binding| {
                    if let BindingSource::FunctionValue { target } = &binding.source {
                        Some(target.clone())
                    } else {
                        None
                    }
                })
                .collect()
        };
        assert_eq!(targets("mod_op"), ["fallback_a", "fallback_b"]);
        assert_eq!(targets("local_op"), ["self._safe", "self._unsafe"]);
        assert_eq!(
            targets("self._expr_dunders"),
            ["self._safe", "self._unsafe"]
        );
        assert_eq!(targets("self._only"), ["self._safe"]);
        assert_eq!(targets("self._mixed"), ["self._safe", "<closure>"]);
        // Both `use_before_init` and nested `attach.inner` emit scoped bindings for `self._dunders`.
        assert_eq!(
            targets("self._dunders"),
            ["self._safe", "self._unsafe", "self._safe", "self._unsafe",]
        );
        let dunder_calls: Vec<Option<usize>> = hir
            .calls
            .iter()
            .filter(|call| call.callee == "self._dunders" && call.qualifier.is_none())
            .map(|call| call.enclosing_callable)
            .collect();
        assert_eq!(dunder_calls.len(), 2, "{dunder_calls:?}");
    }

    #[test]
    fn nested_class_construction_and_local_aliases() {
        let source = concat!(
            "from .align import Align\n",
            "from .cells import cell_len\n",
            "\n",
            "class Text:\n",
            "    def render(self, item, align):\n",
            "        _Align = Align\n",
            "        _Text = Text\n",
            "        _cell_len = cell_len\n",
            "        wrapped = _Align(item, align)\n",
            "        copy_text = _Text(item)\n",
            "        width = _cell_len(item)\n",
            "        return wrapped, copy_text, width\n",
            "\n",
            "class Cookies:\n",
            "    class _CompatResponse:\n",
            "        def __init__(self, resp):\n",
            "            self.resp = resp\n",
            "\n",
            "    def extract(self, resp):\n",
            "        compat = self._CompatResponse(resp)\n",
            "        return compat\n",
        );

        let hir = file(source).expect("valid Python should extract");

        let calls: Vec<(Option<&str>, &str)> = hir
            .calls
            .iter()
            .filter(|call| !call.is_property_access)
            .map(|call| (call.qualifier.as_deref(), call.callee.as_str()))
            .collect();
        assert!(calls.contains(&(None, "Align")), "{calls:?}");
        assert!(calls.contains(&(None, "Text")), "{calls:?}");
        assert!(calls.contains(&(None, "cell_len")), "{calls:?}");
        assert!(
            calls.contains(&(None, "Cookies._CompatResponse")),
            "{calls:?}"
        );
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "_cell_len"
                && binding.source
                    == BindingSource::FunctionValue {
                        target: "cell_len".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "wrapped"
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "Align".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "compat"
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "Cookies._CompatResponse".to_owned(),
                    }
        }));
    }

    #[test]
    fn container_wrappers_and_or_iterables() {
        let source = concat!(
            "from typing import Iterator, Sequence\n",
            "\n",
            "class Router:\n",
            "    def __init__(self, routes: Sequence[BaseRoute] | None = None):\n",
            "        self.routes = [] if routes is None else list(routes)\n",
            "        self.children = list(reversed(routes))\n",
            "        self.fields = list(self._iter_fields())\n",
            "\n",
            "    def _iter_fields(self) -> Iterator[DataField | FileField]:\n",
            "        yield DataField()\n",
            "\n",
            "    def run(self, options: Options | None):\n",
            "        for route in self.routes or []:\n",
            "            route.handle()\n",
            "        opts = options or self.options\n",
            "        return opts\n",
        );

        let hir = file(source).expect("valid Python should extract");

        let router = hir
            .types
            .iter()
            .find(|decl| decl.name == "Router")
            .expect("Router class should exist");
        assert!(router.fields.iter().any(|field| {
            field.name.as_deref() == Some("routes") && field.type_name == "Sequence[BaseRoute]"
        }));
        assert!(router.fields.iter().any(|field| {
            field.name.as_deref() == Some("children") && field.type_name == "Sequence[BaseRoute]"
        }));
        assert!(router.fields.iter().any(|field| {
            field.name.as_deref() == Some("fields")
                && field.type_name == "Iterator[DataField | FileField]"
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "route"
                && binding.source
                    == BindingSource::CollectionElem {
                        collection: "self.routes".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "opts"
                && matches!(
                    &binding.source,
                    BindingSource::OrFallback {
                        declared: Some(ty),
                        fallback,
                    } if ty == "Options"
                        && matches!(
                            fallback.as_ref(),
                            BindingSource::FieldAccess { expr } if expr == "self.options"
                        )
                )
        }));
    }

    #[test]
    fn copy_iter_next_min_max_and_indexed_subscripts() {
        let source = concat!(
            "import copy\n",
            "\n",
            "class Runner:\n",
            "    def __init__(self):\n",
            "        self._tasks: dict[str, Task] = {}\n",
            "\n",
            "    def run(\n",
            "        self,\n",
            "        versions: set[Version],\n",
            "        convertors: dict[str, Convertor],\n",
            "        key: str,\n",
            "    ):\n",
            "        cloned = copy.copy(self)\n",
            "        leaves_it = iter(self.routes)\n",
            "        first_route = next(leaves_it)\n",
            "        highest = max(versions, key=lambda ver: ver.num)\n",
            "        bigger = max(1, 2)\n",
            "        task = self._tasks[key]\n",
            "        conv = convertors[key]\n",
            "        return cloned, first_route, highest, bigger, task, conv\n",
        );

        let hir = file(source).expect("valid Python should extract");

        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "cloned"
                && binding.source
                    == BindingSource::Alias {
                        target: "self".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "first_route"
                && binding.source
                    == BindingSource::CollectionElem {
                        collection: "leaves_it".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "highest"
                && binding.source
                    == BindingSource::CollectionElem {
                        collection: "versions".to_owned(),
                    }
        }));
        assert!(!hir.bindings.iter().any(|binding| {
            binding.name == "bigger"
                && matches!(
                    binding.source,
                    BindingSource::CollectionElem { collection: _ }
                )
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "task"
                && binding.source
                    == BindingSource::Alias {
                        target: "self._tasks[key]".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "conv"
                && binding.source
                    == BindingSource::Alias {
                        target: "convertors[key]".to_owned(),
                    }
        }));
    }

    #[test]
    fn call_scoped_class_shadowing_and_nested_class_constructors() {
        let source = concat!(
            "from .table import Table\n",
            "from .text import Text\n",
            "\n",
            "class Cookies:\n",
            "    def extract(self, response):\n",
            "        compat = self._CompatResponse(response)\n",
            "        return compat\n",
            "\n",
            "    class _CompatResponse:\n",
            "        def __init__(self, response):\n",
            "            self.response = response\n",
            "\n",
            "def render():\n",
            "    grid = Table.grid()\n",
            "    plain = Table()\n",
            "    text = Text.assemble(Text('hi'))\n",
            "    chained = Text('x').join([])\n",
            "    def inner():\n",
            "        return Table()\n",
            "    return grid, plain, text, chained, inner()\n",
        );

        let hir = file(source).expect("valid Python should extract");

        // Nested class constructor stays bare (`Cookies._CompatResponse`), not split on `.`.
        assert!(
            hir.calls.iter().any(|call| {
                call.qualifier.is_none() && call.callee == "Cookies._CompatResponse"
            })
        );
        // `Table.grid()` creates a call-scoped binding for `Table` (not covering `Table()` or
        // nested `inner`), and `Text('x').join(...)` does not shadow `Text` at all.
        let render_idx = hir
            .callables
            .iter()
            .position(|callable| callable.name == "render")
            .expect("render callable");
        let inner_idx = hir
            .callables
            .iter()
            .position(|callable| callable.name == "render.inner")
            .expect("render.inner callable");
        let table_bindings: Vec<_> = hir
            .bindings
            .iter()
            .filter(|binding| binding.name == "Table")
            .collect();
        assert_eq!(table_bindings.len(), 1);
        assert_eq!(table_bindings[0].enclosing_callable, Some(render_idx));
        assert_eq!(table_bindings[0].scope_span, table_bindings[0].span);
        assert_eq!(table_bindings[0].exclusive_with.len(), 1);
        assert!(!hir.bindings.iter().any(
            |binding| binding.name == "Table" && binding.enclosing_callable == Some(inner_idx)
        ));
        // `Text.assemble(Text('hi'))` shadows `Text` only on the assemble call, excluding its
        // arguments; `Text('x').join(...)` adds no shadowing binding.
        let text_bindings: Vec<_> = hir
            .bindings
            .iter()
            .filter(|binding| binding.name == "Text")
            .collect();
        assert_eq!(text_bindings.len(), 1);
        assert_eq!(text_bindings[0].exclusive_with.len(), 1);
    }

    #[test]
    fn class_reassignment_and_field_typing_patterns() {
        let source = concat!(
            "class Factory:\n",
            "    def __init__(self, fn):\n",
            "        self.fn = fn\n",
            "\n",
            "Factory = wrap(Factory)\n",
            "\n",
            "class Box:\n",
            "    def __init__(self, pager: Pager | None = None, *cols: ProgressColumn):\n",
            "        self.pager = SystemPager() if pager is None else pager\n",
            "        self.cols = cols or self.default_cols()\n",
            "        self.ref = parse_url('')\n",
            "        self.ref = other.ref.copy_with()\n",
            "\n",
            "    def default_cols(self) -> tuple[ProgressColumn, ...]:\n",
            "        return ()\n",
        );

        let hir = file(source).expect("valid Python should extract");

        // Post-hoc class decorator `Factory = wrap(Factory)` emits no global binding.
        assert!(
            !hir.bindings
                .iter()
                .any(|binding| binding.name == "Factory" && binding.enclosing_callable.is_none())
        );
        // `Callable[[int], Measurement]` preserves parameter and return types, and `tuple[T, ...]` -> `list[T]`.
        assert_eq!(
            clean_annotation("Callable[[int], Measurement]").as_deref(),
            Some("func(int) -> Measurement")
        );
        assert_eq!(
            clean_annotation("tuple[ProgressColumn, ...]").as_deref(),
            Some("list[ProgressColumn]")
        );
        // `Box` fields: `pager` (OrFallback), `cols` (`list[ProgressColumn]`), `ref` (preserved `parse_url`).
        let box_decl = hir
            .types
            .iter()
            .find(|decl| decl.name == "Box")
            .expect("Box class");
        assert!(box_decl.fields.iter().any(|field| {
            field.name.as_deref() == Some("cols") && field.type_name == "list[ProgressColumn]"
        }));
        assert!(box_decl.fields.iter().any(|field| {
            field.name.as_deref() == Some("ref")
                && field.value
                    == Some(BindingSource::CallReturn {
                        expr: "parse_url('')".to_owned(),
                        return_index: 0,
                    })
        }));
        assert!(box_decl.fields.iter().any(|field| {
            field.name.as_deref() == Some("pager")
                && matches!(
                    field.value.as_ref(),
                    Some(BindingSource::OrFallback {
                        declared: Some(ty),
                        fallback: _,
                    }) if ty == "SystemPager"
                )
        }));
    }

    #[test]
    fn local_aliases_slices_lists_callable_instances_and_tuple_unpacking() {
        let source = concat!(
            "from .cells import cell_len\n",
            "from .segment import Segment\n",
            "\n",
            "class Runner:\n",
            "    def run(self, items: list[Segment]):\n",
            "        _Segment = Segment\n",
            "        _cell_len = cell_len\n",
            "        lines = [_Line()]\n",
            "        prefix = items[1:]\n",
            "        hl = ReprHighlighter()\n",
            "        out = hl('x')\n",
            "        first, second = make_pair()\n",
            "        get_style = self.theme.get_style\n",
            "        def inner():\n",
            "            return get_style()\n",
            "        return _Segment.line(), _cell_len('a'), lines, prefix, out, first, second, inner()\n",
        );

        let hir = file(source).expect("valid Python should extract");

        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "_Segment"
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "Segment".to_owned(),
                    }
        }));
        assert!(
            hir.calls
                .iter()
                .any(|call| call.qualifier.is_none() && call.callee == "cell_len")
        );
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "lines"
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "list[_Line]".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "prefix"
                && binding.source
                    == BindingSource::Alias {
                        target: "items".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "out"
                && binding.source
                    == BindingSource::CallReturn {
                        expr: "hl.__call__()".to_owned(),
                        return_index: 0,
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "second"
                && binding.source
                    == BindingSource::CallReturn {
                        expr: "make_pair()".to_owned(),
                        return_index: 1,
                    }
        }));
        assert!(
            hir.calls
                .iter()
                .any(|call| call.qualifier.is_none() && call.callee == "get_style")
        );
    }

    #[test]
    fn closure_inherits_later_outer_bindings_and_multi_branch_bound_methods() {
        let source = concat!(
            "def run_sync(flag: bool):\n",
            "    def inner(shadowed):\n",
            "        stdin.send(b'x')\n",
            "        tg.cancel_scope.cancel()\n",
            "        remove_reader(1)\n",
            "        return shadowed\n",
            "    shadowed: Process = open_process()\n",
            "    stdin = cast(ByteSendStream, shadowed.stdin)\n",
            "    with create_task_group() as tg:\n",
            "        if flag:\n",
            "            selector = get_selector()\n",
            "            remove_reader = selector.remove_reader\n",
            "        else:\n",
            "            loop = get_loop()\n",
            "            remove_reader = loop.remove_reader\n",
            "        remove_reader(2)\n",
            "        return inner(None)\n",
        );

        let hir = file(source).expect("valid Python should extract");
        let inner_idx = hir
            .callables
            .iter()
            .position(|callable| callable.name == "run_sync.inner")
            .expect("nested def should be extracted");

        assert!(hir.bindings.iter().any(|binding| {
            binding.enclosing_callable == Some(inner_idx)
                && binding.name == "stdin"
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "ByteSendStream".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.enclosing_callable == Some(inner_idx)
                && binding.name == "tg"
                && matches!(
                    &binding.source,
                    BindingSource::CallReturn {
                        expr,
                        return_index: _,
                    } if expr == "create_task_group()"
                )
        }));
        // The parameter `shadowed` hides the outer binding: its only binding in `inner` is the
        // untyped parameter's (`""`), never the outer `Process`.
        assert!(hir.bindings.iter().all(|binding| {
            binding.enclosing_callable != Some(inner_idx)
                || binding.name != "shadowed"
                || binding.source
                    == BindingSource::ExplicitType {
                        type_name: String::new(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.enclosing_callable == Some(inner_idx)
                && binding.name == "remove_reader"
                && binding.source
                    == BindingSource::FunctionValue {
                        target: "selector.remove_reader".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.enclosing_callable == Some(inner_idx)
                && binding.name == "remove_reader"
                && binding.source
                    == BindingSource::FunctionValue {
                        target: "loop.remove_reader".to_owned(),
                    }
        }));
    }

    #[test]
    fn mapping_containers_popitem_copy_parenthesized_annotations_and_decorator_args() {
        let source = concat!(
            "from collections import OrderedDict\n",
            "from weakref import WeakKeyDictionary\n",
            "\n",
            "_task_states: WeakKeyDictionary[Task, TaskState] = WeakKeyDictionary()\n",
            "\n",
            "class Runner:\n",
            "    waiting: OrderedDict[Event, Receiver]\n",
            "\n",
            "    def __init__(self) -> None:\n",
            "        self._send_stream: (\n",
            "            MemoryObjectSendStream[int] | None\n",
            "        ) = None\n",
            "\n",
            "    def step(self, task: Task, workers: set[Process]) -> None:\n",
            "        state = _task_states[task]\n",
            "        send_event, receiver = self.waiting.popitem(last=False)\n",
            "        snapshot = workers.copy()\n",
            "        for process in workers.copy():\n",
            "            process.kill()\n",
            "        return state, send_event, receiver, snapshot\n",
            "\n",
            "@pytest.fixture(scope='module', params=get_available_backends())\n",
            "def async_backend(request):\n",
            "    return request.param\n",
        );

        let hir = file(source).expect("valid Python should extract");

        assert!(hir.bindings.iter().any(|binding| {
            binding.enclosing_callable.is_none()
                && binding.name == "_task_states"
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "dict[Task, TaskState]".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "state"
                && binding.source
                    == BindingSource::Alias {
                        target: "_task_states[task]".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "send_event"
                && binding.source
                    == BindingSource::CollectionElem {
                        collection: "self.waiting.keys()".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "receiver"
                && binding.source
                    == BindingSource::CollectionElem {
                        collection: "self.waiting.values()".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "snapshot"
                && binding.source
                    == BindingSource::Alias {
                        target: "workers".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "process"
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "Process".to_owned(),
                    }
        }));
        assert!(hir.types.iter().any(|decl| {
            decl.name == "Runner"
                && decl.fields.iter().any(|field| {
                    field.name.as_deref() == Some("_send_stream")
                        && field.type_name == "MemoryObjectSendStream[int]"
                })
        }));
        assert!(
            hir.calls
                .iter()
                .any(|call| call.qualifier.is_none() && call.callee == "get_available_backends")
        );
    }

    #[test]
    fn generic_class_type_params_local_import_rebind_weakref_comprehensions_and_tuple_loops() {
        let source = concat!(
            "import typing as t\n",
            "import weakref\n",
            "\n",
            "T = t.TypeVar('T')\n",
            "\n",
            "class ProxyMixin(t.Protocol[T]):\n",
            "    def _get_current_object(self) -> T: ...\n",
            "\n",
            "class App:\n",
            "    def __init__(self) -> None:\n",
            "        self._blueprints: list[tuple[Blueprint, dict[str, t.Any]]] = []\n",
            "        self_ref = weakref.ref(self)\n",
            "        self_ref().send_static_file()\n",
            "\n",
            "    def make_client(self):\n",
            "        cls = self.test_client_class\n",
            "        if cls is None:\n",
            "            from .testing import TestClient as cls\n",
            "        return cls(self)\n",
            "\n",
            "    def register_all(self) -> None:\n",
            "        for blueprint, bp_options in self._blueprints:\n",
            "            blueprint.register(self, bp_options)\n",
            "\n",
            "def build_attrs(items):\n",
            "    fca = Attribute.from_counting_attr\n",
            "    own_attrs = [fca(item) for item in items]\n",
            "    direct = [Attribute(item) for item in items]\n",
            "    return own_attrs, direct\n",
            "\n",
            "class Attribute:\n",
            "    @classmethod\n",
            "    def from_counting_attr(cls, item):\n",
            "        return cls(item)\n",
        );

        let hir = file(source).expect("valid Python should extract");

        assert!(
            hir.types
                .iter()
                .any(|decl| { decl.name == "ProxyMixin" && decl.type_params == ["T"] })
        );
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "self_ref"
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "func(...) -> App".to_owned(),
                    }
        }));
        assert!(
            hir.calls
                .iter()
                .any(|call| { call.qualifier.is_none() && call.callee == "cls" })
        );
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "blueprint"
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "Blueprint".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "own_attrs"
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "list[Attribute]".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "direct"
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "list[Attribute]".to_owned(),
                    }
        }));
    }

    #[test]
    fn tuple_variable_unpacking_emits_indexed_aliases() {
        let source = concat!(
            "def unpack(pair: tuple[Foo, Bar], items: list[Foo]):\n",
            "    a, b = pair\n",
            "    x, y = items\n",
            "    return a, b, x, y\n",
        );
        let hir = file(source).expect("valid Python should extract");
        for (name, target) in [
            ("a", "pair[0]"),
            ("b", "pair[1]"),
            ("x", "items[0]"),
            ("y", "items[1]"),
        ] {
            assert!(
                hir.bindings.iter().any(|binding| {
                    binding.name == name
                        && binding.source
                            == BindingSource::Alias {
                                target: target.to_owned(),
                            }
                }),
                "missing alias binding {name} -> {target}: {:?}",
                hir.bindings
            );
        }
    }

    #[test]
    fn servicer_registrar_calls_record_arg_types() {
        let source = concat!(
            "from gen import kv_pb2_grpc\n",
            "from gen.kv_pb2_grpc import add_AdminServicer_to_server\n\n",
            "def register(server):\n",
            "    kv_pb2_grpc.add_StoreServicer_to_server(MyStore(), server)\n",
            "    add_AdminServicer_to_server(\n",
            "        # comment\n",
            "        server=server,\n",
            "        servicer=AdminOnlyRegistered(),\n",
            "    )\n",
            "    kv_pb2_grpc.add_OtherServicer_to_server(impl_inst, server=server)\n",
        );
        let hir = file(source).expect("valid Python should extract");
        let store = hir
            .calls
            .iter()
            .find(|call| call.callee == "add_StoreServicer_to_server")
            .expect("missing add_StoreServicer_to_server call");
        assert_eq!(
            store.arg_types,
            vec![
                Some("#expr:MyStore()".to_owned()),
                Some("#expr:server".to_owned()),
            ]
        );
        let admin = hir
            .calls
            .iter()
            .find(|call| call.callee == "add_AdminServicer_to_server")
            .expect("missing add_AdminServicer_to_server call");
        assert_eq!(
            admin.arg_types,
            vec![
                Some("#expr:AdminOnlyRegistered()".to_owned()),
                Some("#expr:server".to_owned()),
            ]
        );
        let other = hir
            .calls
            .iter()
            .find(|call| call.callee == "add_OtherServicer_to_server")
            .expect("missing add_OtherServicer_to_server call");
        assert_eq!(
            other.arg_types,
            vec![
                Some("#expr:impl_inst".to_owned()),
                Some("#expr:server".to_owned()),
            ]
        );
    }

    #[test]
    fn annotated_alias_encodes_dep_marker_fields() {
        let source = concat!(
            "from typing import Annotated, Optional, TypeAlias\n",
            "from fastapi import Depends, Security\n",
            "from .auth import get_user as _get_user\n\n",
            "SessionDep = Annotated[Session, Depends(get_db)]\n",
            "MultiDep: TypeAlias = Annotated[\n",
            "    User,\n",
            "    Security(_get_user),\n",
            "    Depends(deps.get_db),\n",
            "]\n",
            "OptDep = (\n",
            "    Optional[Annotated[Session, Depends(get_db)]]\n",
            ")\n",
            "type Pep695Dep = Annotated[Session, Depends(get_db)]\n",
        );
        let hir = file(source).expect("valid Python should extract");
        let dep_fields = |alias_name: &str| -> Vec<(String, String)> {
            let decl = hir
                .types
                .iter()
                .find(|ty| ty.name == alias_name && ty.kind == TypeKind::Alias)
                .expect("missing alias decl");
            decl.fields
                .iter()
                .filter_map(|field| {
                    let name = field.name.as_deref()?;
                    name.starts_with(hir::ANNOTATED_DEP_PREFIX)
                        .then(|| (name.to_owned(), field.type_name.clone()))
                })
                .collect()
        };
        assert_eq!(
            dep_fields("SessionDep"),
            vec![("#dep:0".to_owned(), "get_db".to_owned())]
        );
        assert_eq!(
            dep_fields("MultiDep"),
            vec![
                ("#dep:0".to_owned(), "_get_user".to_owned()),
                ("#dep:1".to_owned(), "deps.get_db".to_owned()),
            ]
        );
        assert_eq!(
            dep_fields("OptDep"),
            vec![("#dep:0".to_owned(), "get_db".to_owned())]
        );
        assert_eq!(
            dep_fields("Pep695Dep"),
            vec![("#dep:0".to_owned(), "get_db".to_owned())]
        );
    }

    fn assert_module_fixture_def(hir: &hir::File, fixture_name: &str, target: &str) {
        let expected_name = format!("__fixture_def__.{fixture_name}");
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == expected_name
                && binding.enclosing_callable.is_none()
                && binding.source
                    == BindingSource::FunctionValue {
                        target: target.to_owned(),
                    }
        }));
    }

    fn assert_test_one_fixtures(hir: &hir::File) {
        let test_idx = hir
            .callables
            .iter()
            .position(|callable| callable.name == "test_one")
            .expect("missing test_one");
        let test_refs: BTreeSet<&str> = hir
            .calls
            .iter()
            .filter(|call| {
                call.enclosing_callable == Some(test_idx)
                    && call.function_reference
                    && call.qualifier.as_deref() == Some(FIXTURE_MARKER)
            })
            .map(|call| call.callee.as_str())
            .collect();
        for expected in [
            "mod_fix",
            "cls_fix",
            "fn_fix",
            "client",
            "cls_local",
            "ind_fix",
            "ind_all",
            "async_db",
        ] {
            assert!(
                test_refs.contains(expected),
                "missing fixture ref {expected}: {test_refs:?}"
            );
        }
        for suppressed in ["p_mod", "p_cls", "p_cls_attr", "p_fn", "request"] {
            assert!(
                !test_refs.contains(suppressed),
                "parametrized/request name {suppressed} must not emit fixture ref: {test_refs:?}"
            );
        }
        assert!(hir.bindings.iter().any(|binding| {
            binding.enclosing_callable == Some(test_idx)
                && binding.name == "got"
                && binding.source
                    == BindingSource::CallReturn {
                        expr: "__fixture__.async_db()".to_owned(),
                        return_index: 0,
                    }
        }));
    }

    #[test]
    fn pytest_fixtures_emit_def_bindings_marks_and_getfixturevalue() {
        let source = concat!(
            "import pytest\n",
            "import pytest_asyncio\n",
            "from pytest import fixture as fx\n\n",
            "pytestmark = [\n",
            "    pytest.mark.parametrize('p_mod', [1, 2]),\n",
            "    pytest.mark.usefixtures('mod_fix'),\n",
            "]\n\n",
            "@pytest.fixture(name='client')\n",
            "def _client_impl():\n",
            "    return Client()\n\n",
            "@pytest_asyncio.fixture\n",
            "async def async_db():\n",
            "    yield Db()\n\n",
            "@fx(autouse=True)\n",
            "def auto_setup():\n",
            "    pass\n\n",
            "@pytest.mark.usefixtures('cls_fix')\n",
            "@pytest.mark.parametrize('p_cls', ['a'])\n",
            "class TestSuite:\n",
            "    pytestmark = pytest.mark.parametrize('p_cls_attr', [True])\n\n",
            "    @pytest.fixture\n",
            "    def cls_local(self):\n",
            "        return Local()\n\n",
            "    @pytest.mark.usefixtures('fn_fix', 'p_fn')\n",
            "    @pytest.mark.parametrize('p_fn, ind_fix', [(1, 2)], indirect=['ind_fix'])\n",
            "    @pytest.mark.parametrize('ind_all', [1], indirect=True)\n",
            "    def test_one(self, client, cls_local, p_mod, p_cls, p_cls_attr, p_fn, ind_fix, ind_all, request):\n",
            "        got = request.getfixturevalue('async_db')\n",
            "        request.getfixturevalue('client').get()\n",
            "        return got\n\n",
            "def test_no_autouse_edges():\n",
            "    pass\n",
        );
        let hir = file(source).expect("valid Python should extract");
        assert_module_fixture_def(&hir, "client", "_client_impl");
        assert_module_fixture_def(&hir, "async_db", "async_db");
        assert_module_fixture_def(&hir, "auto_setup", "auto_setup");
        let cls_decl = hir
            .types
            .iter()
            .find(|ty| ty.name == "TestSuite")
            .expect("missing TestSuite");
        let cls_fix_binding = hir
            .bindings
            .iter()
            .find(|binding| binding.name == "__fixture_def__.cls_local")
            .expect("missing class fixture def binding");
        assert_eq!(
            cls_fix_binding.source,
            BindingSource::FunctionValue {
                target: "TestSuite.cls_local".to_owned(),
            }
        );
        assert!(cls_fix_binding.scope_span.start_byte >= cls_decl.span.start_byte);
        assert!(cls_fix_binding.scope_span.end_byte <= cls_decl.span.end_byte);

        assert_test_one_fixtures(&hir);
        let no_autouse_idx = hir
            .callables
            .iter()
            .position(|callable| callable.name == "test_no_autouse_edges")
            .expect("missing test_no_autouse_edges");
        let no_autouse_callees: Vec<&str> = hir
            .calls
            .iter()
            .filter(|call| call.enclosing_callable == Some(no_autouse_idx))
            .map(|call| call.callee.as_str())
            .collect();
        assert_eq!(
            no_autouse_callees,
            vec!["mod_fix"],
            "autouse=True must not emit automatic per-test calls (only pytestmark mod_fix)"
        );
    }

    #[test]
    fn cross_file_function_tables_emit_fn_table_and_read_markers() {
        let compat_src = concat!(
            "def open_a(): pass\n",
            "def open_b(): pass\n",
            "TEXT_STREAMS = {'a': open_a, 'b': open_b}\n",
        );
        let compat_hir = file(compat_src).expect("valid Python should extract");
        let table_targets: Vec<&str> = compat_hir
            .bindings
            .iter()
            .filter(|binding| {
                binding.enclosing_callable.is_none() && binding.name == "#fn_table:TEXT_STREAMS"
            })
            .filter_map(|binding| {
                assert_eq!(binding.possible, Some(PossibleReason::ReassignableBinding));
                if let BindingSource::FunctionValue { target } = &binding.source {
                    Some(target.as_str())
                } else {
                    None
                }
            })
            .collect();
        assert_eq!(table_targets, vec!["open_a", "open_b"]);

        let utils_src = concat!(
            "import os\n",
            "from ._compat import TEXT_STREAMS\n",
            "from . import _compat\n\n",
            "def fallback(): pass\n\n",
            "def use(name):\n",
            "    op1 = TEXT_STREAMS.get(name)\n",
            "    op2 = TEXT_STREAMS.pop(name, fallback)\n",
            "    op3 = TEXT_STREAMS[name]\n",
            "    op4 = _compat.TEXT_STREAMS.setdefault(name, fallback)\n",
            "    env_val = os.environ.get('HOME')\n",
            "    op1()\n",
            "    op2()\n",
            "    op3()\n",
            "    op4()\n",
            "    TEXT_STREAMS.get(name)()\n",
            "    TEXT_STREAMS[name]()\n",
            "    return env_val\n",
        );
        let utils_hir = file(utils_src).expect("valid Python should extract");
        for (var, expected_expr) in [
            ("op1", "#fn_table_read:TEXT_STREAMS"),
            ("op2", "#fn_table_read:TEXT_STREAMS"),
            ("op3", "#fn_table_read:TEXT_STREAMS"),
            ("op4", "#fn_table_read:_compat.TEXT_STREAMS"),
        ] {
            assert!(
                utils_hir.bindings.iter().any(|binding| {
                    binding.name == var
                        && binding.source
                            == BindingSource::FieldAccess {
                                expr: expected_expr.to_owned(),
                            }
                }),
                "missing {expected_expr} binding for {var}: {:?}",
                utils_hir.bindings
            );
        }
        assert!(
            utils_hir.bindings.iter().any(|binding| {
                binding.name == "op2"
                    && binding.source
                        == BindingSource::FunctionValue {
                            target: "fallback".to_owned(),
                        }
            }),
            "missing fallback binding for op2"
        );
        assert!(
            !utils_hir.bindings.iter().any(|binding| {
                binding.name == "env_val"
                    && matches!(
                        &binding.source,
                        BindingSource::FieldAccess { expr } if expr.starts_with("#fn_table_read:")
                    )
            }),
            "stdlib os.environ.get must not emit #fn_table_read"
        );
        for callee in [
            "op1",
            "op2",
            "op3",
            "op4",
            "TEXT_STREAMS.get(name)",
            "TEXT_STREAMS[name]",
        ] {
            assert!(
                utils_hir.calls.iter().any(|call| call.callee == callee),
                "missing call site {callee}: {:?}",
                utils_hir.calls
            );
        }
    }

    #[test]
    fn singledispatch_and_method_emit_dispatch_bindings_and_arg0_hints() {
        let source = concat!(
            "import functools\n\n",
            "class Foo:\n",
            "    def run(self): pass\n\n",
            "@functools.singledispatch\n",
            "def show(x): pass\n\n",
            "@show.register(int)\n",
            "def _(x):\n",
            "    return x.bit_length()\n\n",
            "@show.register\n",
            "def _(x: Foo):\n",
            "    return x.run()\n\n",
            "class Formatter:\n",
            "    @functools.singledispatchmethod\n",
            "    def fmt(self, val): pass\n\n",
            "    @fmt.register(str)\n",
            "    def _(self, val):\n",
            "        return val.upper()\n\n",
            "def plain(x): pass\n\n",
            "def caller(f: Formatter, unk):\n",
            "    show(1)\n",
            "    show(Foo())\n",
            "    show(unk)\n",
            "    f.fmt('hi')\n",
            "    plain(1)\n",
        );
        let hir = file(source).expect("valid Python should extract");
        let show_impls: Vec<&str> = hir
            .bindings
            .iter()
            .filter(|binding| binding.name == "#dispatch:show")
            .filter_map(|binding| {
                if let BindingSource::FunctionValue { target } = &binding.source {
                    Some(target.as_str())
                } else {
                    None
                }
            })
            .collect();
        assert_eq!(show_impls, vec!["int::_", "Foo::_"]);

        let fmt_impls: Vec<&str> = hir
            .bindings
            .iter()
            .filter(|binding| binding.name == "#dispatch:Formatter.fmt")
            .filter_map(|binding| {
                if let BindingSource::FunctionValue { target } = &binding.source {
                    Some(target.as_str())
                } else {
                    None
                }
            })
            .collect();
        assert_eq!(fmt_impls, vec!["str::Formatter._"]);

        let show_int_fn = hir
            .callables
            .iter()
            .find(|callable| callable.name == "_" && callable.owner_type.is_none())
            .expect("missing first _ impl");
        assert_eq!(
            show_int_fn
                .params
                .first()
                .map(|param| param.type_name.as_str()),
            Some("int")
        );

        let show_calls: Vec<&Vec<Option<String>>> = hir
            .calls
            .iter()
            .filter(|call| call.callee == "show" && !call.function_reference)
            .map(|call| &call.arg_types)
            .collect();
        assert_eq!(
            show_calls,
            vec![
                &vec![Some("int".to_owned())],
                &vec![Some("Foo".to_owned())],
                &vec![Some("#expr:unk".to_owned())],
            ]
        );
        let fmt_call = hir
            .calls
            .iter()
            .find(|call| call.callee == "fmt" && !call.function_reference)
            .expect("missing f.fmt call");
        assert_eq!(fmt_call.arg_types, vec![Some("str".to_owned())]);

        let plain_call = hir
            .calls
            .iter()
            .find(|call| call.callee == "plain")
            .expect("missing plain call");
        assert_eq!(plain_call.arg_types, Vec::<Option<String>>::new());
    }
}
