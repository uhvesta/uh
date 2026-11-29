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
use crate::fx::{FxHashMap, FxHashSet};
use crate::{is_builtin_name, is_stdlib_module};

/// Decorator names that only mark a callable and never call project code.
const MARKER_DECORATORS: &[&str] = &[
    "abstractmethod",
    "asynccontextmanager",
    "cache",
    "cached_property",
    "classmethod",
    "contextmanager",
    "dataclass",
    "deleter",
    "final",
    "getter",
    "lru_cache",
    "overload",
    "override",
    "property",
    "setter",
    "staticmethod",
    "total_ordering",
    "wraps",
];

/// Decorator qualifier roots whose decorators are markers (`@pytest.fixture`, `@typing.final`).
const MARKER_DECORATOR_ROOTS: &[&str] = &[
    "abc",
    "contextlib",
    "dataclasses",
    "functools",
    "pytest",
    "typing",
    "typing_extensions",
    "unittest",
];

/// Keyword-argument names whose identifier values are callbacks (`key=sort_key`).
const CALLBACK_KWARGS: &[&str] = &[
    "action",
    "callback",
    "cb",
    "default_factory",
    "fn",
    "func",
    "handler",
    "key",
    "on_complete",
    "on_error",
    "on_success",
    "predicate",
    "target",
    "validator",
];

/// Generic wrappers that annotate but do not change the receiver type.
const TRANSPARENT_WRAPPERS: &[&str] = &[
    "ClassVar",
    "Final",
    "NotRequired",
    "Optional",
    "ReadOnly",
    "Required",
    "Type",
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
    let mut lowerer = Lowerer {
        src: source,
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
        file_span: root.span(),
        instance_attrs: FxHashMap::default(),
        class_object_fields: FxHashSet::default(),
        class_values: FxHashMap::default(),
        type_aliases: FxHashMap::default(),
        method_typed_attrs: Vec::new(),
        value_attrs: BTreeMap::new(),
        type_vars: FxHashMap::default(),
        module_types: FxHashMap::default(),
        deferred_comp_bindings: Vec::new(),
        comprehension_start: None,
        stub_signatures: FxHashMap::default(),
    };
    lowerer.prescan_module(root);
    lowerer.block(root, None);
    lowerer.type_method_attrs();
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

impl Lowerer<'_> {
    /// Returns the source text of `node`.
    fn text(&self, node: AstNode<'_>) -> &str {
        node.text(self.src)
    }

    /// Returns the text of the cached field `field_id` of `node`, if present.
    fn field_text(&self, node: AstNode<'_>, field_id: u16) -> Option<String> {
        node.child_by_field_id(field_id)
            .map(|child| self.text(child).to_owned())
    }

    /// Records the name of the module-level function or class definition `def`.
    fn prescan_def(&mut self, def: AstNode<'_>) {
        let Some(name) = self.field_text(def, fields().name) else {
            return;
        };
        if def.kind_id() == kinds().class_definition {
            let _: bool = self.module_classes.insert(name.clone());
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
            if kind_id == ks.function_definition || kind_id == ks.class_definition {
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
                self.class_def(child, class_ctx.map(Rc::as_ref));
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
            if !is_class
                && !self.used_as_type(&local)
                && (self.used_as_module(&local)
                    || self.is_reexported_submodule(
                        is_relative,
                        &module_text,
                        &symbol,
                        &local,
                        alias.as_deref(),
                    ))
            {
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
            trimmed_head.ends_with("->")
                || (trimmed_head.ends_with('[') && trimmed_tail.starts_with([']', ',', '[']))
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

    /// Lowers a `class_definition`, its bases, annotated fields, and methods.
    ///
    /// A class nested in a class body is named through its outer class (`BaseSettings.Config`),
    /// as code outside the body reaches it, so same-named nested classes stay distinct.
    fn class_def(&mut self, node: AstNode<'_>, outer: Option<&ClassCtx>) {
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
        let ctx = Rc::new(ClassCtx {
            name,
            type_idx,
            super_base,
            super_bases,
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
        });
        if let Some(body) = class_body {
            // Methods of a class nested in a function are not closures of that function.
            let saved = mem::take(&mut self.scopes);
            self.block(body, Some(&ctx));
            self.scopes = saved;
            if enclosing_fn_path.is_some() {
                // Class-body statements inside a function execute when the function runs.
                self.walk_nested_class_body_exprs(body);
            }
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
    fn walk_nested_class_body_exprs(&mut self, body: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        for_each_named_child(body, |stmt| {
            let kind_id = stmt.kind_id();
            if kind_id == ks.function_definition
                || kind_id == ks.class_definition
                || kind_id == ks.decorated_definition
            {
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
        let (left_opt, type_opt, raw_right) = three_fields(node, fs.left, fs.type_, fs.right);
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
                    self.add_field(ctx.type_idx, &name, &qualified, left.span());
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
        self.add_field(ctx.type_idx, &name, &annotation_text, left.span());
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

    /// `T` of a class's `attr: type[T]` field, when it names one class.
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
            .map(|field| field.type_name.clone())
            .filter(|ty| self.constructible(ty))
    }

    /// Whether a `type[T]` names one class to construct: not a type variable (`type[T]` holds
    /// any class its bound admits) or a dynamic or builtin type.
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
            vec![context_manager_return(decorator_names, &cleaned).unwrap_or(cleaned)]
        });
        if let (true, Some(ctx), [ret]) =
            (is_property(decorator_names), class, return_types.as_slice())
        {
            self.property_field(ctx.type_idx, short_name, ret, decl_span);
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
        let (left_opt, type_opt, raw_right) = three_fields(node, fs.left, fs.type_, fs.right);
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
                    let target = self.text(right).to_owned();
                    self.push_alias(&name, &target, node.span());
                }
                return;
            }
            (!is_dynamic_annotation(&text)).then(|| {
                let cleaned = clean_annotation(&text).unwrap_or_else(|| text.trim().to_owned());
                drop(self.module_types.insert(name.clone(), cleaned));
                annotation_binding(&text)
            })
        } else if let Some(right) = right_opt.filter(|right| {
            self.is_alias_expression(*right)
                && (is_camel_case(name.trim_start_matches('_')) || self.is_typing_union(*right))
        }) {
            let target = self.text(right).to_owned();
            self.push_alias(&name, &target, node.span());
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
        let target = self.text(target_node).to_owned();
        let head = name.split('[').next().unwrap_or(name).trim().to_owned();
        self.push_alias(&head, &target, node.span());
    }

    /// Returns `true` if a module-level right-hand side is a typing alias expression
    /// (`Annotated[...]`, `Optional[...]`, `Union[...]`).
    fn is_alias_expression(&self, right: AstNode<'_>) -> bool {
        let ks = kinds();
        let kind_id = right.kind_id();
        if kind_id == ks.identifier {
            let text = self.text(right);
            return self.module_classes.contains(text)
                || self.imported_classes.contains(text)
                || self.type_aliases.contains_key(text);
        }
        if kind_id == ks.binary_operator {
            return self.is_union_expression(right);
        }
        if kind_id != ks.subscript {
            return false;
        }
        let text = self.text(right);
        split_generic(text).is_some_and(|(head, _)| {
            let name = last_segment(head);
            // A typing construct or builtin container (`set[TypeModelOrEnum]`,
            // `Literal["a", "b"]`) is a type expression; `Rows = table["rows"]` is not.
            TYPING_NAMES.contains(&name) || BUILTIN_TYPES.contains(&name)
        })
    }

    /// Returns `true` for `Union[...]` / `Optional[...]`, a type whatever its name's case
    /// (e.g. `LN = Union[Leaf, Node]`).
    fn is_typing_union(&self, right: AstNode<'_>) -> bool {
        right.kind_id() == kinds().subscript
            && split_generic(self.text(right))
                .is_some_and(|(head, _)| matches!(last_segment(head), "Union" | "Optional"))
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

    /// Pushes an alias [`TypeDecl`] plus fields for every type referenced by `target`.
    fn push_alias(&mut self, name: &str, target: &str, span: Span) {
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
            self.class_def(def, class_ctx.map(Rc::as_ref));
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
        let (decorators, decorator_names) = self.collect_decorators(decorated);
        let is_static = decorator_names.iter().any(|name| name == "staticmethod");

        let (name, owner, direct_class, kind) = self.fn_identity(&short_name, class_ctx);
        let skip = self.should_skip_stub_fn(
            &short_name,
            &decorator_names,
            parts.body,
            direct_class.as_deref(),
        );
        if skip {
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
        let mut return_types = self.return_types(
            parts.return_type,
            &short_name,
            decl_span,
            direct_class.as_deref(),
            &decorator_names,
        );
        self.apply_stub_signature(
            owner.as_deref(),
            &short_name,
            &mut return_types,
            &mut params,
        );
        let class_receiver = owner.clone().filter(|_| {
            short_name == "__new__" || decorator_names.iter().any(|deco| deco == "classmethod")
        });
        self.infer_classmethod_return(
            parts.body,
            class_receiver.as_deref(),
            receiver.as_deref(),
            &mut return_types,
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
            &params,
            &arity.variadic_params,
            is_static,
            span,
            decl_span,
            parts.body,
        );
        self.walk_function(parts.parameters, parts.body, &decorators, has_nested_defs);
        drop(self.scopes.pop());
        Some(callable_idx)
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

    /// Collects the decorator nodes and their normalized names for a decorated definition.
    fn collect_decorators<'tree>(
        &self,
        decorated: Option<AstNode<'tree>>,
    ) -> (Vec<AstNode<'tree>>, Vec<String>) {
        let ks = kinds();
        let mut decorators = Vec::new();
        if let Some(deco) = decorated {
            for_each_named_child(deco, |child| {
                if child.kind_id() == ks.decorator {
                    decorators.push(child);
                }
            });
        }
        let names = decorators
            .iter()
            .filter_map(|deco| deco.named_child(0))
            .map(|expr| self.decorator_name(expr))
            .collect();
        (decorators, names)
    }

    /// Whether a `@overload` stub or module-level typing stub (`if TYPE_CHECKING: def f(): ...`)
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
            || (is_stub && direct_class.is_none() && self.scopes.is_empty());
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
    fn walk_function(
        &mut self,
        params_node: Option<AstNode<'_>>,
        body: Option<AstNode<'_>>,
        decorators: &[AstNode<'_>],
        has_nested_defs: bool,
    ) {
        let bodyless = self.scopes.last().is_some_and(|scope| {
            self.hir
                .callables
                .get(scope.callable)
                .is_some_and(|callable| !callable.has_body)
        });
        if bodyless {
            return;
        }
        for deco in decorators {
            self.decorator(*deco);
        }
        if let Some(list) = params_node {
            let fs = fields();
            for_each_named_child(list, |param| {
                let (val_opt, type_opt) = two_fields(param, fs.value, fs.type_);
                if let Some(value) = val_opt {
                    self.walk(value);
                }
                if let Some(ty) = type_opt {
                    self.walk(ty);
                }
            });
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
                let _: Option<usize> = self.function(child, None, None);
            } else if kind_id == ks.decorated_definition {
                if let Some(def) = child.child_by_field_id(fs.definition)
                    && def.kind_id() == ks.function_definition
                {
                    let _: Option<usize> = self.function(def, Some(child), None);
                }
            } else if ks.is_nested_def_container(child) {
                self.walk_nested_functions(child);
            } else {
                // Other statement.
            }
        });
    }

    /// Appends the owner class to `return_types` when an unannotated `@classmethod` body
    /// returns `cls(...)` on every return path.
    fn infer_classmethod_return(
        &self,
        body: Option<AstNode<'_>>,
        class_receiver: Option<&str>,
        receiver: Option<&str>,
        return_types: &mut Vec<String>,
    ) {
        if return_types.is_empty()
            && let (Some(cls_owner), Some(recv_name), Some(body_node)) =
                (class_receiver, receiver, body)
            && self.classmethod_returns_cls(body_node, recv_name)
        {
            return_types.push(cls_owner.to_owned());
        }
    }

    /// Returns `true` if an unannotated `@classmethod` body has at least one `return`
    /// statement and every returned expression constructs `receiver(...)`.
    fn classmethod_returns_cls(&self, body: AstNode<'_>, receiver: &str) -> bool {
        let mut found_return = false;
        let mut all_construct = true;
        let mut cursor = body.walk();
        self.scan_classmethod_returns(&mut cursor, receiver, &mut found_return, &mut all_construct);
        found_return && all_construct
    }

    /// Recursive worker for [`Self::classmethod_returns_cls`], skipping nested defs/classes.
    fn scan_classmethod_returns(
        &self,
        cursor: &mut TreeCursor<'_>,
        receiver: &str,
        found_return: &mut bool,
        all_construct: &mut bool,
    ) {
        if !*all_construct {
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
        if kind_id == ks.return_statement {
            *found_return = true;
            let returns_cls = node.named_child(0).is_some_and(|expr| {
                unwrap_call_expr(expr)
                    .and_then(|call| call.child_by_field_id(fields().function))
                    .is_some_and(|func| {
                        func.kind_id() == ks.identifier && self.text(func) == receiver
                    })
            });
            if !returns_cls {
                *all_construct = false;
            }
            return;
        }
        for_each_named_child_cursor(cursor, |child_cursor| {
            let child = AstNode::new(child_cursor.node());
            if child.kind_id() == ks.return_statement || ks.is_nested_def_container(child) {
                self.scan_classmethod_returns(child_cursor, receiver, found_return, all_construct);
            }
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
            if param.type_name.is_empty() || is_dynamic_annotation(&param.type_name) {
                let _: Option<bool> = scope.locals.insert(param_name, false);
                continue;
            }
            // A `TypeVar` parameter is typed by its bound; an unbounded one by nothing.
            let type_name = match self.type_vars.get(param.type_name.as_str()) {
                Some(Some(bound)) => bound.clone(),
                Some(None) => {
                    let _: Option<bool> = scope.locals.insert(param_name, false);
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
        let root = target_text.split('.').next().unwrap_or(target_text).trim();
        let last = target_text.rsplit('.').next().unwrap_or(target_text).trim();
        let is_marker = if root == last {
            is_property_getter_decorator(last)
                || (MARKER_DECORATORS.contains(&last)
                    && !self.module_defs.contains(last)
                    && !self.project_imported_names.contains(last))
        } else {
            MARKER_DECORATOR_ROOTS.contains(&root)
                || matches!(last, "setter" | "getter" | "deleter")
                || is_property_getter_decorator(last)
        };
        (!is_marker).then_some((expr, target_node))
    }

    /// Emits the calls made by a decorator, attributed to the decorated function.
    fn decorator(&mut self, deco: AstNode<'_>) {
        let ks = kinds();
        if let Some((expr, target_node)) = self.decorator_target(deco) {
            if expr.kind_id() == ks.call {
                self.walk(expr);
            } else if target_node.kind_id() == ks.identifier
                && let Some((callable_idx, owner_name)) = self.scope().and_then(|scope| {
                    let name = self.text(target_node);
                    scope
                        .class_ctx
                        .as_ref()
                        .filter(|ctx| ctx.methods.contains(name))
                        .map(|ctx| (scope.callable, ctx.name.clone()))
                })
            {
                let call = CallSite::new(
                    self.text(target_node).to_owned(),
                    Some(owner_name),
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
            && let Some(args) = expr.child_by_field_id(fields().arguments)
        {
            // Marker decorators (`@pytest.fixture(params=get_backends())`) still evaluate
            // their call arguments.
            self.walk(args);
        } else {
            // Bare marker decorator without arguments: nothing to emit.
        }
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
                        && let Some(ann) = child.child_by_field_id(fs.type_)
                    {
                        let raw_ty = self.param_type(self.text(ann));
                        if !raw_ty.is_empty() && !is_dynamic_annotation(&raw_ty) {
                            let wrapped = if splat.kind_id() == ks.list_splat_pattern {
                                format!("list[{raw_ty}]")
                            } else {
                                format!("dict[str, {raw_ty}]")
                            };
                            arity
                                .variadic_params
                                .push((self.text(id_node).to_owned(), wrapped));
                        }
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

    /// Walks a function body, collecting calls and bindings.
    fn walk(&mut self, node: AstNode<'_>) {
        let mut cursor = node.walk();
        self.walk_cursor(&mut cursor);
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
            self.class_def(node, None);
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
            let (func_opt, args_opt) = two_fields(node, fs.function, fs.arguments);
            let unwrapped_func = func_opt.map(unwrap_parens);
            self.record_list_append(unwrapped_func, args_opt);
            self.call_parts(node, unwrapped_func, args_opt);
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
                self.walk(args);
            }
            return;
        }
        if kind_id == ks.assignment {
            let (left_opt, type_opt, right_opt) = three_fields(node, fs.left, fs.type_, fs.right);
            self.assignment_parts(node, left_opt, type_opt, right_opt);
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
            return;
        }
        if kind_id == ks.delete_statement {
            for_each_named_child(node, |child| self.walk_store_target(child));
            return;
        }
        if kind_id == ks.if_statement {
            self.isinstance_narrowing(node);
            self.if_branches(node);
            return;
        }
        if kind_id == ks.list_comprehension
            || kind_id == ks.set_comprehension
            || kind_id == ks.dictionary_comprehension
            || kind_id == ks.generator_expression
        {
            let outer = self.comprehension_start.replace(node.start_line_and_byte());
            self.comprehension_isinstance_narrowing(node);
            for_each_named_child_cursor(cursor, |child_cursor| self.walk_cursor(child_cursor));
            self.comprehension_start = outer;
            return;
        }
        self.visit_body_node(node, kind_id);
        for_each_named_child_cursor(cursor, |child_cursor| self.walk_cursor(child_cursor));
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
        } else {
            // Other expression or statement container.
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
    ) {
        if let Some(func) = func_opt {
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
        }
        if let Some(args) = args_opt {
            self.callback_args(args);
            self.bind_call_lambda_args(node.span(), args);
        }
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
            self.emit_bare(&name, span, args_span, arg_count);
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
        } else {
            // Dynamic callee expression.
        }
    }

    /// Emits a bare call `name()`, rewriting nested defs and skipping dynamic locals.
    fn emit_bare(
        &mut self,
        name: &str,
        span: Span,
        args_span: Option<Span>,
        arg_count: Option<u32>,
    ) {
        let Some(callable_idx) = self.scope().map(|scope| scope.callable) else {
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
            } else if class_object
                && self.constructible(&type_name)
                && !self.typed_by_type_var(name)
            {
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
        let Some(callable_idx) = self.scope().map(|scope| scope.callable) else {
            return;
        };
        let obj_kind = object.kind_id();
        let (qualifier, is_super) = if obj_kind == ks.call
            && object
                .child_by_field_id(fields().function)
                .is_some_and(|func| self.text(func) == "super")
        {
            let Some(super_qual) = self.super_qualifier(object, callable_idx, span, args_span)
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
                    (text, false)
                }
            }
        };
        let call = CallSite::new(attr, Some(qualifier), Vec::new(), Some(callable_idx), span)
            .with_non_virtual(is_super);
        self.hir.calls.push(with_arg_count(call, arg_count));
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
        if self
            .field_type(attr)
            .is_some_and(|ty| is_instance_type(&ty))
        {
            self.emit_dunder_call(&format!("{obj_text}.{attr}"), callable_idx, span, arg_count);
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
    /// `self.__class__(...)`, `cls_obj(...)`, `cast(T, expr)`, or `type(self)`.
    fn synthetic_receiver_type(&self, object: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let obj_kind = object.kind_id();
        if obj_kind == ks.attribute {
            let (inner_obj, inner_attr) = two_fields(object, fields().object, fields().attribute);
            if self.text(inner_attr?) == "__class__" {
                return self.receiver_class(inner_obj?).map(|ctx| ctx.name.clone());
            }
            return None;
        }
        if obj_kind != ks.call {
            return None;
        }
        self.self_class_call_type(object)
            .or_else(|| self.local_class_object_call_type(object))
            .or_else(|| self.class_object_call_type(object))
            .or_else(|| self.cast_type(object))
            .or_else(|| {
                let arg = self.type_of_arg(object)?;
                self.receiver_class(arg).map(|ctx| ctx.name.clone())
            })
    }

    /// Returns `(root_type, ".a.b")` when `object` is an attribute chain rooted at a synthetic
    /// receiver such as `cast(T, expr).attr.sub` or `self.__class__().attr`.
    fn synthetic_chain_receiver_type(&self, object: AstNode<'_>) -> Option<(String, String)> {
        let ks = kinds();
        let fs = fields();
        let mut cur = unwrap_parens(object);
        let mut segments = Vec::new();
        while cur.kind_id() == ks.attribute {
            let (Some(inner_obj), Some(inner_attr)) = two_fields(cur, fs.object, fs.attribute)
            else {
                return None;
            };
            segments.push(self.text(inner_attr));
            let next = unwrap_parens(inner_obj);
            if let Some(ty) = self.synthetic_receiver_type(next) {
                segments.reverse();
                let mut suffix = String::new();
                for seg in segments {
                    suffix.push('.');
                    suffix.push_str(seg);
                }
                return Some((ty, suffix));
            }
            cur = next;
        }
        None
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
        callable_idx: usize,
        span: Span,
        args_span: Option<Span>,
    ) -> Option<String> {
        let fs = fields();
        let has_super = self.scope().is_some_and(|scope| scope.has_super);
        let args = object.child_by_field_id(fs.arguments);
        let first_arg = args.and_then(|list| list.named_child(0));
        let Some(cls_arg) = first_arg else {
            return has_super.then(|| "super()".to_owned());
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
            return has_super.then(|| "super()".to_owned());
        };
        if cls_text == ctx.name || cls_last == last_segment(&ctx.name) {
            return has_super.then(|| "super()".to_owned());
        }
        if let Some(pos) = ctx
            .super_bases
            .iter()
            .position(|base| base == &cls_text || last_segment(base) == cls_last)
        {
            let remaining = ctx.super_bases.get(pos.saturating_add(1)..)?;
            let target_type = match remaining.len() {
                0 => return None,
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

    /// Emits callback references for function-valued identifier arguments (`Depends(dep)`).
    fn callback_args(&mut self, args: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        for_each_named_child(args, |arg| {
            let kind_id = arg.kind_id();
            let value = if kind_id == ks.identifier {
                Some(arg)
            } else if kind_id == ks.attribute {
                self.bound_method_reference(arg);
                None
            } else if kind_id == ks.keyword_argument {
                let (name_opt, kwarg) = two_fields(arg, fs.name, fs.value);
                let is_callback_key = name_opt
                    .is_some_and(|name_node| CALLBACK_KWARGS.contains(&self.text(name_node)));
                kwarg.and_then(|val| {
                    let val_kind = val.kind_id();
                    if val_kind == ks.attribute {
                        // `send(self, _async_wrapper=self.ensure_sync)`.
                        self.bound_method_reference(val);
                        None
                    } else if val_kind == ks.identifier && is_callback_key {
                        Some(val)
                    } else {
                        None
                    }
                })
            } else {
                None
            };
            let Some(ident) = value else {
                return;
            };
            let name = self.text(ident).to_owned();
            let target = self.nested_def(&name).or_else(|| {
                // A function of this file passed as a value (`app.teardown_appcontext(close_db)`).
                (!self.shadows_module_def(&name, ident.start_byte_u32())
                    && self.module_defs.contains(&name)
                    && !self.module_classes.contains(&name)
                    && !is_camel_case(&name))
                .then_some(name)
            });
            if let Some(callee) = target {
                self.emit_reference(callee, ident.span());
            }
        });
    }

    /// Emits a method reference for a bound-method argument (`register(self.on_event)`) naming a
    /// method of the enclosing class.
    fn bound_method_reference(&mut self, arg: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let (Some(object), Some(attr_node)) = two_fields(arg, fs.object, fs.attribute) else {
            return;
        };
        let Some(scope) = self.scope() else {
            return;
        };
        let callable_idx = scope.callable;
        if object.kind_id() != ks.identifier || scope.receiver.as_deref() != Some(self.text(object))
        {
            return;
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
        }
    }

    /// Emits a bare reference to a known function (a callback edge).
    fn emit_reference(&mut self, callee: String, span: Span) {
        let Some(callable_idx) = self.scope().map(|scope| scope.callable) else {
            return;
        };
        self.hir.calls.push(CallSite::new(
            callee,
            None,
            Vec::new(),
            Some(callable_idx),
            span,
        ));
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
            if name == "_" {
                return;
            }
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
            if annotation.is_none()
                && let Some(rhs) = right
                && let Some(class_name) = self.aliased_class_object(rhs)
            {
                self.bind_class_object_local(name, class_name, node.span());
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
                let node_span = node.span();
                for source in alternatives {
                    self.bind_local(&name, Some(source), node_span);
                }
                return;
            }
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
            if !has_annotation && self.preserves_typed_self_subscript(&name, source.as_ref(), right)
            {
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
            let node_span = node.span();
            if !has_annotation && let Some(rhs) = right {
                self.record_unannotated_rhs_meta(&name, rhs, final_source.is_none(), node_span);
            }
            self.bind_local(&name, final_source, node_span);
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
            if consumed == parts.len() {
                Some((path, sym, None))
            } else if consumed.saturating_add(1) == parts.len() {
                let tail = (*parts.get(consumed)?).to_owned();
                Some((path, sym, Some(tail)))
            } else {
                None
            }
        });
        if let Some((path, sym, tail_sym)) = chain_binding {
            let alias = self.ensure_synthetic_module_import(path, sym, rhs.span());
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
            self.add_field(type_idx, &attr, &text, left_span);
        }
    }

    /// Returns `true` if `rhs` is a method call whose receiver chain reads `.<attr>`
    /// (`url._uri_reference.copy_with(**kwargs)`), updating/copying the same field.
    fn is_same_attr_update(&self, rhs: AstNode<'_>, attr: &str) -> bool {
        let ks = kinds();
        let fs = fields();
        if rhs.kind_id() != ks.call {
            return false;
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
                && !self.typed_by_type_var(name)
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

    /// Whether `name` is a parameter annotated with a `TypeVar` (`cls: type[T]` holds any
    /// class the bound admits), in the innermost enclosing callable that declares it.
    fn typed_by_type_var(&self, name: &str) -> bool {
        self.scopes
            .iter()
            .rev()
            .filter_map(|scope| self.hir.callables.get(scope.callable))
            .find_map(|callable| {
                callable
                    .params
                    .iter()
                    .find(|param| param.name.as_deref() == Some(name))
            })
            .is_some_and(|param| self.type_vars.contains_key(&param.type_name))
    }

    /// Emits the constructor call `class(...)` (`mod.Class(...)` for a dotted module path,
    /// keeping nested class names like `Outer.Inner` bare).
    fn emit_constructor(&mut self, class: &str, span: Span, arg_count: Option<u32>) {
        let Some(callable_idx) = self.scope().map(|scope| scope.callable) else {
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
                .filter(|ret| {
                    !is_dynamic_annotation(ret)
                        && !ret.starts_with("func(")
                        && !is_self_annotation(ret)
                })
                .cloned()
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
            return None;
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

    /// Returns a deduplicated dotless synthetic import alias (`__mod_0`) for `(path, symbol)`.
    fn ensure_synthetic_module_import(
        &mut self,
        path: String,
        symbol: Option<String>,
        span: Span,
    ) -> String {
        let key = (path.clone(), symbol.clone());
        if let Some(existing) = self.synthetic_module_imports.get(&key) {
            return existing.clone();
        }
        let alias = format!("__mod_{}", self.synthetic_module_imports.len());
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
                if let Some((path, sym, _)) = self.module_chain_spec(&parts) {
                    drop(self.ensure_synthetic_module_import(path, sym, node.span()));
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
        let is_typed_dict = self
            .scope()
            .and_then(|scope| scope.param_types.get(ident))
            .is_some_and(|ty| self.typed_dict_classes.contains(type_head(ty)))
            || self.scope().is_some_and(|scope| {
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
                    && let Some(ty) = self
                        .scope()
                        .and_then(|scope| scope.param_types.get(self.text(val)))
                    && self.typed_dict_classes.contains(type_head(ty))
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

    /// Classifies a call expression right-hand side into a [`BindingSource`].
    fn classify_call_rhs(&self, expr: AstNode<'_>) -> Option<BindingSource> {
        let ks = kinds();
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
        if let Some((root_ty, suffix)) = self.synthetic_chain_receiver_type(iter_node)
            && let Some(callable_idx) = self.scope().map(|scope| scope.callable)
        {
            let slot = "__cast_iter";
            self.hir.bindings.push(Binding::new(
                slot.to_owned(),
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

    /// Binds `with expr as name`.
    fn with_binding(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let Some(value) = node.child_by_field_id(fs.value) else {
            return;
        };
        if value.kind_id() != ks.as_pattern {
            return;
        }
        let (Some(expr), Some(alias)) = (value.named_child(0), value.child_by_field_id(fs.alias))
        else {
            return;
        };
        let target = alias.named_child(0).unwrap_or(alias);
        if target.kind_id() != ks.identifier {
            self.mark_pattern(target);
            return;
        }
        let name = self.text(target).to_owned();
        let source = self.classify_rhs(expr);
        self.bind_local(&name, source, node.span());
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

/// The type an `@(async)contextmanager` generator declared `Iterator[T]` /
/// `Generator[T, ...]` (or their async forms) hands to `with f() as x`: the yielded `T`.
/// The call returns a context manager, but its value is only ever entered, and `x` is what
/// a receiver names.
fn context_manager_return(decorator_names: &[String], declared: &str) -> Option<String> {
    if !decorator_names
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

/// Returns whether an annotation is `Any` or `object` (also `Optional[Any]`): such a value
/// can be anything, so a method call on it must not resolve to the `typing` module.
fn is_dynamic_annotation(annotation: &str) -> bool {
    let cleaned = clean_annotation(annotation).unwrap_or_else(|| annotation.trim().to_owned());
    let head = cleaned.rsplit('.').next().unwrap_or(&cleaned);
    matches!(head, "Any" | "object")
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
    use uhdiff_hir::edge::PossibleReason;
    use uhdiff_hir::hir::{BindingSource, CallableKind, TypeKind, Visibility};

    use super::{clean_annotation, element_type, file, type_references};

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
        assert_eq!(names, ["dep", "read", "read.inner"]);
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
                (Some("app"), "get", Some(1)),
                (None, "Depends", Some(1)),
                (None, "dep", Some(1)),
                (None, "read.inner", Some(1)),
                (Some("utils"), "helper", Some(2)),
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
        assert!(hir.calls.iter().all(|call| call.callee != "build"));
        assert!(hir.calls.iter().any(|call| call.callee == "transform"));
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
        assert_eq!(source_of("other"), None);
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
        assert_eq!(sources_of("t"), Vec::new());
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
        assert_eq!(sources("c"), [&receiver_field]);
        // An arm reading the name it rebinds is still the core's to type: it reads the
        // binding before this one.
        let or_cache = |fallback: BindingSource| BindingSource::OrFallback {
            declared: Some("Cache".to_owned()),
            fallback: Box::new(fallback),
        };
        assert_eq!(
            sources("fallback"),
            [&or_cache(BindingSource::FieldAccess {
                expr: "fallback.next".to_owned(),
            })]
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
            "class Iface:\n",
            "    session_class = Session\n",
            "    provider_class: type[Base] = Default\n",
            "    plain_class: type[Base]\n",
            "    open_class: type[T]\n",
            "    swapped_class = Session\n",
            "    twice_class = Session\n",
            "    twice_class = Other\n",
            "    def open(self, kind: type[Base], any_kind: type[T]):\n",
            "        made = self.session_class()\n",
            "        self.provider_class()\n",
            "        self.plain_class()\n",
            "        self.open_class()\n",
            "        self.swapped_class()\n",
            "        self.twice_class()\n",
            "        kind()\n",
            "        any_kind()\n",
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
        // The class-body value wins over the annotation; a type variable, a reassigned or a
        // receiver-stored attribute names no one class.
        assert_eq!(
            calls,
            [
                ("Session", None),
                ("Default", None),
                ("Base", None),
                ("swapped_class", Some("self")),
                ("twice_class", Some("self")),
                ("Base", None),
                // `self.swapped_class = Other` may run a property setter.
                ("swapped_class", Some("self")),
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
        assert_eq!(source_of("half"), None);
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
        assert!(!hir.bindings.iter().any(|binding| {
            binding.enclosing_callable == Some(inner_idx) && binding.name == "shadowed"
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
}
