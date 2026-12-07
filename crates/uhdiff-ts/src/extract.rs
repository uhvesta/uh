//! Lowers a parsed TypeScript/JavaScript CST into the language-agnostic [`hir::File`].

use alloc::collections::btree_map::Entry;
use alloc::collections::{BTreeMap, BTreeSet};
use core::mem;

use seated_tree::SeatedTree;
use uhdiff_hir::hir::{
    self, Binding, BindingSource, CallSite, Callable, CallableKind, Field, Import, MethodSig,
    Param, ReturnedValue, TypeDecl, TypeKind, Visibility,
};
use uhdiff_hir::parse::treesitter::{ParseError, ParsedTree, Span};

use crate::ast::{
    AstNode, TreeCursor, TsFieldIds, TsKindIds, any_named_child, fields_ts, fields_tsx,
    for_each_named_child, for_each_named_child_cursor, kinds_ts, kinds_tsx, parse_with_ts,
    parse_with_tsx, three_fields, two_fields,
};

/// Globals a script defines on the runtime's global object (`window.X =`, a UMD wrapper's
/// `root.X = factory()`): a child module kept in a sibling file.
#[path = "extract_globals.rs"]
mod globals;

/// Parses TypeScript/JavaScript source text and lowers it directly into a [`hir::File`].
///
/// # Errors
///
/// Returns [`ParseError`] if the parser cannot be initialized or fails to parse.
pub fn file(source: &str) -> Result<hir::File, ParseError> {
    parse_with_ts(source, |parsed| {
        tree_raw(parsed, source, kinds_ts(), fields_ts())
    })
}

/// Parses TSX/JSX source text and lowers it directly into a [`hir::File`].
///
/// # Errors
///
/// Returns [`ParseError`] if the TSX parser cannot be initialized or fails to parse.
pub fn tsx_file(source: &str) -> Result<hir::File, ParseError> {
    parse_with_tsx(source, |parsed| {
        tree_raw(parsed, source, kinds_tsx(), fields_tsx())
    })
}

/// Parses JavaScript source text (`.js` / `.mjs` / `.cjs`, or JSX with `jsx`) and lowers it.
///
/// It lowers as TypeScript, except that every parameter is optional, as a JavaScript call may
/// pass fewer arguments than the function declares (`f(1)` for `function f(a, b, c)`).
///
/// # Errors
///
/// Returns [`ParseError`] if the parser cannot be initialized or fails to parse.
pub fn js_file(source: &str, jsx: bool) -> Result<hir::File, ParseError> {
    let mut hir = if jsx {
        tsx_file(source)?
    } else {
        file(source)?
    };
    for callable in &mut hir.callables {
        callable.optional_params = u32::try_from(callable.params.len()).unwrap_or(u32::MAX);
    }
    Ok(hir)
}

/// Lowers an already-parsed TypeScript/TSX [`ParsedTree`] into a [`hir::File`].
#[must_use]
pub fn tree(_parsed: &ParsedTree, source: &str) -> hir::File {
    parse_with_ts(source, |parsed| {
        tree_raw(parsed, source, kinds_ts(), fields_ts())
    })
    .unwrap_or_default()
}

/// Lowers a [`SeatedTree`] into a [`hir::File`] using cached kind/field IDs.
fn tree_raw(
    parsed: &SeatedTree<'_>,
    source: &str,
    ks: &'static TsKindIds,
    fs: &'static TsFieldIds,
) -> hir::File {
    let root = AstNode::new(parsed.root_node());
    let mut lowerer = Lowerer {
        source,
        ks,
        fs,
        hir: hir::File::default(),
        file_span: root.span(),
        local_exports: BTreeSet::new(),
        is_module: false,
        nested: Vec::new(),
        local_names: Vec::new(),
        captures: Vec::new(),
        top_level_names: BTreeSet::new(),
        namespace_members: BTreeMap::new(),
        ns_stack: Vec::new(),
        ns_callables: BTreeMap::new(),
        ns_spans: BTreeMap::new(),
        ns_children: BTreeMap::new(),
        object_members: BTreeMap::new(),
        member_aliases: BTreeMap::new(),
        static_method_aliases: BTreeMap::new(),
        overload_arities: BTreeMap::new(),
        call_sig_arities: BTreeMap::new(),
        fn_arities: BTreeMap::new(),
        object_return_fields: BTreeMap::new(),
        class_bases: BTreeMap::new(),
        generic_fields: BTreeMap::new(),
        declared_types: BTreeSet::new(),
        in_global_augmentation: false,
        prototype_types: BTreeMap::new(),
        top_object_literals: BTreeMap::new(),
        interface_sigs: BTreeMap::new(),
        narrowed_members: Vec::new(),
        known_map_values: BTreeMap::new(),
        top_var_types: BTreeMap::new(),
        typeof_fn_aliases: BTreeMap::new(),
        fn_return_types: BTreeMap::new(),
        generic_fn_names: BTreeSet::new(),
        ret_obj_methods: Vec::new(),
        returned_callables: BTreeMap::new(),
        local_call_callees: Vec::new(),
        local_uniform_objects: Vec::new(),
        init_stmt: None,
        init_span: None,
        module_init: None,
        lowered_fns: BTreeSet::new(),
        callback_hosts: BTreeMap::new(),
        function_names: BTreeSet::new(),
        namespace_imports: BTreeSet::new(),
        module_call_aliases: BTreeSet::new(),
        iface_methods: Vec::new(),
        class_used_names: BTreeSet::new(),
        published_exports: Vec::new(),
        published_fn_visibility: BTreeSet::new(),
    };
    let mut top_names = BTreeSet::new();
    for_each_named_child(root, |child| {
        if let Some(name) = lowerer.declared_name(child) {
            let _: bool = top_names.insert(name.to_owned());
        }
    });
    lowerer.top_level_names = top_names;
    for_each_named_child(root, |child| lowerer.scan_namespace(child));
    lowerer.scan_exports(root);
    lowerer.scan_object_members(root);
    lowerer.scan_function_names(root);
    lowerer.scan_top_metadata(root);
    lowerer.scan_class_uses(root);
    lowerer.statements(root);
    lowerer.finish_module_init();
    lowerer.finish_published_exports();
    lowerer.finish_interface_methods();
    lowerer.finalize_namespaces();
    lowerer.finish_prototype_types();
    lowerer.copy_captures();
    publish_returned_functions(&mut lowerer.hir);
    lowerer.hir.is_module = lowerer.is_module;
    lowerer.hir
}

/// A nested function another callable returns ([`Callable::returned_values`]) escapes its
/// scope as a value: whoever holds the result calls it, from any file (`const ky =
/// createInstance(); export default ky;`), so it is as visible as a value can be.
fn publish_returned_functions(file: &mut hir::File) {
    let returned: BTreeSet<String> = file
        .callables
        .iter()
        .flat_map(|callable| callable.returned_values.iter())
        .filter(|value| value.qualifier.is_none())
        .filter_map(|value| value.name.clone())
        .collect();
    if returned.is_empty() {
        return;
    }
    for callable in &mut file.callables {
        if callable.owner_type.is_none()
            && callable.visibility == Visibility::File
            && returned.contains(&callable.name)
        {
            callable.visibility = Visibility::Public;
        }
    }
}

/// What the walker knows about the class whose member it is lowering.
#[derive(Debug, Default)]
struct ClassCtx {
    /// Class name (the owner type of its members).
    name: String,
    /// Simple name of the `extends` base class, when it is a plain (possibly dotted) name.
    base: Option<String>,
    /// Names of the members the class declares itself.
    members: BTreeSet<String>,
    /// The class's own type parameters (`T` in `class Box<T>`), never workspace types.
    type_params: Vec<String>,
    /// Upper bounds of the class's type parameters (`T extends Upper` maps `"T"` to `"Upper"`).
    type_param_bounds: BTreeMap<String, String>,
    /// Instance field method aliases (`augment = this.extend` maps `"augment"` to `"extend"`).
    method_aliases: BTreeMap<String, String>,
    /// Object-literal fields initialized in the constructor (`this.interceptors = { request: new InterceptorManager() }`),
    /// mapping `(field_name, prop_name)` to the constructed type name.
    this_object_fields: BTreeMap<(String, String), String>,
    /// Whether this is a module-level object literal of methods (`const api = { get() {} }`)
    /// lowered as a type with static methods: `this` in its methods is the object itself.
    object_literal: bool,
}

/// Synthesized return-struct state for a callable returning an object literal exposing nested
/// functions (`(synth_type_name, self_binding_name, local_name -> exposed_key)`).
#[derive(Debug)]
struct RetObjMethods {
    /// Synthetic struct type name (`__ret_<fn>`).
    synth_name: String,
    /// Local binding name holding the synthetic struct inside the factory body.
    self_binding: String,
    /// Maps local nested function name -> exposed property key on the struct.
    local_to_key: BTreeMap<String, String>,
}

/// Export metadata recorded for a unique top-level object literal (`const API = { ... }`)
/// so `module.exports = API` / `export default API` can publish its entries and members.
#[derive(Debug, Clone)]
struct TopObjectInfo {
    /// Named entries `(key, target_ident)` (shorthand `build` or `renamed: helper`).
    named: Vec<(String, String)>,
    /// Default-export member entries for [`hir::File::default_export_members`].
    members: Vec<hir::ExportMember>,
}

/// Method shape collected from an unannotated function returning object literals.
struct ReturnedObjShape<'tree> {
    /// Exposed property key -> local nested function name in `frame`.
    named_methods: BTreeMap<String, String>,
    /// Inline `(name, func_node, span, is_property, is_arrow)` entries.
    inline_methods: Vec<(String, AstNode<'tree>, Span, bool, bool)>,
}

/// Parameter and return types of an interface `method_signature`, with type-parameter
/// upper bounds and `this` resolved for contextual typing of factory object-literal methods.
#[derive(Debug, Default)]
struct InterfaceMethodInfo {
    /// Parameter types in declaration order (empty string when unknown or unbounded).
    param_types: Vec<String>,
    /// Return type (empty string when unknown or void).
    return_type: String,
}

/// Where a body walk is: the enclosing callable and class.
#[derive(Debug, Clone, Copy)]
struct Scope<'ctx> {
    /// Index of the enclosing callable in [`hir::File::callables`].
    callable: Option<usize>,
    /// Class whose member body is being walked.
    class: Option<&'ctx ClassCtx>,
}

/// The parameter list of a callable, lowered.
#[derive(Debug, Default)]
struct Params {
    /// Named parameters in order (destructured ones have no name).
    list: Vec<Param>,
    /// Whether the last parameter is a rest parameter (`...args`).
    is_variadic: bool,
    /// Trailing optional parameters (`b?`, `b = 1`).
    optional: u32,
    /// Constructor parameter properties (`constructor(private dep: Dep)`).
    properties: Vec<Field>,
    /// Names bound by destructured parameters (`({error, retryCount}) => ...`).
    destructured: Vec<String>,
    /// Explicit TypeScript `this: Type` parameter type, if declared.
    this_type: Option<String>,
}

/// One callable declaration to emit.
#[derive(Debug)]
struct Decl<'tree> {
    /// Declared name.
    name: String,
    /// Function, method or constructor.
    kind: CallableKind,
    /// The node holding `parameters` / `body` / `return_type`.
    func: AstNode<'tree>,
    /// Span of the whole declaration.
    span: Span,
    /// `static` member.
    is_static: bool,
    /// Getter (`get x()`), read as a property.
    is_property: bool,
    /// Declared visibility.
    visibility: Visibility,
}

/// Lowering state for one file.
#[derive(Debug)]
struct Lowerer<'src> {
    /// File source text.
    source: &'src str,
    /// Cached grammar kind IDs for this file's grammar (TS or TSX).
    ks: &'static TsKindIds,
    /// Cached grammar field IDs for this file's grammar (TS or TSX).
    fs: &'static TsFieldIds,
    /// HIR under construction.
    hir: hir::File,
    /// Span of the whole file (scope of top-level bindings).
    file_span: Span,
    /// Names exported by `export { a, b }` / `export default a` without a source.
    local_exports: BTreeSet<String>,
    /// Whether the file is an ES module (has an `import` / `export`).
    is_module: bool,
    /// Per enclosing function body, innermost last: the nested functions it declares (simple
    /// name to qualified callable name `outer.inner`), or `None` where a parameter of that
    /// name shadows an outer one (or two declarations share it).
    nested: Vec<Vec<(String, Option<String>)>>,
    /// Parameter and local-variable names bound in each enclosing callable body, innermost
    /// last, so top-level object member aliases are skipped when shadowed.
    local_names: Vec<BTreeSet<String>>,
    /// Nested callables that capture their enclosing callable's bindings: enclosing index,
    /// nested index, nested span, and whether `this` is captured too (arrows only).
    captures: Vec<(usize, usize, Span, bool)>,
    /// Names declared by the file's own top-level statements (outside any namespace).
    top_level_names: BTreeSet<String>,
    /// For each top-level `namespace ns {}`, the member names it lowers under their simple
    /// names (those not shadowed by a top-level name), so `ns.Member` resolves to `Member`.
    namespace_members: BTreeMap<String, BTreeSet<String>>,
    /// Active enclosing namespace path segments during lowering (e.g. `["Outer", "Inner"]`).
    ns_stack: Vec<String>,
    /// For each qualified namespace path (e.g. `"Outer.Inner"`), the callable member names
    /// declared directly in that namespace (for bare-call qualification inside the namespace).
    ns_callables: BTreeMap<String, BTreeSet<String>>,
    /// Representative source span for each qualified namespace path.
    ns_spans: BTreeMap<String, Span>,
    /// Nested namespace children: `parent_path -> [(child_name, full_child_path, span)]`.
    ns_children: BTreeMap<String, Vec<(String, String, Span)>>,
    /// For each top-level `const obj = { ... }` object literal, explicit entries `key: ident`
    /// (and shorthand `ident`) not overwritten by a later entry or spread, so `obj.key.m()`
    /// rewrites to `ident.m()` and `obj.key()` to `ident()` when `obj` is not shadowed.
    object_members: BTreeMap<String, BTreeMap<String, String>>,
    /// For each top-level `const alias = Obj.prop`, maps `alias` to `"Obj.prop"` so chained
    /// calls `alias().m()` rewrite to `Obj.prop().m()` when `alias` is unshadowed.
    member_aliases: BTreeMap<String, String>,
    /// For each class `static field = topLevelFn`, maps `(ClassName, field)` to `topLevelFn`.
    static_method_aliases: BTreeMap<(String, String), String>,
    /// For top-level `function_signature` overloads, maps function name to
    /// `(min_required_params, any_variadic)`.
    overload_arities: BTreeMap<String, (usize, bool)>,
    /// For top-level `type` / `interface` call signatures (`{ (...): ... }`), maps type name
    /// to `(min_required_params, any_variadic)`.
    call_sig_arities: BTreeMap<String, (usize, bool)>,
    /// Maps function names (top-level or qualified nested) to `(min_required, max_params, is_variadic)`
    /// for disambiguating curried `returned_callables` targets.
    fn_arities: BTreeMap<String, (usize, usize, bool)>,
    /// For same-file functions and class methods returning an inline `object_type`, maps
    /// `(owner_class_opt, callable_name)` to `{ field_name -> field_type }`.
    object_return_fields: BTreeMap<(Option<String>, String), BTreeMap<String, String>>,
    /// Maps each same-file class name to its direct `extends` base class simple name.
    class_bases: BTreeMap<String, String>,
    /// For same-file generic classes, maps class name to `(type_param_names, [(field_name, field_type)])`.
    #[expect(clippy::type_complexity, reason = "compact generic class field table")]
    generic_fields: BTreeMap<String, (Vec<String>, Vec<(String, String)>)>,
    /// Names of same-file top-level `interface` and `class` declarations.
    declared_types: BTreeSet<String>,
    /// Whether lowering is currently inside `declare global { ... }`, where interface method
    /// declarations augment ambient globals and must not emit `Callable` declaration nodes.
    in_global_augmentation: bool,
    /// Owners of top-level `Owner.prototype.m = fn` assignments awaiting `TypeDecl` synthesis
    /// if no `class Owner` was declared in the file.
    prototype_types: BTreeMap<String, Span>,
    /// Unique top-level `const`/`let`/`var` object literals (`None` when redeclared).
    top_object_literals: BTreeMap<String, Option<TopObjectInfo>>,
    /// For same-file `interface` declarations, maps `iface_name -> method_name -> signature info`
    /// for contextual typing of factory object-literal methods.
    interface_sigs: BTreeMap<String, BTreeMap<String, InterfaceMethodInfo>>,
    /// Active `member_expr instanceof Type` narrowings `(member_text, type_name, scope_span)`.
    narrowed_members: Vec<(String, String, Span)>,
    /// Maps field/local names declared as `Map<K, V>` / `WeakMap<K, V>` in this file to `V`.
    known_map_values: BTreeMap<String, String>,
    /// Maps top-level `const x = new T(...)` / `const x: T` names to `T` (for ternary typing).
    top_var_types: BTreeMap<String, String>,
    /// Maps top-level `let/const alias: typeof target` names to `target`.
    typeof_fn_aliases: BTreeMap<String, String>,
    /// Maps top-level function names to their explicit or inferred return type (including
    /// synthetic `__ret_<fn>` object-literal return types), for `ReturnType<typeof fn>`.
    fn_return_types: BTreeMap<String, String>,
    /// Top-level function names that declare type parameters (`<T>`), whose return types
    /// remain uninstantiated until called.
    generic_fn_names: BTreeSet<String>,
    /// Parallel to [`Self::nested`]: when an enclosing callable returns an object literal
    /// exposing local nested functions, holds its synthetic struct metadata.
    ret_obj_methods: Vec<Option<RetObjMethods>>,
    /// Maps top-level function names to the qualified/module callables they return (for
    /// curried calls like `makeFactory(cfg)(arg)` or `create<State>()(init)`).
    returned_callables: BTreeMap<String, Vec<String>>,
    /// Per enclosing callable body, maps local variable names initialized by a call (`const a = f()`)
    /// to their normalized callee key (`"f"`), for uniform object-literal indexing.
    local_call_callees: Vec<BTreeMap<String, String>>,
    /// Per enclosing callable body, maps local object-literal variables whose properties all
    /// share the same call callee to a representative property identifier (`loaders -> query`).
    local_uniform_objects: Vec<BTreeMap<String, String>>,
    /// The module-level statement whose code is being lowered, while it runs when the module
    /// is evaluated: call sites found outside any function belong to `module_init`.
    init_stmt: Option<Span>,
    /// First through last module-level statement holding a call site `module_init` owns.
    init_span: Option<Span>,
    /// Index of the file's `module_init` initializer ([`Callable::is_initializer`]), once one
    /// was needed.
    module_init: Option<usize>,
    /// Start bytes of the function nodes (and object/class `method_definition`s) lowered as
    /// callables of their own: a walk of the code around them skips their bodies.
    lowered_fns: BTreeSet<usize>,
    /// Inline function values written directly as a call's argument, by start byte: the
    /// call's span and the argument's 0-based position. Their untyped parameters are
    /// [`BindingSource::LambdaParam`]s (what the callee passes them is its to say).
    callback_hosts: BTreeMap<usize, (Span, u32)>,
    /// Module-level names bound to a function (declarations, `const f = () => ..`, imports),
    /// so an identifier argument naming one is a function reference.
    function_names: BTreeSet<String>,
    /// Local names of namespace imports (`import * as ns from ".."`, `const m = require("..")`).
    namespace_imports: BTreeSet<String>,
    /// Local names of `const m = require("./rel")`: calling one (`m()`) calls the module's
    /// default export (`module.exports = function`).
    module_call_aliases: BTreeSet<String>,
    /// Interface method declarations, emitted once the file is lowered
    /// ([`Self::finish_interface_methods`]).
    iface_methods: Vec<Callable>,
    /// Names the file uses as a class: in a type, `new X`, `instanceof X` or `extends X`. An
    /// imported such name passed as a value (`isErrorType(e, HTTPError)`) is a class object,
    /// not a function reference.
    class_used_names: BTreeSet<String>,
    /// `(key, value, span)` per named entry of an object literal that is the module's exports
    /// (`module.exports = { parse, run: runAll }`, a UMD factory's result), applied once
    /// every callable is lowered ([`Self::finish_published_exports`]).
    published_exports: Vec<(String, String, Span)>,
    /// Module-level callable names exported as members of `export const api = { fn }` that
    /// should become `Visibility::Public` even if declared after `api`.
    published_fn_visibility: BTreeSet<String>,
}

impl<'src> Lowerer<'src> {
    /// Text of `node`.
    fn text(&self, node: AstNode<'_>) -> &'src str {
        node.text(self.source)
    }

    /// Records the names a file exports locally and whether it is an ES module.
    fn scan_exports(&mut self, root: AstNode<'_>) {
        let ks = self.ks;
        let fs = self.fs;
        for_each_named_child(root, |child| {
            let ck = child.kind_id();
            if ck == ks.import_statement {
                self.is_module = true;
            } else if ck == ks.export_statement {
                self.is_module = true;
                let (source_opt, value_opt) = two_fields(child, fs.source, fs.value);
                if source_opt.is_some() {
                    return;
                }
                if let Some(value) = value_opt.map(|val| unwrap_expr(val, ks)) {
                    let vk = value.kind_id();
                    if vk == ks.identifier {
                        let _: bool = self.local_exports.insert(self.text(value).to_owned());
                    } else if vk == ks.object {
                        // `export default { findKey, hasOwnProp: hasOwnProperty }` exports
                        // the functions its entries name.
                        for_each_named_child(value, |member| {
                            let mk = member.kind_id();
                            let named = if mk == ks.shorthand_property_identifier {
                                Some(member)
                            } else if mk == ks.pair {
                                member
                                    .child_by_field_id(fs.value)
                                    .map(|val| unwrap_expr(val, ks))
                                    .filter(|entry| entry.kind_id() == ks.identifier)
                            } else {
                                None
                            };
                            if let Some(ident) = named {
                                let _: bool =
                                    self.local_exports.insert(self.text(ident).to_owned());
                            }
                        });
                    } else {
                        // Any other default export names no local function.
                    }
                }
                for_each_named_child(child, |clause| {
                    if clause.kind_id() == ks.export_clause {
                        for_each_named_child(clause, |spec| {
                            if let Some(name) = spec.child_by_field_id(fs.name) {
                                let _: bool = self.local_exports.insert(self.text(name).to_owned());
                            }
                        });
                    }
                });
                // `export function f() {}` / `export const o = ..`: exported under its name.
                if let Some(decl) = child.child_by_field_id(fs.declaration) {
                    if let Some(name) = self.declared_name(decl) {
                        let _: bool = self.local_exports.insert(name.to_owned());
                    } else if decl.kind_id() == ks.lexical_declaration
                        || decl.kind_id() == ks.variable_declaration
                    {
                        for_each_named_child(decl, |declarator| {
                            if let Some(name) = declarator
                                .child_by_field_id(fs.name)
                                .filter(|name| name.kind_id() == ks.identifier)
                            {
                                let _: bool = self.local_exports.insert(self.text(name).to_owned());
                            }
                        });
                    } else {
                        // Another declaration exports no value name.
                    }
                }
            } else {
                // Other top-level statement.
            }
        });
    }

    /// Records explicit identifier members of top-level object literals (`const z = { ...,
    /// iso: _iso }`) so calls through them resolve to the aliased namespace or function.
    fn scan_object_members(&mut self, root: AstNode<'_>) {
        let ks = self.ks;
        let fs = self.fs;
        let mut seen = BTreeSet::new();
        for_each_named_child(root, |child| {
            let decl_node = if child.kind_id() == ks.export_statement {
                let Some(inner) = child.child_by_field_id(fs.declaration) else {
                    return;
                };
                inner
            } else {
                child
            };
            let dk = decl_node.kind_id();
            if dk != ks.lexical_declaration && dk != ks.variable_declaration {
                return;
            }
            for_each_named_child(decl_node, |declarator| {
                if declarator.kind_id() != ks.variable_declarator {
                    return;
                }
                let (Some(name_node), Some(init_raw)) = two_fields(declarator, fs.name, fs.value)
                else {
                    return;
                };
                if name_node.kind_id() != ks.identifier {
                    return;
                }
                let obj_name = self.text(name_node).to_owned();
                if !seen.insert(obj_name.clone()) {
                    drop(self.object_members.remove(&obj_name));
                    return;
                }
                let init_node = unwrap_expr(init_raw, ks);
                if init_node.kind_id() != ks.object {
                    return;
                }
                let members = extract_object_members(init_node, self.source, ks, fs);
                if !members.is_empty() {
                    drop(self.object_members.insert(obj_name, members));
                }
            });
        });
        self.scan_member_assignments(root);
    }

    /// Records the functions module-level statements assign to a member of a top-level
    /// name (`f.create = (n) => ..`, `api.run = function () {}`): each is the callable
    /// [`Self::module_functions`] lowers under that member path (`f.create`), which a call
    /// `f.create()` in the file reaches ([`Self::resolve_object_member`]). `exports.x` /
    /// `module.exports.x` are `CommonJS` exports, lowered under their own names.
    fn scan_member_assignments(&mut self, root: AstNode<'_>) {
        let ks = self.ks;
        let fs = self.fs;
        for_each_named_child(root, |stmt| {
            if stmt.kind_id() != ks.expression_statement {
                return;
            }
            let Some(assign) = stmt
                .named_child(0)
                .filter(|expr| expr.kind_id() == ks.assignment_expression)
            else {
                return;
            };
            let (Some(left), Some(right)) = two_fields(assign, fs.left, fs.right) else {
                return;
            };
            if left.kind_id() != ks.member_expression
                || !ks.is_function_value(unwrap_fn(right, ks).kind_id())
            {
                return;
            }
            let (Some(object), Some(property)) = two_fields(left, fs.object, fs.property) else {
                return;
            };
            if object.kind_id() != ks.identifier || property.kind_id() != ks.property_identifier {
                return;
            }
            let (owner, member) = (self.text(object), self.text(property));
            if matches!(owner, "exports" | "module") {
                return;
            }
            drop(
                self.object_members
                    .entry(owner.to_owned())
                    .or_default()
                    .insert(member.to_owned(), format!("{owner}.{member}")),
            );
        });
    }

    /// Pre-scans top-level declarations for metadata needed during lowering: member aliases,
    /// static method aliases, function overload signatures, call-signature aliases, inline object
    /// return types, and generic class fields for `extends Base<Args>` specialization.
    fn scan_top_metadata(&mut self, root: AstNode<'_>) {
        let ks = self.ks;
        let fs = self.fs;
        let mut seen_aliases = BTreeSet::new();
        let mut top_fns: Vec<(String, AstNode<'_>)> = Vec::new();
        for_each_named_child(root, |child| {
            let decl_node = if child.kind_id() == ks.export_statement {
                let Some(inner) = child.child_by_field_id(fs.declaration) else {
                    return;
                };
                inner
            } else {
                child
            };
            let dk = decl_node.kind_id();
            if dk == ks.lexical_declaration || dk == ks.variable_declaration {
                self.scan_member_aliases(decl_node, &mut seen_aliases);
                for_each_named_child(decl_node, |declarator| {
                    if declarator.kind_id() == ks.variable_declarator
                        && let Some((name, func)) = self.function_declarator(declarator)
                    {
                        if !self.type_param_names(func).is_empty() {
                            let _: bool = self.generic_fn_names.insert(name.clone());
                        }
                        self.record_fn_arity(&name, func);
                        top_fns.push((name, func));
                    }
                });
            } else if dk == ks.function_signature {
                self.scan_overload_signature(decl_node);
            } else if dk == ks.function_declaration || dk == ks.generator_function_declaration {
                if let Some(name_node) = decl_node.child_by_field_id(fs.name) {
                    let fn_name = self.text(name_node);
                    if !self.type_param_names(decl_node).is_empty() {
                        let _: bool = self.generic_fn_names.insert(fn_name.to_owned());
                    }
                    let fn_bounds = self.type_param_bounds(decl_node);
                    self.record_object_return(None, fn_name, decl_node, &fn_bounds);
                    self.record_fn_arity(fn_name, decl_node);
                    top_fns.push((fn_name.to_owned(), decl_node));
                }
            } else if dk == ks.class_declaration || dk == ks.abstract_class_declaration {
                self.scan_class_metadata(decl_node);
            } else if dk == ks.interface_declaration {
                self.scan_interface_metadata(decl_node);
            } else if dk == ks.type_alias_declaration {
                self.scan_type_alias_metadata(decl_node);
            } else {
                // Other declaration.
            }
        });
        // Fixed-point over top-level functions (up to 4 passes) so `create = ... impl(init) : impl`
        // resolves regardless of declaration order.
        for _ in 0..4_u8 {
            let before_ret = self.fn_return_types.len();
            let before_call = self.returned_callables.len();
            for (fn_name, func_node) in &top_fns {
                self.scan_top_fn_return(fn_name, *func_node);
            }
            if self.fn_return_types.len() == before_ret
                && self.returned_callables.len() == before_call
            {
                break;
            }
        }
    }

    /// Records `(min_required, max_params, is_variadic)` for a function node under `fn_name`.
    fn record_fn_arity(&mut self, fn_name: &str, func_node: AstNode<'_>) {
        let params = self.params(func_node);
        let optional_count = usize::try_from(params.optional).unwrap_or(0);
        let rest_count = usize::from(params.is_variadic);
        let max_params = params.list.len().saturating_sub(rest_count);
        let min_req = max_params.saturating_sub(optional_count);
        let entry = self.fn_arities.entry(fn_name.to_owned()).or_insert((
            min_req,
            max_params,
            params.is_variadic,
        ));
        if min_req < entry.0 {
            entry.0 = min_req;
        }
        if max_params > entry.1 {
            entry.1 = max_params;
        }
        entry.2 = entry.2 || params.is_variadic;
    }

    /// Computes `(min_required, is_variadic)` for a signature node (`function_signature` or `call_signature`).
    fn sig_arity(&self, sig_node: AstNode<'_>) -> (usize, bool) {
        let params = self.params(sig_node);
        let optional_count = usize::try_from(params.optional).unwrap_or(0);
        let rest_count = usize::from(params.is_variadic);
        let required = params
            .list
            .len()
            .saturating_sub(optional_count)
            .saturating_sub(rest_count);
        (required, params.is_variadic)
    }

    /// Records top-level `const alias = Obj.prop` bindings (unique declarations only).
    fn scan_member_aliases(&mut self, decl_node: AstNode<'_>, seen: &mut BTreeSet<String>) {
        let ks = self.ks;
        let fs = self.fs;
        for_each_named_child(decl_node, |declarator| {
            if declarator.kind_id() != ks.variable_declarator {
                return;
            }
            let (Some(name_node), Some(init_raw)) = two_fields(declarator, fs.name, fs.value)
            else {
                return;
            };
            if name_node.kind_id() != ks.identifier {
                return;
            }
            let alias_name = self.text(name_node).to_owned();
            if !seen.insert(alias_name.clone()) {
                drop(self.member_aliases.remove(&alias_name));
                return;
            }
            let init_node = unwrap_expr(init_raw, ks);
            if init_node.kind_id() == ks.member_expression {
                let target_text = self.text(init_node);
                if is_dotted_name(target_text) {
                    drop(
                        self.member_aliases
                            .insert(alias_name, target_text.to_owned()),
                    );
                }
            } else if let Some(bound_member) = self.bound_method_target(init_node) {
                drop(self.member_aliases.insert(alias_name, bound_member));
            } else {
                // Other initializer.
            }
        });
    }

    /// Records the minimum required parameter count and variadic flag of a `function_signature`.
    fn scan_overload_signature(&mut self, sig_node: AstNode<'_>) {
        let Some(name_node) = sig_node.child_by_field_id(self.fs.name) else {
            return;
        };
        let fn_name = self.text(name_node).to_owned();
        let (required, is_variadic) = self.sig_arity(sig_node);
        record_arity(&mut self.overload_arities, fn_name, required, is_variadic);
    }

    /// Pre-scans a top-level `type_alias_declaration` for `call_signature` overloads inside
    /// `object_type` or `intersection_type` bodies.
    fn scan_type_alias_metadata(&mut self, alias_node: AstNode<'_>) {
        let (Some(name_node), Some(val_node)) = two_fields(alias_node, self.fs.name, self.fs.value)
        else {
            return;
        };
        let type_name = self.text(name_node).to_owned();
        self.scan_type_call_signatures(&type_name, val_node);
    }

    /// Scans `call_signature` nodes inside `object_type` / `interface_body` (or `intersection_type`
    /// members) and records their minimum arity under `type_name` in [`Self::call_sig_arities`].
    fn scan_type_call_signatures(&mut self, type_name: &str, body_or_type: AstNode<'_>) {
        let ks = self.ks;
        let mut members = Vec::new();
        collect_intersection(body_or_type, ks, &mut members);
        for member in members {
            for_each_named_child(member, |child| {
                if child.kind_id() == ks.call_signature {
                    let (required, is_variadic) = self.sig_arity(child);
                    record_arity(
                        &mut self.call_sig_arities,
                        type_name.to_owned(),
                        required,
                        is_variadic,
                    );
                }
            });
        }
    }

    /// Pre-scans a class declaration for base class, generic fields, static method aliases, and
    /// methods returning inline `object_type` literals.
    fn scan_class_metadata(&mut self, class_node: AstNode<'_>) {
        let ks = self.ks;
        let fs = self.fs;
        let (Some(name_node), body_opt) = two_fields(class_node, fs.name, fs.body) else {
            return;
        };
        let class_name = self.text(name_node).to_owned();
        let _: bool = self.declared_types.insert(class_name.clone());
        let type_param_names = self.type_param_names(class_node);
        let class_bounds = self.type_param_bounds(class_node);
        for_each_named_child(class_node, |heritage| {
            if heritage.kind_id() != ks.class_heritage {
                return;
            }
            for_each_named_child(heritage, |clause| {
                if clause.kind_id() == ks.extends_clause
                    && let Some(base_val) = clause.child_by_field_id(fs.value)
                {
                    let base_text = self.text(base_val);
                    if is_dotted_name(base_text) {
                        drop(
                            self.class_bases
                                .insert(class_name.clone(), base_text.to_owned()),
                        );
                    }
                }
            });
        });
        let mut typed_fields = Vec::new();
        if let Some(body) = body_opt {
            for_each_named_child(body, |member| {
                let mk = member.kind_id();
                if mk == ks.method_definition {
                    let Some(mem_name_node) = member.child_by_field_id(fs.name) else {
                        return;
                    };
                    let mem_name = self.text(mem_name_node);
                    let merged_bounds =
                        merge_bounds(&class_bounds, &self.type_param_bounds(member));
                    self.record_object_return(Some(&class_name), mem_name, member, &merged_bounds);
                } else if mk == ks.public_field_definition {
                    let (Some(mem_name_node), ty_node_opt, val_raw_opt) =
                        three_fields(member, fs.name, fs.type_, fs.value)
                    else {
                        return;
                    };
                    let mem_name = self.text(mem_name_node);
                    if let Some(ty_node) = ty_node_opt {
                        let ty_text = self.type_text(ty_node);
                        if !ty_text.is_empty() {
                            typed_fields.push((mem_name.to_owned(), ty_text));
                        }
                    }
                    let mods = self.modifiers(member, mem_name_node);
                    if mods.contains(&"static")
                        && let Some(val_node) = val_raw_opt.map(|val| unwrap_expr(val, ks))
                        && val_node.kind_id() == ks.identifier
                    {
                        let target_ident = self.text(val_node);
                        if self.top_level_names.contains(target_ident) {
                            drop(self.static_method_aliases.insert(
                                (class_name.clone(), mem_name.to_owned()),
                                target_ident.to_owned(),
                            ));
                        }
                    }
                } else {
                    // Other class body member.
                }
            });
        }
        if !type_param_names.is_empty() && !typed_fields.is_empty() {
            drop(
                self.generic_fields
                    .insert(class_name, (type_param_names, typed_fields)),
            );
        }
    }

    /// Pre-scans a top-level `interface_declaration` for its name and method signatures
    /// (with type-parameter upper bounds and `this` resolved) for contextual typing, plus
    /// any `call_signature` overloads for callable interface aliases.
    fn scan_interface_metadata(&mut self, iface_node: AstNode<'_>) {
        let ks = self.ks;
        let fs = self.fs;
        let (Some(name_node), body_opt) = two_fields(iface_node, fs.name, fs.body) else {
            return;
        };
        let iface_name = self.text(name_node).to_owned();
        let _: bool = self.declared_types.insert(iface_name.clone());
        let iface_bounds = self.type_param_bounds(iface_node);
        let mut method_map: BTreeMap<String, InterfaceMethodInfo> = BTreeMap::new();
        if let Some(body) = body_opt {
            self.scan_type_call_signatures(&iface_name, body);
            for_each_named_child(body, |member| {
                if member.kind_id() != ks.method_signature {
                    return;
                }
                let (Some(mem_name_node), ret_opt) = two_fields(member, fs.name, fs.return_type)
                else {
                    return;
                };
                let method_name = self.text(mem_name_node).to_owned();
                let merged_bounds = merge_bounds(&iface_bounds, &self.type_param_bounds(member));
                let params = self.params(member);
                let return_type = ret_opt.map_or_else(String::new, |ret| {
                    let raw = self.type_text(ret);
                    let with_this = substitute_this_type(&raw, &iface_name);
                    substitute_bound(&with_this, &merged_bounds)
                });
                let entry = method_map.entry(method_name).or_default();
                if entry.return_type.is_empty() && is_concrete_type_name(&return_type) {
                    entry.return_type = return_type;
                }
                for (idx, param) in params.list.into_iter().enumerate() {
                    let param_ty = substitute_bound(&param.type_name, &merged_bounds);
                    if let Some(slot) = entry.param_types.get_mut(idx) {
                        if !is_concrete_type_name(slot) && is_concrete_type_name(&param_ty) {
                            *slot = param_ty;
                        }
                    } else {
                        entry.param_types.push(param_ty);
                    }
                }
            });
        }
        if !method_map.is_empty() {
            drop(self.interface_sigs.insert(iface_name, method_map));
        }
    }

    /// Records the fields of an inline `object_type` return annotation on `func_node`, if any.
    fn record_object_return(
        &mut self,
        owner: Option<&str>,
        callable_name: &str,
        func_node: AstNode<'_>,
        bounds: &BTreeMap<String, String>,
    ) {
        let ks = self.ks;
        let fs = self.fs;
        let Some(ret_ann) = func_node.child_by_field_id(fs.return_type) else {
            return;
        };
        let Some(obj_ty) =
            unwrap_type_node(ret_ann, ks).filter(|node| node.kind_id() == ks.object_type)
        else {
            return;
        };
        let mut field_map = BTreeMap::new();
        for_each_named_child(obj_ty, |prop| {
            if prop.kind_id() != ks.property_signature {
                return;
            }
            let (Some(prop_name_node), Some(prop_ty_node)) = two_fields(prop, fs.name, fs.type_)
            else {
                return;
            };
            let raw_ty = self.type_text(prop_ty_node);
            let prop_ty = substitute_bound(&raw_ty, bounds);
            if is_concrete_type_name(&prop_ty) {
                drop(field_map.insert(self.text(prop_name_node).to_owned(), prop_ty));
            }
        });
        if !field_map.is_empty() {
            drop(self.object_return_fields.insert(
                (owner.map(str::to_owned), callable_name.to_owned()),
                field_map,
            ));
        }
    }

    /// Scans a top-level function declaration to record its explicit or inferred return type
    /// (for `ReturnType<typeof fn>`) and any returned callable(s) (for curried calls).
    fn scan_top_fn_return(&mut self, fn_name: &str, func_node: AstNode<'_>) {
        let fs = self.fs;
        let fn_tparams = self.type_param_names(func_node);
        let (ret_opt, body_opt) = two_fields(func_node, fs.return_type, fs.body);
        let has_concrete_non_fn_ret = if let Some(ret) = ret_opt {
            let ret_ty = self.type_text(ret);
            if is_concrete_type_name(&ret_ty) {
                drop(
                    self.fn_return_types
                        .insert(fn_name.to_owned(), ret_ty.clone()),
                );
                !ret_ty.starts_with("func(")
            } else {
                false
            }
        } else {
            false
        };
        if has_concrete_non_fn_ret {
            return;
        }
        let Some(body) = body_opt else {
            return;
        };
        if ret_opt.is_none()
            && !self.fn_return_types.contains_key(fn_name)
            && let Some(inferred) = self.infer_return_type(body, None, &fn_tparams)
        {
            drop(self.fn_return_types.insert(fn_name.to_owned(), inferred));
            return;
        }
        let mut frame = Vec::new();
        let mut declared = BTreeSet::new();
        self.prescan_nested(body, fn_name, &mut frame, &mut declared);
        self.record_nested_arities(body, &frame);
        if ret_opt.is_none() && !self.fn_return_types.contains_key(fn_name) {
            let shape = self.collect_returned_object_shape(body, &frame);
            if !shape.named_methods.is_empty() || !shape.inline_methods.is_empty() {
                let synth_name = format!("__ret_{fn_name}");
                drop(self.fn_return_types.insert(fn_name.to_owned(), synth_name));
                return;
            }
        }
        let returned_targets = self.infer_returned_nested_callables(body, &frame);
        if !returned_targets.is_empty() {
            drop(
                self.returned_callables
                    .insert(fn_name.to_owned(), returned_targets),
            );
        }
    }

    /// Records `(min_required, max_params, is_variadic)` in [`Self::fn_arities`] for nested
    /// functions directly declared inside `node`.
    fn record_nested_arities(&mut self, node: AstNode<'_>, frame: &[(String, Option<String>)]) {
        if frame.iter().all(|(_, qual)| qual.is_none()) || self.ks.is_walk_leaf(node.kind_id()) {
            return;
        }
        let ks = self.ks;
        let fs = self.fs;
        for_each_named_child(node, |child| {
            let ck = child.kind_id();
            if ks.is_walk_leaf(ck) || ck == ks.class_declaration || ck == ks.class {
                return;
            }
            if ck == ks.function_declaration || ck == ks.generator_function_declaration {
                if let Some(name_node) = child.child_by_field_id(fs.name)
                    && let Some((_, Some(qual))) = frame
                        .iter()
                        .find(|(short, _)| short == self.text(name_node))
                {
                    self.record_fn_arity(qual, child);
                }
            } else if ck == ks.lexical_declaration || ck == ks.variable_declaration {
                for_each_named_child(child, |decl| {
                    if decl.kind_id() == ks.variable_declarator
                        && let Some((short, func)) = self.function_declarator(decl)
                        && let Some((_, Some(qual))) = frame.iter().find(|(name, _)| *name == short)
                    {
                        self.record_fn_arity(qual, func);
                    }
                });
            } else if !ks.is_function_value(ck) {
                self.record_nested_arities(child, frame);
            } else {
                // Do not descend into anonymous nested function values.
            }
        });
    }

    /// Infers a concrete return type for an unannotated callable body when every non-nullish
    /// return expression produces the same concrete type (`new T(...)`, `expr as T`, `this`, or
    /// a local variable with a known `new T(...)` / `as T` / `: T` type).
    fn infer_return_type(
        &self,
        body: AstNode<'_>,
        class: Option<&ClassCtx>,
        fn_tparams: &[String],
    ) -> Option<String> {
        let ks = self.ks;
        let mut returns = Vec::new();
        if body.kind_id() == ks.statement_block {
            collect_return_exprs(body, ks, &mut returns);
        } else {
            returns.push(Some(body));
        }
        if returns.is_empty() {
            return None;
        }
        let local_types = self.collect_local_types(body);
        let mut unified: Option<String> = None;
        for ret_opt in returns {
            let Some(ret_raw) = ret_opt else {
                continue;
            };
            let ret_expr = unwrap_expr(ret_raw, ks);
            let rk = ret_expr.kind_id();
            if rk == ks.null_kw || rk == ks.undefined_kw {
                continue;
            }
            let ty = if let Some(new_ty) = self.new_type(ret_expr) {
                new_ty
            } else if rk == ks.this_kw {
                class.map(|ctx| ctx.name.clone())?
            } else if rk == ks.identifier {
                local_types.get(self.text(ret_expr))?.clone()
            } else if rk == ks.call_expression
                && let Some(callee) = ret_expr
                    .child_by_field_id(self.fs.function)
                    .map(|func| unwrap_expr(func, ks))
                    .filter(|func| func.kind_id() == ks.identifier)
                && !local_types.contains_key(self.text(callee))
                && let Some(declared) = self
                    .fn_return_types
                    .get(self.text(callee))
                    .filter(|declared| !declared.contains('<') && !declared.starts_with("__ret_"))
            {
                // `(input) => createRequest(input)`: what the top-level function it calls
                // declares it returns (a generic result is left to the call's arguments).
                declared.clone()
            } else {
                return None;
            };
            let base = ty.split('<').next().unwrap_or(&ty).trim();
            if !is_concrete_type_name(base)
                || fn_tparams.iter().any(|tp| tp == base)
                || class.is_some_and(|ctx| ctx.type_params.iter().any(|tp| tp == base))
            {
                return None;
            }
            if let Some(prev) = &unified {
                if *prev != ty {
                    return None;
                }
            } else {
                unified = Some(ty);
            }
        }
        unified
    }

    /// Collects local variable types declared directly in `body` from explicit `: Type`
    /// annotations or `new T(...)` / `expr as T` initializers.
    fn collect_local_types(&self, body: AstNode<'_>) -> BTreeMap<&'src str, String> {
        let ks = self.ks;
        let fs = self.fs;
        let mut out = self.collect_local_new_types(body);
        for_each_named_child(body, |stmt| {
            let sk = stmt.kind_id();
            if sk != ks.lexical_declaration && sk != ks.variable_declaration {
                return;
            }
            for_each_named_child(stmt, |decl| {
                if decl.kind_id() != ks.variable_declarator {
                    return;
                }
                let (Some(name_node), Some(ty_node)) = two_fields(decl, fs.name, fs.type_) else {
                    return;
                };
                if name_node.kind_id() == ks.identifier {
                    let ty = self.type_text(ty_node);
                    if is_concrete_type_name(&ty) {
                        drop(out.insert(self.text(name_node), ty));
                    }
                }
            });
        });
        out
    }

    /// Collects both nested `frame` function properties (`{ load }` / `{ send: postImpl }`) and
    /// inline methods (`{ postMessage(msg) {} }` / `{ postMessage: (msg) => {} }`) from every
    /// non-nullish return of `body`, when every non-nullish return evaluates to an object literal.
    fn collect_returned_object_shape<'tree>(
        &self,
        body: AstNode<'tree>,
        frame: &[(String, Option<String>)],
    ) -> ReturnedObjShape<'tree> {
        let ks = self.ks;
        let fs = self.fs;
        let mut shape = ReturnedObjShape {
            named_methods: BTreeMap::new(),
            inline_methods: Vec::new(),
        };
        let mut returns = Vec::new();
        if body.kind_id() == ks.statement_block {
            collect_return_exprs(body, ks, &mut returns);
        } else {
            returns.push(Some(body));
        }
        if returns.is_empty() {
            return shape;
        }
        let mut branches = Vec::new();
        for ret_raw in returns.into_iter().flatten() {
            collect_branch_returns(ret_raw, ks, fs, &mut branches);
        }
        let mut found_object = false;
        for branch_raw in branches {
            let ret_expr = unwrap_expr(branch_raw, ks);
            let rk = ret_expr.kind_id();
            if rk == ks.null_kw || rk == ks.undefined_kw {
                continue;
            }
            if rk != ks.object {
                return ReturnedObjShape {
                    named_methods: BTreeMap::new(),
                    inline_methods: Vec::new(),
                };
            }
            found_object = true;
            for_each_named_child(ret_expr, |member| {
                let mk = member.kind_id();
                if mk == ks.shorthand_property_identifier {
                    let name = self.text(member);
                    if frame
                        .iter()
                        .any(|(nested_short, qual)| nested_short == name && qual.is_some())
                    {
                        drop(shape.named_methods.insert(name.to_owned(), name.to_owned()));
                    }
                } else if mk == ks.method_definition {
                    if let Some(key) = member.child_by_field_id(fs.name).filter(|key| {
                        let kk = key.kind_id();
                        kk == ks.property_identifier || kk == ks.identifier
                    }) {
                        let is_property = self.modifiers(member, key).contains(&"get");
                        shape.inline_methods.push((
                            self.text(key).to_owned(),
                            member,
                            member.span(),
                            is_property,
                            false,
                        ));
                    }
                } else if mk == ks.pair
                    && let (Some(key), Some(val_raw)) = two_fields(member, fs.key, fs.value)
                    && (key.kind_id() == ks.property_identifier || key.kind_id() == ks.identifier)
                {
                    let key_name = self.text(key);
                    let val = unwrap_fn(unwrap_expr(val_raw, ks), ks);
                    if val.kind_id() == ks.identifier {
                        let target = self.text(val);
                        if frame
                            .iter()
                            .any(|(nested_short, qual)| nested_short == target && qual.is_some())
                        {
                            drop(
                                shape
                                    .named_methods
                                    .insert(key_name.to_owned(), target.to_owned()),
                            );
                        }
                    } else if ks.is_function_value(val.kind_id()) {
                        let is_arrow = val.kind_id() == ks.arrow_function;
                        shape.inline_methods.push((
                            key_name.to_owned(),
                            val,
                            member.span(),
                            false,
                            is_arrow,
                        ));
                    } else {
                        // Data member.
                    }
                } else {
                    // Other member.
                }
            });
        }
        if !found_object {
            shape.named_methods.clear();
            shape.inline_methods.clear();
        }
        shape
    }

    /// Resolves an expression returned from a callable (`impl`, `impl(init)`) against local
    /// nested functions (`frame`), non-shadowed top-level [`Self::function_names`], or recursive
    /// calls into [`Self::returned_callables`] (bounded by `depth <= 4`).
    fn resolve_return_callables(
        &self,
        expr: AstNode<'_>,
        frame: &[(String, Option<String>)],
        local_non_fns: &BTreeSet<&str>,
        depth: u8,
        visited: &mut BTreeSet<String>,
    ) -> Vec<String> {
        let ks = self.ks;
        let fs = self.fs;
        let unwrapped = strip_type_casts(expr, ks);
        let uk = unwrapped.kind_id();
        if uk == ks.identifier {
            let name = self.text(unwrapped);
            if let Some((_, qual)) = frame.iter().find(|(short, _)| short == name) {
                return qual.clone().into_iter().collect();
            }
            if !local_non_fns.contains(name)
                && self.function_names.contains(name)
                && !self.namespace_imports.contains(name)
                && !self.class_used_names.contains(name)
            {
                return vec![name.to_owned()];
            }
            return Vec::new();
        }
        if uk == ks.call_expression && depth < 4 {
            let Some(callee_raw) = unwrapped.child_by_field_id(fs.function) else {
                return Vec::new();
            };
            let callee = strip_type_casts(callee_raw, ks);
            if callee.kind_id() != ks.identifier {
                return Vec::new();
            }
            let callee_name = self.text(callee);
            let is_local_shadow = frame
                .iter()
                .find(|(short, _)| short == callee_name)
                .is_some_and(|(_, qual)| qual.is_none())
                || local_non_fns.contains(callee_name);
            if is_local_shadow || !visited.insert(callee_name.to_owned()) {
                return Vec::new();
            }
            let arg_count = unwrapped
                .child_by_field_id(fs.arguments)
                .and_then(|args| call_arg_count_opt(args, ks));
            let resolved = self
                .returned_callables
                .get(callee_name)
                .map_or_default(|targets| self.filter_callables_by_arity(targets, arg_count));
            let _: bool = visited.remove(callee_name);
            return resolved;
        }
        Vec::new()
    }

    /// Picks the candidates from `targets` compatible with `arg_count` (when `targets.len() > 1`
    /// and `arg_count` is known).
    fn filter_callables_by_arity(
        &self,
        targets: &[String],
        arg_count: Option<usize>,
    ) -> Vec<String> {
        if targets.len() <= 1 {
            return targets.to_vec();
        }
        let Some(argc) = arg_count else {
            return targets.to_vec();
        };
        let matching: Vec<String> = targets
            .iter()
            .filter(|name| {
                self.fn_arities
                    .get(name.as_str())
                    .is_none_or(|&(min_req, max_params, is_var)| {
                        argc >= min_req && (is_var || argc <= max_params)
                    })
            })
            .cloned()
            .collect();
        if matching.is_empty() {
            targets.to_vec()
        } else {
            matching
        }
    }

    /// Collects local non-function variable names directly declared in `body`.
    fn collect_local_non_fn_vars(&self, body: AstNode<'_>) -> BTreeSet<&'src str> {
        let ks = self.ks;
        let fs = self.fs;
        let mut out = BTreeSet::new();
        for_each_named_child(body, |stmt| {
            let sk = stmt.kind_id();
            if sk != ks.lexical_declaration && sk != ks.variable_declaration {
                return;
            }
            for_each_named_child(stmt, |decl| {
                if decl.kind_id() == ks.variable_declarator
                    && self.function_declarator(decl).is_none()
                    && let Some(name) = decl.child_by_field_id(fs.name)
                    && name.kind_id() == ks.identifier
                {
                    let _: bool = out.insert(self.text(name));
                }
            });
        });
        out
    }

    /// Collects the distinct callables that `body` can return across all non-nullish return
    /// branches, returning non-empty only when every non-nullish return branch resolves to a
    /// known callable.
    fn infer_returned_nested_callables(
        &self,
        body: AstNode<'_>,
        frame: &[(String, Option<String>)],
    ) -> Vec<String> {
        let ks = self.ks;
        let fs = self.fs;
        let mut returns = Vec::new();
        if body.kind_id() == ks.statement_block {
            collect_return_exprs(body, ks, &mut returns);
        } else {
            returns.push(Some(body));
        }
        let mut branches = Vec::new();
        for ret_raw in returns.into_iter().flatten() {
            collect_branch_returns(ret_raw, ks, fs, &mut branches);
        }
        if branches.is_empty() {
            return Vec::new();
        }
        let local_non_fns = self.collect_local_non_fn_vars(body);
        let mut collected = Vec::new();
        let mut visited = BTreeSet::new();
        for branch_raw in branches {
            let branch = strip_type_casts(branch_raw, ks);
            let bk = branch.kind_id();
            if bk == ks.null_kw || bk == ks.undefined_kw {
                continue;
            }
            let targets =
                self.resolve_return_callables(branch, frame, &local_non_fns, 0, &mut visited);
            if targets.is_empty() {
                return Vec::new();
            }
            for target in targets {
                if !collected.contains(&target) {
                    collected.push(target);
                }
            }
        }
        collected
    }

    /// The values the `return`s of `body` return ([`Callable::returned_values`]) when at least
    /// one branch names a local nested function, a non-shadowed top-level function, or a
    /// call to a known callable-returning function (`init ? impl(init) : impl`). `null` /
    /// `undefined` return no function. Empty when no `return` resolves to a known function.
    fn returned_function_values(
        &self,
        body: AstNode<'_>,
        frame: &[(String, Option<String>)],
    ) -> Vec<ReturnedValue> {
        let ks = self.ks;
        let fs = self.fs;
        let mut returns = Vec::new();
        if body.kind_id() == ks.statement_block {
            collect_return_exprs(body, ks, &mut returns);
        } else {
            returns.push(Some(body));
        }
        if returns.is_empty() {
            return Vec::new();
        }
        let mut branches = Vec::new();
        for ret_raw in returns.into_iter().flatten() {
            collect_branch_returns(ret_raw, ks, fs, &mut branches);
        }
        let local_non_fns = self.collect_local_non_fn_vars(body);
        let mut out = Vec::new();
        let mut names_function = false;
        let mut visited = BTreeSet::new();
        for branch_raw in branches {
            let expr = strip_type_casts(branch_raw, ks);
            let rk = expr.kind_id();
            if rk == ks.null_kw || rk == ks.undefined_kw {
                continue;
            }
            let targets =
                self.resolve_return_callables(expr, frame, &local_non_fns, 0, &mut visited);
            if targets.is_empty() {
                out.push(ReturnedValue::new(None, expr.span()));
            } else {
                names_function = true;
                for target in targets {
                    out.push(ReturnedValue::new(Some(target), expr.span()));
                }
            }
        }
        if names_function { out } else { Vec::new() }
    }

    /// Looks up a field type from an inline `object_type` return of `callable_name` (walking
    /// same-file base classes when `owner` is `Some`).
    fn lookup_object_return_field(
        &self,
        owner: Option<&str>,
        callable_name: &str,
        prop_name: &str,
    ) -> Option<&str> {
        if self.object_return_fields.is_empty() {
            return None;
        }
        let Some(start_class) = owner else {
            return self
                .object_return_fields
                .get(&(None, callable_name.to_owned()))?
                .get(prop_name)
                .map(String::as_str);
        };
        let mut current = Some(start_class);
        let mut depth = 0_u8;
        while let Some(class_name) = current {
            if depth >= 8 {
                break;
            }
            if let Some(fields) = self
                .object_return_fields
                .get(&(Some(class_name.to_owned()), callable_name.to_owned()))
                && let Some(found) = fields.get(prop_name)
            {
                return Some(found.as_str());
            }
            current = self.class_bases.get(class_name).map(String::as_str);
            depth = depth.saturating_add(1);
        }
        None
    }

    /// Whether `name` is bound as a parameter or local variable in an enclosing callable.
    fn is_shadowed_locally(&self, name: &str) -> bool {
        self.local_names.iter().any(|frame| frame.contains(name))
    }

    /// Resolves `obj_name.prop_name` through a top-level object literal alias when unshadowed.
    fn resolve_object_member(&self, obj_name: &str, prop_name: &str) -> Option<&str> {
        if self.object_members.is_empty() || self.is_shadowed_locally(obj_name) {
            return None;
        }
        self.object_members
            .get(obj_name)?
            .get(prop_name)
            .map(String::as_str)
    }

    /// Returns the rewritten qualifier if `qualifier` starts with an unshadowed top-level
    /// object literal alias (`z.iso` -> `_iso`), or `None` when unchanged.
    fn try_rewrite_object_qualifier(&self, qualifier: &str) -> Option<String> {
        if self.object_members.is_empty() {
            return None;
        }
        let (head, rest) = qualifier.split_once('.')?;
        let (prop, tail) = match rest.split_once('.') {
            Some((first, suffix)) => (first, Some(suffix)),
            None => (rest, None),
        };
        let target = self.resolve_object_member(head, prop)?;
        Some(tail.map_or_else(|| target.to_owned(), |suffix| format!("{target}.{suffix}")))
    }

    /// Rewrites a leading `obj.prop` prefix in `qualifier` when `obj` is an unshadowed
    /// top-level object literal whose `prop` aliases an identifier (`z.iso` -> `_iso`).
    fn rewrite_object_qualifier(&self, qualifier: String) -> String {
        self.try_rewrite_object_qualifier(&qualifier)
            .unwrap_or(qualifier)
    }

    /// Visibility of a top-level declaration.
    fn top_visibility(&self, exported: bool, name: &str) -> Visibility {
        if exported || self.local_exports.contains(name) {
            Visibility::Public
        } else if self.is_module {
            Visibility::File
        } else {
            Visibility::Unknown
        }
    }

    /// Extracts top-level statements: their declarations, and the calls the code outside any
    /// function makes when the module is evaluated (attributed to `module_init`).
    fn statements(&mut self, root: AstNode<'_>) {
        let export_kind = self.ks.export_statement;
        for_each_named_child(root, |child| {
            let outer = self.init_stmt;
            if outer.is_none() {
                self.init_stmt = Some(child.span());
            }
            if child.kind_id() == export_kind {
                self.export_statement(child);
            } else {
                self.declaration(child, false);
            }
            self.module_level_code(child);
            self.init_stmt = outer;
        });
    }

    /// The callable a call site being lowered belongs to: the enclosing function, or, for code
    /// a module runs when it is evaluated (top-level statements, the body of a top-level IIFE,
    /// top-level callbacks, class decorators and static initializers), the file's
    /// `module_init` initializer ([`Callable::is_initializer`]), created on first use.
    fn call_owner(&mut self, scope: Scope<'_>) -> Option<usize> {
        if scope.callable.is_some() {
            return scope.callable;
        }
        let stmt = self.init_stmt?;
        self.init_span = Some(self.init_span.map_or(stmt, |span| join_spans(span, stmt)));
        Some(*self.module_init.get_or_insert_with(|| {
            let idx = self.hir.callables.len();
            self.hir.callables.push(Callable::module_init(stmt));
            idx
        }))
    }

    /// Gives `module_init` its final span: the first through the last module-level statement
    /// holding one of its call sites.
    fn finish_module_init(&mut self) {
        if let (Some(idx), Some(span)) = (self.module_init, self.init_span)
            && let Some(init) = self.hir.callables.get_mut(idx)
        {
            init.span = span;
        }
    }

    /// Walks the code of the module-level statement `stmt` that runs when the module is
    /// evaluated, for its calls ([`Self::call_owner`]). Declarations, imports and bindings
    /// are lowered by [`Self::declaration`]; function bodies lowered as callables of their
    /// own are skipped ([`Self::lowered_fns`]).
    fn module_level_code(&mut self, stmt: AstNode<'_>) {
        let ks = self.ks;
        let fs = self.fs;
        let top = Scope {
            callable: None,
            class: None,
        };
        let kind = stmt.kind_id();
        if kind == ks.export_statement {
            let (src_opt, decl_opt, value_opt) =
                three_fields(stmt, fs.source, fs.declaration, fs.value);
            if src_opt.is_some() {
                return;
            }
            if let Some(decl) = decl_opt {
                self.module_level_code(decl);
            } else if let Some(value) = value_opt {
                // `export default <expr>` evaluates the expression.
                self.walk(value, top, self.file_span, false);
            } else {
                // `export { a, b }` runs nothing.
            }
        } else if kind == ks.lexical_declaration || kind == ks.variable_declaration {
            for_each_named_child(stmt, |decl| {
                if decl.kind_id() != ks.variable_declarator {
                    return;
                }
                let Some(value) = decl.child_by_field_id(fs.value) else {
                    return;
                };
                if self.is_require_call(unwrap_expr(value, ks)) {
                    return;
                }
                self.walk(value, top, self.file_span, false);
            });
        } else if kind == ks.expression_statement {
            let Some(expr) = stmt.named_child(0) else {
                return;
            };
            let ek = expr.kind_id();
            if ek == ks.internal_module || ek == ks.module {
                return;
            }
            if !self.lower_iife(expr) {
                self.walk(expr, top, self.file_span, false);
            }
        } else if kind == ks.import_statement
            || kind == ks.function_declaration
            || kind == ks.generator_function_declaration
            || kind == ks.function_signature
            || kind == ks.class_declaration
            || kind == ks.abstract_class_declaration
            || kind == ks.interface_declaration
            || kind == ks.type_alias_declaration
            || kind == ks.enum_declaration
            || kind == ks.ambient_declaration
            || kind == ks.internal_module
            || kind == ks.module
            || kind == ks.comment
        {
            // Declarations: a class's evaluated parts are walked by `class`.
        } else {
            // `if`, `for`, `while`, `try`, blocks, `switch`, `throw` at module level.
            self.walk(stmt, top, self.file_span, false);
        }
    }

    /// Lowers a module-level immediately invoked function expression (`(function () {..})()`,
    /// `(() => {..})()`, `!function () {..}()`, `void (async () => {..})()`,
    /// `(function () {..}).call(this)`): its body is module code, so its declarations are
    /// module-level callables and its statements run in `module_init`. Returns `false` when
    /// `expr` is no IIFE.
    fn lower_iife(&mut self, expr: AstNode<'_>) -> bool {
        let ks = self.ks;
        let fs = self.fs;
        let Some((callee, args)) = self.iife_parts(expr) else {
            return false;
        };
        let top = Scope {
            callable: None,
            class: None,
        };
        // A UMD wrapper: its factory's result is the module's exports and maybe a global.
        let umd = self.umd_parts(callee, args);
        if let Some(found) = &umd {
            self.lower_umd_inline_exports(found);
        }
        if let Some(args_node) = args {
            self.walk(args_node, top, self.file_span, false);
        }
        if let Some(found) = &umd {
            self.finish_umd(found, expr.span());
        }
        let Some(body) = callee.child_by_field_id(fs.body) else {
            return true;
        };
        let params = self.params(callee);
        self.bind_params(&params, None, body.span(), callee.span(), None);
        if body.kind_id() == ks.statement_block {
            self.statements(body);
        } else {
            self.walk(body, top, self.file_span, false);
        }
        true
    }

    /// The function an immediately invoked function expression statement calls, and the
    /// call's arguments; `None` when `expr` is no IIFE.
    fn iife_parts<'tree>(
        &self,
        expr: AstNode<'tree>,
    ) -> Option<(AstNode<'tree>, Option<AstNode<'tree>>)> {
        let ks = self.ks;
        let fs = self.fs;
        let mut node = unwrap_expr(expr, ks);
        while node.kind_id() == ks.unary_expression {
            node = unwrap_expr(node.child_by_field_id(fs.argument)?, ks);
        }
        if node.kind_id() != ks.call_expression {
            return None;
        }
        let (callee_raw, args) = two_fields(node, fs.function, fs.arguments);
        let mut callee = unwrap_expr(callee_raw?, ks);
        if callee.kind_id() == ks.member_expression
            && let (Some(object), Some(prop)) = two_fields(callee, fs.object, fs.property)
            && matches!(self.text(prop), "call" | "apply")
        {
            callee = unwrap_expr(object, ks);
        }
        ks.is_function_value(callee.kind_id())
            .then_some((callee, args))
    }

    /// Records the names `node` and its descendants use as a class
    /// ([`Self::class_used_names`]).
    fn scan_class_uses(&mut self, node: AstNode<'_>) {
        let ks = self.ks;
        let fs = self.fs;
        let nk = node.kind_id();
        let class_ref = if nk == ks.type_identifier {
            Some(node)
        } else if nk == ks.new_expression {
            node.child_by_field_id(fs.constructor)
        } else if nk == ks.extends_clause {
            node.child_by_field_id(fs.value)
        } else if nk == ks.binary_expression
            && node
                .child_by_field_id(fs.operator)
                .is_some_and(|op| op.kind_id() == ks.op_instanceof)
        {
            node.child_by_field_id(fs.right)
        } else {
            None
        };
        if let Some(name) = class_ref.map(|name| unwrap_expr(name, ks))
            && (name.kind_id() == ks.identifier || name.kind_id() == ks.type_identifier)
        {
            let _: bool = self.class_used_names.insert(self.text(name).to_owned());
        }
        for_each_named_child(node, |child| self.scan_class_uses(child));
    }

    /// Records the module-level names bound to functions (declarations, function-valued
    /// `const`s, imports and `require`s), in `stmts` and the bodies of its IIFEs, so a
    /// reference to one passed as a value is a function reference ([`Self::function_ref`]).
    fn scan_function_names(&mut self, stmts: AstNode<'_>) {
        let ks = self.ks;
        let fs = self.fs;
        for_each_named_child(stmts, |stmt| {
            let inner = if stmt.kind_id() == ks.export_statement {
                stmt.child_by_field_id(fs.declaration)
            } else {
                Some(stmt)
            };
            let Some(node) = inner else {
                return;
            };
            let nk = node.kind_id();
            if nk == ks.function_declaration || nk == ks.generator_function_declaration {
                if let Some(name) = node.child_by_field_id(fs.name) {
                    let _: bool = self.function_names.insert(self.text(name).to_owned());
                }
            } else if nk == ks.lexical_declaration || nk == ks.variable_declaration {
                for_each_named_child(node, |decl| {
                    if decl.kind_id() != ks.variable_declarator {
                        return;
                    }
                    if let Some((name, _)) = self.function_declarator(decl) {
                        let _: bool = self.function_names.insert(name);
                    } else if let (Some(name), Some(value)) = two_fields(decl, fs.name, fs.value)
                        && self.is_require_call(unwrap_expr(value, ks))
                    {
                        let mut names = Vec::new();
                        collect_pattern_names(name, self.source, ks, fs, &mut names);
                        if name.kind_id() == ks.identifier {
                            let alias = self.text(name).to_owned();
                            let relative = unwrap_expr(value, ks)
                                .child_by_field_id(fs.arguments)
                                .and_then(|args| args.named_child(0))
                                .is_some_and(|spec| is_relative_spec(&unquote(self.text(spec))));
                            if relative {
                                let _: bool = self.module_call_aliases.insert(alias.clone());
                            }
                            let _: bool = self.namespace_imports.insert(alias.clone());
                            names.push(alias);
                        }
                        self.function_names.extend(names);
                    } else {
                        // A value of unknown kind.
                    }
                });
            } else if nk == ks.import_statement {
                for_each_named_child(node, |clause| {
                    if clause.kind_id() != ks.import_clause {
                        return;
                    }
                    for_each_named_child(clause, |child| {
                        let ck = child.kind_id();
                        if ck == ks.identifier {
                            let _: bool = self.function_names.insert(self.text(child).to_owned());
                        } else if ck == ks.named_imports {
                            for_each_named_child(child, |spec| {
                                let (name, alias) = two_fields(spec, fs.name, fs.alias);
                                if let Some(local) = alias.or(name) {
                                    let _: bool =
                                        self.function_names.insert(self.text(local).to_owned());
                                }
                            });
                        } else if ck == ks.namespace_import {
                            // A namespace import names a module, not a function.
                            if let Some(alias) = child.named_child(0) {
                                let _: bool =
                                    self.namespace_imports.insert(self.text(alias).to_owned());
                            }
                        } else {
                            // Other import clause child.
                        }
                    });
                });
            } else if nk == ks.expression_statement
                && let Some(expr) = node.named_child(0)
                && let Some((callee, _)) = self.iife_parts(expr)
                && let Some(body) = callee.child_by_field_id(fs.body)
                && body.kind_id() == ks.statement_block
            {
                self.scan_function_names(body);
            } else {
                // Other statement.
            }
        });
    }

    /// Emits a function reference ([`CallSite::function_reference`]) for a value expression
    /// that names a function without calling it: a callback argument (`xs.map(parse)`,
    /// `setTimeout(tick)`, `el.addEventListener("click", this.onClick)`,
    /// `promise.then(handle)`) or a JSX attribute (`onClick={save}`). A bare name must be a
    /// nested function, or a module-level function or import not shadowed by a local; a
    /// member must be `this.m` naming a member of the enclosing class or `ns.f` on a
    /// namespace import. Anything else (a constant, a parameter) is no reference.
    fn function_ref(&mut self, value: AstNode<'_>, scope: Scope<'_>) {
        let ks = self.ks;
        let fs = self.fs;
        let node = unwrap_expr(value, ks);
        let nk = node.kind_id();
        if nk == ks.call_expression {
            // `this.onClick.bind(this)` / `handle.bind(null, 1)` is the bound function.
            if let Some(func) = node
                .child_by_field_id(fs.function)
                .map(|callee| unwrap_expr(callee, ks))
                && func.kind_id() == ks.member_expression
                && let (Some(bound), Some(prop)) = two_fields(func, fs.object, fs.property)
                && self.text(prop) == "bind"
            {
                self.function_ref(bound, scope);
            }
            return;
        }
        let target = if nk == ks.identifier {
            let name = self.text(node);
            self.nested_name(name)
                .map(|nested| (None, nested))
                .or_else(|| {
                    (!self.is_shadowed_locally(name)
                        && self.function_names.contains(name)
                        && !self.class_used_names.contains(name))
                    .then(|| (None, name.to_owned()))
                })
        } else if nk == ks.member_expression
            && let (Some(object_raw), Some(prop)) = two_fields(node, fs.object, fs.property)
        {
            let object = unwrap_expr(object_raw, ks);
            let member = self.text(prop);
            if object.kind_id() == ks.this_kw {
                scope
                    .class
                    .filter(|ctx| ctx.members.contains(member))
                    .map(|_| (Some("this".to_owned()), member.to_owned()))
            } else if object.kind_id() == ks.identifier
                && self.namespace_imports.contains(self.text(object))
                && !self.is_shadowed_locally(self.text(object))
            {
                Some((Some(self.text(object).to_owned()), member.to_owned()))
            } else {
                None
            }
        } else {
            None
        };
        let Some((qualifier, callee)) = target else {
            return;
        };
        let owner = self.call_owner(scope);
        self.hir.calls.push(
            CallSite::new(callee, qualifier, Vec::new(), owner, node.span())
                .with_function_reference(true),
        );
    }

    /// Lowers a JSX element's tag and attributes. A component tag (`<Panel />`, `<ui.Card>`:
    /// capitalized or a member path; lowercase names are intrinsic HTML elements) is a call
    /// of the component, as the compiled `jsx(Panel, props)` renders it: a `direct` edge to
    /// the function component (a class component's constructor). An attribute naming a
    /// function (`onClick={save}`, `onClick={this.save}`) is a function reference.
    fn jsx_element(&mut self, node: AstNode<'_>, scope: Scope<'_>) {
        let ks = self.ks;
        let fs = self.fs;
        if let Some(name) = node.child_by_field_id(fs.name) {
            let nk = name.kind_id();
            let target = if nk == ks.identifier {
                let tag = self.text(name);
                tag.starts_with(|ch: char| ch.is_ascii_uppercase())
                    .then(|| (None, tag.to_owned()))
            } else if nk == ks.member_expression
                && let (Some(object), Some(prop)) = two_fields(name, fs.object, fs.property)
            {
                Some((
                    Some(self.text(object).to_owned()),
                    self.text(prop).to_owned(),
                ))
            } else {
                None
            };
            if let Some((qualifier, tag)) = target {
                let callee = if qualifier.is_none() {
                    self.nested_name(&tag).unwrap_or(tag)
                } else {
                    tag
                };
                let owner = self.call_owner(scope);
                self.hir.calls.push(CallSite::new(
                    callee,
                    qualifier,
                    Vec::new(),
                    owner,
                    name.span(),
                ));
            }
        }
        for_each_named_child(node, |attr| {
            for_each_named_child(attr, |part| {
                if part.kind_id() == ks.jsx_expression
                    && let Some(expr) = part.named_child(0)
                {
                    self.function_ref(expr, scope);
                }
            });
        });
    }

    /// Emits the function references among a call's arguments ([`Self::function_ref`]).
    fn argument_refs(&mut self, args: Option<AstNode<'_>>, scope: Scope<'_>) {
        let Some(args_node) = args else {
            return;
        };
        for_each_named_child(args_node, |arg| self.function_ref(arg, scope));
    }

    /// Whether `value` is a `require("..")` call.
    fn is_require_call(&self, value: AstNode<'_>) -> bool {
        value.kind_id() == self.ks.call_expression
            && value
                .child_by_field_id(self.fs.function)
                .is_some_and(|func| self.text(func) == "require")
    }

    /// Lowers an `export` statement: a declaration, a re-export, or a default export.
    fn export_statement(&mut self, node: AstNode<'_>) {
        let fs = self.fs;
        let (src_opt, decl_opt, exported_opt) =
            three_fields(node, fs.source, fs.declaration, fs.value);
        if let Some(src) = src_opt {
            self.re_export(node, src);
            return;
        }
        if let Some(decl) = decl_opt {
            self.declaration(decl, true);
            if self.is_default_export(node, decl)
                && let Some(name) = decl.child_by_field_id(fs.name)
            {
                // `export default function createLogger() {}` / `export default class Foo {}`.
                self.default_export_binding(
                    BindingSource::FunctionValue {
                        target: self.text(name).to_owned(),
                    },
                    node.span(),
                );
            }
            return;
        }
        let Some(exported) = exported_opt else {
            self.local_aliased_exports(node);
            return;
        };
        let value = unwrap_expr(exported, self.ks);
        if value.kind_id() == self.ks.identifier {
            let target = self.text(value).to_owned();
            if let Some(Some(obj_info)) = self.top_object_literals.get(&target).cloned() {
                self.publish_top_object_export(&obj_info, node.span());
            }
            // `const ky = createInstance(); export default ky;`: the default export is the
            // module variable's value (typed like it, and called through what it holds), not a
            // function named `ky`.
            let module_value = self.hir.bindings.iter().rev().any(|binding| {
                binding.enclosing_callable.is_none()
                    && binding.name == target
                    && !matches!(binding.source, BindingSource::FunctionValue { target: _ })
            }) && !self.hir.callables.iter().any(|callable| {
                callable.owner_type.is_none() && !callable.is_initializer && callable.name == target
            });
            // `export default helper`.
            let source = if module_value {
                BindingSource::Alias { target }
            } else {
                BindingSource::FunctionValue { target }
            };
            self.default_export_binding(source, node.span());
        } else if value.kind_id() == self.ks.new_expression
            || value.kind_id() == self.ks.call_expression
        {
            // `export default new Store()` / `export default createStore()`: importers call
            // the value's methods.
            let source = self.value_source(value);
            self.default_export_binding(source, node.span());
        } else {
            // A function value is the callable `default`; an object records its members.
        }
        if let Some(func) = default_export_function(exported, self.ks, fs) {
            let decl = Decl {
                name: "default".to_owned(),
                kind: CallableKind::Function,
                func,
                span: node.span(),
                is_static: false,
                is_property: false,
                visibility: Visibility::Public,
            };
            self.callable(&decl, None, None);
        } else {
            self.default_export_members(exported);
            self.module_functions(exported, Some("default".to_owned()), Visibility::Public);
        }
    }

    /// Whether the `export` statement `node` exports its declaration `decl` as the module's
    /// default (`export default function f() {}`, `@dec export default class C {}`).
    fn is_default_export(&self, node: AstNode<'_>, decl: AstNode<'_>) -> bool {
        let head = self
            .source
            .get(node.start_byte()..decl.start_byte())
            .unwrap_or("");
        head.rfind("export")
            .and_then(|at| head.get(at.saturating_add("export".len())..))
            .is_some_and(|rest| rest.trim_start().starts_with("default"))
    }

    /// Records the module's default export as the module-level binding `default`, which an
    /// `import x from "./m"` binds whatever `x` is called.
    fn default_export_binding(&mut self, source: BindingSource, span: Span) {
        if let BindingSource::FunctionValue { target } = &source
            && self.declared_types.contains(target)
        {
            self.export_type_alias("default", target, span);
            return;
        }
        self.hir.bindings.push(Binding::new(
            "default".to_owned(),
            source,
            None,
            self.file_span,
            span,
        ));
    }

    /// Exports the class or interface `target` of this file under the name `alias`
    /// (`export default class Foo`, `export { K as Klass }`): a type alias, so `new alias()`,
    /// `alias.staticMethod()` and `x: alias` in an importer reach `target`.
    fn export_type_alias(&mut self, alias: &str, target: &str, span: Span) {
        self.hir.types.push(TypeDecl::new(
            alias.to_owned(),
            TypeKind::Alias,
            Vec::new(),
            vec![Field::new(None, target.to_owned(), span)],
            Vec::new(),
            Some(target.to_owned()),
            span,
        ));
    }

    /// Lowers local aliased exports (`export { _null as null, _enum as enum }`) into
    /// top-level function-value bindings so importers of the alias reach the local target.
    fn local_aliased_exports(&mut self, node: AstNode<'_>) {
        let ks = self.ks;
        let fs = self.fs;
        for_each_named_child(node, |clause| {
            if clause.kind_id() != ks.export_clause {
                return;
            }
            for_each_named_child(clause, |spec| {
                let (Some(orig), Some(alias)) = two_fields(spec, fs.name, fs.alias) else {
                    return;
                };
                let orig_name = self.text(orig);
                let alias_name = self.text(alias);
                if alias_name == orig_name {
                    // `export { x as x }` names nothing new.
                } else if self.declared_types.contains(orig_name) {
                    self.export_type_alias(alias_name, orig_name, spec.span());
                } else {
                    self.hir.bindings.push(Binding::new(
                        alias_name.to_owned(),
                        BindingSource::FunctionValue {
                            target: orig_name.to_owned(),
                        },
                        None,
                        self.file_span,
                        spec.span(),
                    ));
                }
            });
        });
    }

    /// Records the entries of `export default { .. }` ([`hir::File::default_export_members`]).
    /// An entry's value is the identifier it names, or the `default.<key>` callable
    /// [`Self::module_functions`] makes of an inline function.
    fn default_export_members(&mut self, exported: AstNode<'_>) {
        let ks = self.ks;
        let fs = self.fs;
        let object = unwrap_expr(exported, ks);
        if object.kind_id() != ks.object {
            return;
        }
        for_each_named_child(object, |member| {
            let mk = member.kind_id();
            let entry = if mk == ks.shorthand_property_identifier {
                let name = self.text(member).to_owned();
                hir::ExportMember::new(Some(name.clone()), Some(name))
            } else if mk == ks.pair || mk == ks.method_definition {
                let (key_opt, val_opt) = if mk == ks.pair {
                    two_fields(member, fs.key, fs.value)
                } else {
                    (member.child_by_field_id(fs.name), None)
                };
                let Some(key) = key_opt else {
                    return;
                };
                let kk = key.kind_id();
                let callable_key = kk == ks.property_identifier || kk == ks.identifier;
                let name = if callable_key || kk == ks.number {
                    Some(self.text(key).to_owned())
                } else if kk == ks.string {
                    Some(unquote(self.text(key)))
                } else {
                    None
                };
                let inline = || callable_key.then(|| format!("default.{}", self.text(key)));
                let value = if mk == ks.method_definition {
                    inline()
                } else {
                    val_opt.map(|val| unwrap_fn(val, ks)).and_then(|value| {
                        if value.kind_id() == ks.identifier {
                            Some(self.text(value).to_owned())
                        } else if ks.is_function_value(value.kind_id()) {
                            inline()
                        } else {
                            None
                        }
                    })
                };
                hir::ExportMember::new(name, value)
            } else if mk == ks.comment {
                return;
            } else {
                hir::ExportMember::new(None, None)
            };
            self.hir.default_export_members.push(entry);
        });
    }

    /// Lowers `export { a as b } from './x'` and `export * as ns from './x'` to imports of the
    /// barrel file, so importers of the barrel follow them to the defining module.
    fn re_export(&mut self, node: AstNode<'_>, src: AstNode<'_>) {
        let ks = self.ks;
        let fs = self.fs;
        let path = crate::canonical_module_spec(unquote(self.text(src)));
        let mut emitted = false;
        for_each_named_child(node, |child| {
            let ck = child.kind_id();
            if ck == ks.export_clause {
                for_each_named_child(child, |spec| {
                    let (Some(name), alias_opt) = two_fields(spec, fs.name, fs.alias) else {
                        return;
                    };
                    let alias = alias_opt.map(|alias_node| self.text(alias_node).to_owned());
                    self.hir.imports.push(Import::new(
                        path.clone(),
                        Some(self.text(name).to_owned()),
                        alias,
                        false,
                        spec.span(),
                    ));
                    emitted = true;
                });
            } else if ck == ks.namespace_export {
                if let Some(alias) = child.named_child(0) {
                    self.hir.imports.push(Import::new(
                        path.clone(),
                        None,
                        Some(self.text(alias).to_owned()),
                        false,
                        child.span(),
                    ));
                    emitted = true;
                }
            } else {
                // Other child.
            }
        });
        // `export * from "./api.js"` has an anonymous `*` token with no clause child.
        if !emitted && self.text(node).contains('*') {
            self.hir
                .imports
                .push(Import::new(path, None, None, true, node.span()));
        }
    }

    /// Lowers one top-level declaration.
    fn declaration(&mut self, node: AstNode<'_>, exported: bool) {
        let ks = self.ks;
        let nk = node.kind_id();
        if nk == ks.import_statement {
            self.import(node);
        } else if nk == ks.class_declaration || nk == ks.abstract_class_declaration {
            self.class(node);
        } else if nk == ks.interface_declaration {
            self.interface(node);
        } else if nk == ks.type_alias_declaration {
            self.type_alias(node);
        } else if nk == ks.enum_declaration {
            self.enum_decl(node);
        } else if nk == ks.function_declaration || nk == ks.generator_function_declaration {
            if let Some(name_node) = node.child_by_field_id(self.fs.name) {
                let name = self.text(name_node).to_owned();
                let decl = Decl {
                    visibility: self.top_visibility(exported, &name),
                    name,
                    kind: CallableKind::Function,
                    func: node,
                    span: node.span(),
                    is_static: false,
                    is_property: false,
                };
                self.callable(&decl, None, None);
            }
        } else if nk == ks.lexical_declaration || nk == ks.variable_declaration {
            self.top_var_decl(node, exported);
        } else if nk == ks.ambient_declaration {
            // `declare class X {}` / `declare enum E {}` / `declare namespace ns {}` /
            // `declare global { ... }`.
            let is_global_block =
                any_named_child(node, |child| child.kind_id() == ks.statement_block)
                    && self
                        .text(node)
                        .trim_start()
                        .strip_prefix("declare")
                        .is_some_and(|rest| rest.trim_start().starts_with("global"));
            if is_global_block {
                let prev = self.in_global_augmentation;
                self.in_global_augmentation = true;
                for_each_named_child(node, |child| {
                    if child.kind_id() == ks.statement_block {
                        for_each_named_child(child, |member| {
                            if member.kind_id() == ks.export_statement {
                                self.export_statement(member);
                            } else {
                                self.declaration(member, false);
                            }
                        });
                    }
                });
                self.in_global_augmentation = prev;
            } else {
                for_each_named_child(node, |child| self.declaration(child, true));
            }
        } else if nk == ks.expression_statement {
            // `namespace ns {}` parses as an expression statement.
            for_each_named_child(node, |child| {
                let ck = child.kind_id();
                if ck == ks.internal_module || ck == ks.module {
                    self.declaration(child, exported);
                } else {
                    self.module_functions(child, None, Visibility::File);
                }
            });
        } else if nk == ks.internal_module || nk == ks.module {
            self.namespace(node);
        } else {
            // Other statement.
        }
    }

    /// Returns the active enclosing namespace path (e.g. `"Outer.Inner"`), if any.
    fn current_namespace(&self) -> Option<String> {
        (!self.ns_stack.is_empty()).then(|| self.ns_stack.join("."))
    }

    /// Lowers the members of `namespace ns { ... }`. Types keep their simple names (matching
    /// `ns.Type` references), while callables and nested namespaces attach to the namespace's
    /// qualified owner (`ns` / `ns.Sub`) so `ns.fn()` and declaration merging with `type`/`enum`/
    /// `interface`/`class` work across files. An ambient module (`declare module 'pkg' {}`)
    /// augments another package and is skipped.
    fn namespace(&mut self, node: AstNode<'_>) {
        let ks = self.ks;
        let fs = self.fs;
        let (name_opt, body_opt) = two_fields(node, fs.name, fs.body);
        let Some(name_node) = name_opt.filter(|name| name.kind_id() != ks.string) else {
            return;
        };
        let Some(body) = body_opt else {
            return;
        };
        let raw_name = self.text(name_node);
        let is_global_aug = raw_name == "global";
        let prev_global = self.in_global_augmentation;
        let pushed_count = if is_global_aug {
            self.in_global_augmentation = true;
            0
        } else {
            let count = raw_name.split('.').count();
            for seg in raw_name.split('.') {
                self.ns_stack.push(seg.to_owned());
            }
            count
        };
        for_each_named_child(body, |child| {
            // A namespace type member lowers under its simple name, so one that reuses a
            // top-level name (`type ApiError = ..` in `namespace client` beside `class ApiError`)
            // would capture the top-level references to it; skip colliding type declarations only.
            let inner = if child.kind_id() == ks.export_statement {
                child
                    .child_by_field_id(fs.declaration)
                    .or_else(|| child.named_child(0))
            } else {
                Some(child)
            };
            let is_type_decl = inner.is_some_and(|decl| {
                let dk = decl.kind_id();
                dk == ks.class_declaration
                    || dk == ks.abstract_class_declaration
                    || dk == ks.interface_declaration
                    || dk == ks.type_alias_declaration
                    || dk == ks.enum_declaration
            });
            if !is_global_aug
                && is_type_decl
                && self
                    .declared_name(child)
                    .is_some_and(|name| self.top_level_names.contains(name))
            {
                return;
            }
            if child.kind_id() == ks.export_statement {
                self.export_statement(child);
            } else {
                self.declaration(child, false);
            }
        });
        for _ in 0..pushed_count {
            drop(self.ns_stack.pop());
        }
        self.in_global_augmentation = prev_global;
    }

    /// Emits `TypeDecl` nodes for namespaces that have callables or nested namespaces (when no
    /// merged `class`/`interface`/`enum`/`type` of the same name already exists) and attaches
    /// nested namespace fields to their parent `TypeDecl`.
    fn finalize_namespaces(&mut self) {
        if self.ns_callables.is_empty() && self.ns_children.is_empty() {
            return;
        }
        let mut type_indices: BTreeMap<String, usize> = BTreeMap::new();
        for (idx, decl) in self.hir.types.iter().enumerate() {
            let _: &mut usize = type_indices.entry(decl.name.clone()).or_insert(idx);
        }
        let mut needed: BTreeSet<String> = BTreeSet::new();
        for (ns_path, members) in &self.ns_callables {
            if !members.is_empty() {
                let _: bool = needed.insert(ns_path.clone());
            }
        }
        for (parent, children) in &self.ns_children {
            let _: bool = needed.insert(parent.clone());
            for (_, child_full, _) in children {
                let _: bool = needed.insert(child_full.clone());
            }
        }
        for ns_path in needed {
            if let Entry::Vacant(slot) = type_indices.entry(ns_path.clone()) {
                let span = self
                    .ns_spans
                    .get(&ns_path)
                    .copied()
                    .unwrap_or(self.file_span);
                let idx = self.hir.types.len();
                self.hir.types.push(TypeDecl::new(
                    ns_path,
                    TypeKind::Struct,
                    Vec::new(),
                    Vec::new(),
                    Vec::new(),
                    None,
                    span,
                ));
                let _: &mut usize = slot.insert(idx);
            }
        }
        for (parent, children) in &self.ns_children {
            if let Some(&parent_idx) = type_indices.get(parent)
                && let Some(parent_decl) = self.hir.types.get_mut(parent_idx)
            {
                for (child_name, child_full, span) in children {
                    if !parent_decl
                        .fields
                        .iter()
                        .any(|field| field.name.as_deref() == Some(child_name.as_str()))
                    {
                        parent_decl.fields.push(Field::new(
                            Some(child_name.clone()),
                            child_full.clone(),
                            *span,
                        ));
                    }
                }
            }
        }
    }

    /// Synthesizes `TypeDecl` nodes for ES5 constructor functions (`X.prototype.m = fn`) when no
    /// `class X` was declared in this file, and binds `this: X` inside the matching constructor
    /// function if present.
    fn finish_prototype_types(&mut self) {
        if self.prototype_types.is_empty() {
            return;
        }
        for (owner, span) in mem::take(&mut self.prototype_types) {
            if self.declared_types.contains(&owner)
                || self.hir.types.iter().any(|ty| ty.name == owner)
            {
                continue;
            }
            let _: bool = self.declared_types.insert(owner.clone());
            self.hir.types.push(TypeDecl::new(
                owner.clone(),
                TypeKind::Class,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                None,
                span,
            ));
            for (ctor_idx, callable) in self.hir.callables.iter().enumerate() {
                if callable.owner_type.is_none()
                    && !callable.is_initializer
                    && callable.name == owner
                    && !self.hir.bindings.iter().any(|binding| {
                        binding.enclosing_callable == Some(ctor_idx) && binding.name == "this"
                    })
                {
                    self.hir.bindings.push(Binding::new(
                        "this".to_owned(),
                        BindingSource::ExplicitType {
                            type_name: owner.clone(),
                        },
                        Some(ctor_idx),
                        callable.span,
                        callable.span,
                    ));
                }
            }
        }
    }

    /// Records the members of the top-level (and nested) namespace `node` declares, if any.
    fn scan_namespace(&mut self, node: AstNode<'_>) {
        self.scan_namespace_in(node, None);
    }

    /// Recursive worker for [`Self::scan_namespace`], tracking the enclosing namespace path.
    #[expect(
        clippy::too_many_lines,
        reason = "single-pass scan of namespace callables, types, overloads, and nested namespaces"
    )]
    fn scan_namespace_in(&mut self, node: AstNode<'_>, parent_path: Option<&str>) {
        let ks = self.ks;
        let fs = self.fs;
        let nk = node.kind_id();
        if nk == ks.export_statement
            || nk == ks.ambient_declaration
            || nk == ks.expression_statement
        {
            for_each_named_child(node, |child| self.scan_namespace_in(child, parent_path));
        } else if nk == ks.internal_module || nk == ks.module {
            let (name_opt, body_opt) = two_fields(node, fs.name, fs.body);
            let Some(name_node) = name_opt.filter(|name| name.kind_id() != ks.string) else {
                return;
            };
            let Some(body) = body_opt else {
                return;
            };
            let raw_name = self.text(name_node);
            if raw_name == "global" && parent_path.is_none() {
                return;
            }
            let mut full_path = parent_path.map(ToOwned::to_owned);
            for seg in raw_name.split('.') {
                let next_path = match &full_path {
                    Some(prev) => {
                        let next = format!("{prev}.{seg}");
                        self.ns_children.entry(prev.clone()).or_default().push((
                            seg.to_owned(),
                            next.clone(),
                            node.span(),
                        ));
                        next
                    }
                    None => seg.to_owned(),
                };
                let _: &mut Span = self
                    .ns_spans
                    .entry(next_path.clone())
                    .or_insert_with(|| node.span());
                full_path = Some(next_path);
            }
            let Some(ns_path) = full_path else {
                return;
            };
            let mut type_members = BTreeSet::new();
            let mut call_members = BTreeSet::new();
            for_each_named_child(body, |child| {
                let inner = if child.kind_id() == ks.export_statement {
                    child
                        .child_by_field_id(fs.declaration)
                        .or_else(|| child.named_child(0))
                } else {
                    Some(child)
                };
                if let Some(decl) = inner {
                    let dk = decl.kind_id();
                    if dk == ks.internal_module || dk == ks.module || dk == ks.expression_statement
                    {
                        self.scan_namespace_in(decl, Some(&ns_path));
                        return;
                    }
                    if dk == ks.function_signature {
                        self.scan_overload_signature(decl);
                        return;
                    }
                    if dk == ks.function_declaration || dk == ks.generator_function_declaration {
                        if let Some(fn_name) = decl.child_by_field_id(fs.name) {
                            let _: bool = call_members.insert(self.text(fn_name).to_owned());
                        }
                        return;
                    }
                    if dk == ks.lexical_declaration || dk == ks.variable_declaration {
                        for_each_named_child(decl, |var_decl| {
                            if var_decl.kind_id() == ks.variable_declarator
                                && let (Some(var_name), Some(val_raw)) =
                                    two_fields(var_decl, fs.name, fs.value)
                                && var_name.kind_id() == ks.identifier
                                && ks.is_function_value(
                                    unwrap_fn(unwrap_expr(val_raw, ks), ks).kind_id(),
                                )
                            {
                                let _: bool = call_members.insert(self.text(var_name).to_owned());
                            }
                        });
                        return;
                    }
                }
                if parent_path.is_none()
                    && let Some(member) = self.declared_name(child)
                    && !self.top_level_names.contains(member)
                {
                    let _: bool = type_members.insert(member.to_owned());
                }
            });
            if !type_members.is_empty() {
                self.namespace_members
                    .entry(raw_name.to_owned())
                    .or_default()
                    .extend(type_members);
            }
            if !call_members.is_empty() {
                self.ns_callables
                    .entry(ns_path)
                    .or_default()
                    .extend(call_members);
            }
        } else {
            // Other node.
        }
    }

    /// The name a declaration statement (possibly `export`ed or `declare`d) introduces.
    fn declared_name(&self, node: AstNode<'_>) -> Option<&'src str> {
        let ks = self.ks;
        let fs = self.fs;
        let nk = node.kind_id();
        if nk == ks.export_statement || nk == ks.ambient_declaration {
            let decl = node
                .child_by_field_id(fs.declaration)
                .or_else(|| node.named_child(0))?;
            self.declared_name(decl)
        } else if nk == ks.class_declaration
            || nk == ks.abstract_class_declaration
            || nk == ks.interface_declaration
            || nk == ks.type_alias_declaration
            || nk == ks.enum_declaration
            || nk == ks.function_declaration
            || nk == ks.generator_function_declaration
            || nk == ks.function_signature
        {
            node.child_by_field_id(fs.name).map(|name| self.text(name))
        } else {
            None
        }
    }

    /// Lowers ES `import` statements (default, named `{ a as b }`, namespace `* as ns`).
    fn import(&mut self, node: AstNode<'_>) {
        let ks = self.ks;
        let fs = self.fs;
        let Some(src) = node.child_by_field_id(fs.source) else {
            return;
        };
        let path = crate::canonical_module_spec(unquote(self.text(src)));
        let mut emitted = false;
        for_each_named_child(node, |clause| {
            if clause.kind_id() != ks.import_clause {
                return;
            }
            emitted = true;
            for_each_named_child(clause, |child| {
                let ck = child.kind_id();
                if ck == ks.identifier {
                    // `import Foo from './foo'` binds the module's `default` export,
                    // whatever its local name (the exporter records `default` for every
                    // `export default` form). A package's default export is its module
                    // object under CommonJS interop (`import path from "path"`,
                    // `path.join()`; `import express from "express"`), so it binds like
                    // `import * as path`: the index drops `default` from a bare specifier
                    // no workspace manifest maps to a workspace file
                    // (`Workspace::bind_js_default_imports`).
                    let symbol = Some("default".to_owned());
                    self.hir.imports.push(Import::new(
                        path.clone(),
                        symbol,
                        Some(self.text(child).to_owned()),
                        false,
                        child.span(),
                    ));
                } else if ck == ks.namespace_import {
                    let alias = child.named_child(0).map(|id| self.text(id).to_owned());
                    self.hir.imports.push(Import::new(
                        path.clone(),
                        None,
                        alias,
                        false,
                        child.span(),
                    ));
                } else if ck == ks.named_imports {
                    for_each_named_child(child, |spec| {
                        if spec.kind_id() == ks.import_specifier
                            && let (Some(name), alias_opt) = two_fields(spec, fs.name, fs.alias)
                        {
                            let alias = alias_opt.map(|id| self.text(id).to_owned());
                            self.hir.imports.push(Import::new(
                                path.clone(),
                                Some(self.text(name).to_owned()),
                                alias,
                                false,
                                spec.span(),
                            ));
                        }
                    });
                } else {
                    // Other import clause child.
                }
            });
        });
        if !emitted {
            self.hir
                .imports
                .push(Import::new(path, None, None, false, node.span()));
        }
    }

    /// Lowers a top-level `const` / `let` / `var`: function values become functions,
    /// `require()` calls become imports, anything else a package-level binding.
    fn top_var_decl(&mut self, node: AstNode<'_>, exported: bool) {
        let ks = self.ks;
        let fs = self.fs;
        for_each_named_child(node, |decl| {
            if decl.kind_id() != ks.variable_declarator {
                return;
            }
            let (Some(name_node), value_raw) = two_fields(decl, fs.name, fs.value) else {
                return;
            };
            let value = value_raw.map(|val| unwrap_expr(val, ks));
            if let Some(init) = value
                && self.require_import(name_node, init)
            {
                return;
            }
            if name_node.kind_id() == ks.identifier
                && let Some(func) = value.map(|val| unwrap_fn(val, ks))
                && ks.is_function_value(func.kind_id())
            {
                let name = self.text(name_node).to_owned();
                let sig_arity = self.declarator_call_sig_arity(decl, value_raw);
                let callable_idx = self.hir.callables.len();
                let callable = Decl {
                    visibility: self.top_visibility(exported, &name),
                    name,
                    kind: CallableKind::Function,
                    func,
                    span: decl.span(),
                    is_static: false,
                    is_property: false,
                };
                self.callable(&callable, None, None);
                if let Some((min_req, any_var)) = sig_arity
                    && let Some(entry) = self.hir.callables.get_mut(callable_idx)
                {
                    widen_callable_arity(entry, min_req, any_var);
                }
                return;
            }
            // `export const devtools = devtoolsImpl as unknown as Devtools`: another name of a
            // module-level function (whatever type it is asserted to have), as
            // `export { devtoolsImpl as devtools }` is.
            if self.text(node).starts_with("const")
                && name_node.kind_id() == ks.identifier
                && let Some(aliased) = value.map(|val| strip_type_casts(val, ks))
                && aliased.kind_id() == ks.identifier
                && self.function_names.contains(self.text(aliased))
                && self.text(aliased) != self.text(name_node)
            {
                let target = self.text(aliased);
                // The function is exported under the other name: other files reach it.
                if self.top_visibility(exported, self.text(name_node)) == Visibility::Public {
                    for callable in &mut self.hir.callables {
                        if callable.name == target
                            && callable.owner_type.is_none()
                            && callable.visibility == Visibility::File
                        {
                            callable.visibility = Visibility::Public;
                        }
                    }
                }
                self.hir.bindings.push(Binding::new(
                    self.text(name_node).to_owned(),
                    BindingSource::FunctionValue {
                        target: target.to_owned(),
                    },
                    None,
                    self.file_span,
                    decl.span(),
                ));
                return;
            }
            if name_node.kind_id() == ks.identifier
                && self.try_top_object_var(node, decl, self.text(name_node), value, exported)
            {
                return;
            }
            self.declarator(
                decl,
                Scope {
                    callable: None,
                    class: None,
                },
                self.file_span,
            );
            if let Some(init) = value {
                let path =
                    (name_node.kind_id() == ks.identifier).then(|| self.text(name_node).to_owned());
                self.module_functions(init, path, Visibility::File);
            }
        });
    }

    /// Records a top-level object-literal variable in [`Self::top_object_literals`] and lowers
    /// it via [`Self::lower_exported_fn_object`] when it holds functions/methods. Returns `true`
    /// when fully lowered.
    fn try_top_object_var(
        &mut self,
        stmt: AstNode<'_>,
        decl: AstNode<'_>,
        var_name: &str,
        value: Option<AstNode<'_>>,
        exported: bool,
    ) -> bool {
        let ks = self.ks;
        let fs = self.fs;
        let obj_node = value.and_then(|init| {
            if init.kind_id() == ks.object {
                Some(init)
            } else if init.kind_id() == ks.call_expression
                && let (Some(func_raw), Some(args)) = two_fields(init, fs.function, fs.arguments)
                && self.text(unwrap_expr(func_raw, ks)) == "Object.freeze"
                && args.named_child_count() == 1
                && let Some(arg0) = args.named_child(0).map(|arg| unwrap_expr(arg, ks))
                && arg0.kind_id() == ks.object
            {
                Some(arg0)
            } else {
                None
            }
        });
        if let Some(obj) = obj_node {
            if self.top_object_literals.contains_key(var_name) {
                if let Some(slot) = self.top_object_literals.get_mut(var_name) {
                    *slot = None;
                }
            } else {
                let info = self.extract_top_object_info(var_name, obj);
                let _prev = self
                    .top_object_literals
                    .insert(var_name.to_owned(), Some(info));
            }
            if (exported || self.text(stmt).starts_with("const"))
                && self.lower_exported_fn_object(var_name, obj, decl.span(), exported)
            {
                return true;
            }
        } else if let Some(slot) = self.top_object_literals.get_mut(var_name) {
            *slot = None;
        } else {
            // Not a tracked object literal.
        }
        false
    }

    /// Lowers an exported object literal whose properties are functions/methods or identifier
    /// references (`export const Utils = { parse: (s) => ... }`, `{ build, renamed: helper }`,
    /// or `Object.freeze({ ... })`) as a `TypeDecl` with static methods and member bindings so
    /// `Utils.parse(...)` and `Utils.build(...)` resolve both same-file and cross-file.
    fn lower_exported_fn_object(
        &mut self,
        obj_name: &str,
        obj: AstNode<'_>,
        span: Span,
        exported: bool,
    ) -> bool {
        let ks = self.ks;
        let fs = self.fs;
        if self.declared_types.contains(obj_name) || obj.named_child_count() == 0 {
            return false;
        }
        let mut entries: Vec<(String, AstNode<'_>, Span, bool)> = Vec::new();
        let mut named_entries: Vec<(String, String, Span)> = Vec::new();
        let mut known_shape = true;
        for_each_named_child(obj, |member| {
            let mk = member.kind_id();
            if mk == ks.shorthand_property_identifier {
                let name = self.text(member).to_owned();
                named_entries.push((name.clone(), name, member.span()));
            } else if mk == ks.method_definition {
                if let Some(name_node) = member.child_by_field_id(fs.name)
                    && (name_node.kind_id() == ks.property_identifier
                        || name_node.kind_id() == ks.identifier)
                {
                    let is_getter = self.modifiers(member, name_node).contains(&"get");
                    entries.push((
                        self.text(name_node).to_owned(),
                        member,
                        member.span(),
                        is_getter,
                    ));
                }
            } else if mk == ks.pair {
                if let (Some(key_node), Some(val_raw)) = two_fields(member, fs.key, fs.value)
                    && (key_node.kind_id() == ks.property_identifier
                        || key_node.kind_id() == ks.identifier)
                {
                    let val = unwrap_fn(unwrap_expr(val_raw, ks), ks);
                    if val.kind_id() == ks.identifier {
                        named_entries.push((
                            self.text(key_node).to_owned(),
                            self.text(val).to_owned(),
                            member.span(),
                        ));
                    } else if ks.is_function_value(val.kind_id()) {
                        entries.push((self.text(key_node).to_owned(), val, member.span(), false));
                    } else {
                        // Data member.
                    }
                }
            } else if mk == ks.spread_element {
                // Members copied from elsewhere: the object's shape is not this literal's.
                known_shape = false;
            } else {
                // Comment or other member.
            }
        });
        if !known_shape || (entries.is_empty() && named_entries.is_empty()) {
            return false;
        }
        let owner_ctx = ClassCtx {
            name: obj_name.to_owned(),
            object_literal: true,
            ..ClassCtx::default()
        };
        let _: bool = self.declared_types.insert(obj_name.to_owned());
        self.hir.types.push(TypeDecl::new(
            obj_name.to_owned(),
            TypeKind::Struct,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            None,
            span,
        ));
        for (prop_name, func_node, entry_span, is_property) in entries {
            let decl = Decl {
                name: prop_name,
                kind: CallableKind::Method,
                func: func_node,
                span: entry_span,
                is_static: true,
                is_property,
                visibility: Visibility::Public,
            };
            self.callable(&decl, Some(&owner_ctx), None);
        }
        let is_exported = exported || self.local_exports.contains(obj_name);
        for (prop_name, target, member_span) in named_entries {
            if is_exported {
                let _: bool = self.published_fn_visibility.insert(target.clone());
                for callable in &mut self.hir.callables {
                    if callable.owner_type.is_none()
                        && callable.name == target
                        && callable.visibility == Visibility::File
                    {
                        callable.visibility = Visibility::Public;
                    }
                }
            }
            self.hir.bindings.push(Binding::new(
                format!("{obj_name}.{prop_name}"),
                BindingSource::FunctionValue { target },
                None,
                self.file_span,
                member_span,
            ));
        }
        true
    }

    /// Extracts [`TopObjectInfo`] from a top-level object literal `obj` named `obj_name` for
    /// later `module.exports = <obj_name>` / `export default <obj_name>` publishing.
    fn extract_top_object_info(&self, obj_name: &str, obj: AstNode<'_>) -> TopObjectInfo {
        let ks = self.ks;
        let fs = self.fs;
        let mut named = Vec::new();
        let mut members = Vec::new();
        for_each_named_child(obj, |member| {
            let mk = member.kind_id();
            if mk == ks.shorthand_property_identifier {
                let name = self.text(member).to_owned();
                named.push((name.clone(), name.clone()));
                members.push(hir::ExportMember::new(Some(name.clone()), Some(name)));
            } else if mk == ks.pair || mk == ks.method_definition {
                let (key_opt, val_opt) = if mk == ks.pair {
                    two_fields(member, fs.key, fs.value)
                } else {
                    (member.child_by_field_id(fs.name), None)
                };
                let Some(key) = key_opt else {
                    return;
                };
                let kk = key.kind_id();
                let callable_key = kk == ks.property_identifier || kk == ks.identifier;
                let key_name = if callable_key || kk == ks.number {
                    Some(self.text(key).to_owned())
                } else if kk == ks.string {
                    Some(unquote(self.text(key)))
                } else {
                    None
                };
                let inline_val = || callable_key.then(|| format!("{obj_name}.{}", self.text(key)));
                let value = if mk == ks.method_definition {
                    inline_val()
                } else {
                    val_opt.map(|val| unwrap_fn(val, ks)).and_then(|val_node| {
                        if val_node.kind_id() == ks.identifier {
                            let target = self.text(val_node).to_owned();
                            if let Some(key_str) = key_name.as_deref()
                                && callable_key
                            {
                                named.push((key_str.to_owned(), target.clone()));
                            }
                            Some(target)
                        } else if ks.is_function_value(val_node.kind_id()) {
                            inline_val()
                        } else {
                            None
                        }
                    })
                };
                members.push(hir::ExportMember::new(key_name, value));
            } else if mk == ks.comment {
                // Ignore comments.
            } else {
                members.push(hir::ExportMember::new(None, None));
            }
        });
        TopObjectInfo { named, members }
    }

    /// Publishes named entries and `default_export_members` for `module.exports = API` /
    /// `export default API` when `API` is a top-level object literal.
    fn publish_top_object_export(&mut self, info: &TopObjectInfo, span: Span) {
        for (key, value) in &info.named {
            self.published_exports
                .push((key.clone(), value.clone(), span));
        }
        self.hir
            .default_export_members
            .extend(info.members.iter().cloned());
    }

    /// Computes the combined `(min_required, any_variadic)` arity from any type annotation or
    /// cast (`: Type`, `as Type`, `satisfies Type`, `<Type>x`, or inline `as { (): ... }`)
    /// wrapping a `variable_declarator` function initializer.
    fn declarator_call_sig_arity(
        &self,
        decl: AstNode<'_>,
        value_raw: Option<AstNode<'_>>,
    ) -> Option<(usize, bool)> {
        let ks = self.ks;
        let fs = self.fs;
        let mut type_nodes = Vec::new();
        if let Some(ty_ann) = decl.child_by_field_id(fs.type_) {
            type_nodes.push(ty_ann);
        }
        if let Some(mut cur) = value_raw {
            loop {
                let ck = cur.kind_id();
                if ck == ks.parenthesized_expression || ck == ks.non_null_expression {
                    let Some(inner) = cur.named_child(0) else {
                        break;
                    };
                    cur = inner;
                } else if ck == ks.as_expression || ck == ks.satisfies_expression {
                    if let Some(ty_node) = cur.named_child(1) {
                        type_nodes.push(ty_node);
                    }
                    let Some(inner) = cur.named_child(0) else {
                        break;
                    };
                    cur = inner;
                } else if ks.type_assertion != 0 && ck == ks.type_assertion {
                    if let Some(first) = cur.named_child(0) {
                        let ty_node = if first.kind_id() == ks.type_arguments {
                            first.named_child(0)
                        } else {
                            Some(first)
                        };
                        if let Some(ty) = ty_node {
                            type_nodes.push(ty);
                        }
                    }
                    let Some(inner) = cur.named_child(1) else {
                        break;
                    };
                    cur = inner;
                } else {
                    break;
                }
            }
        }
        let mut combined: Option<(usize, bool)> = None;
        let mut merge = |req: usize, var: bool| match combined {
            Some((prev_req, prev_var)) => {
                combined = Some((prev_req.min(req), prev_var || var));
            }
            None => combined = Some((req, var)),
        };
        for raw_ty in type_nodes {
            let Some(ty) = unwrap_type_node(raw_ty, ks) else {
                continue;
            };
            let tk = ty.kind_id();
            if tk == ks.type_identifier || tk == ks.nested_type_identifier {
                if let Some(&(req, var)) = self.call_sig_arities.get(self.text(ty)) {
                    merge(req, var);
                }
            } else if tk == ks.generic_type {
                if let Some(name_node) = ty.child_by_field_id(fs.name)
                    && let Some(&(req, var)) = self.call_sig_arities.get(self.text(name_node))
                {
                    merge(req, var);
                }
            } else if tk == ks.object_type || tk == ks.intersection_type {
                let mut members = Vec::new();
                collect_intersection(ty, ks, &mut members);
                for member in members {
                    for_each_named_child(member, |child| {
                        if child.kind_id() == ks.call_signature {
                            let (req, var) = self.sig_arity(child);
                            merge(req, var);
                        }
                    });
                }
            } else {
                // Other type annotation.
            }
        }
        combined
    }

    /// Lowers the functions a module-level expression holds outside any function, whose
    /// bodies would otherwise have no caller: object members under their access path
    /// (`const cookies = { read() {} }` is `cookies.read`, `export default { f() {} }` is
    /// `default.f`), a function assigned to a member path under that path
    /// (`validators.transitional = function ..`), and a named callback under its own name
    /// (`forEach(xs, function each() {})`). An anonymous callback is not lowered.
    fn module_functions(
        &mut self,
        expr: AstNode<'_>,
        path: Option<String>,
        visibility: Visibility,
    ) {
        let ks = self.ks;
        let fs = self.fs;
        let node = unwrap_fn(expr, ks);
        let nk = node.kind_id();
        if ks.is_function_value(nk) {
            let own = node
                .child_by_field_id(fs.name)
                .map(|name| self.text(name).to_owned())
                .filter(|name| !self.top_level_names.contains(name));
            if let Some(name) = path.or(own) {
                self.module_callable(name, node, visibility);
            }
        } else if nk == ks.object {
            let Some(prefix) = path else {
                return;
            };
            for_each_named_child(node, |member| {
                let mk = member.kind_id();
                if mk == ks.method_definition {
                    let Some(key) = member
                        .child_by_field_id(fs.name)
                        .filter(|key| {
                            let kk = key.kind_id();
                            kk == ks.property_identifier || kk == ks.identifier
                        })
                        .map(|key| format!("{prefix}.{}", self.text(key)))
                    else {
                        return;
                    };
                    self.module_callable(key, member, visibility);
                } else if mk == ks.pair {
                    let (key_opt, val_opt) = two_fields(member, fs.key, fs.value);
                    let Some(key) = key_opt
                        .filter(|key| {
                            let kk = key.kind_id();
                            kk == ks.property_identifier || kk == ks.identifier
                        })
                        .map(|key| format!("{prefix}.{}", self.text(key)))
                    else {
                        return;
                    };
                    if let Some(value) = val_opt {
                        self.module_functions(value, Some(key), visibility);
                    }
                } else {
                    // Other object member.
                }
            });
        } else if nk == ks.array {
            // `[function transformRequest() {}]` keeps the path for its functions; an object
            // element has no access path of its own.
            for_each_named_child(node, |child| {
                let element = ks
                    .is_function_value(unwrap_fn(child, ks).kind_id())
                    .then(|| path.clone());
                self.module_functions(child, element.flatten(), visibility);
            });
        } else if nk == ks.ternary_expression || nk == ks.binary_expression {
            let cond_node = if nk == ks.ternary_expression {
                node.child_by_field_id(fs.condition)
            } else {
                None
            };
            for_each_named_child(node, |child| {
                if cond_node.is_none_or(|cond| !cond.same_range(child)) {
                    self.module_functions(child, path.clone(), visibility);
                }
            });
        } else if nk == ks.assignment_expression {
            self.module_assignment(node, path.is_none(), visibility);
        } else if nk == ks.call_expression || nk == ks.new_expression {
            let factory_owner = self.factory_object_owner(node, path.as_deref());
            if let Some(args) = node.child_by_field_id(fs.arguments) {
                for_each_named_child(args, |arg| {
                    let unwrapped_arg = unwrap_fn(arg, ks);
                    if unwrapped_arg.kind_id() == ks.object
                        && let Some(owner) = factory_owner.as_deref()
                    {
                        self.lower_factory_object_methods(unwrapped_arg, owner);
                        return;
                    }
                    let arg_path = (unwrapped_arg.kind_id() == ks.object)
                        .then(|| path.clone())
                        .flatten();
                    self.module_functions(arg, arg_path, Visibility::File);
                });
            }
        } else {
            // Other expression.
        }
    }

    /// Lowers the functions a module-level assignment `node` stores
    /// ([`Self::module_functions`]): under the dotted target (`a.b = function () {}`), and,
    /// for a statement of its own (`top`), the `CommonJS` exports (`exports.slug = ..`,
    /// `module.exports.slug = ..` export `slug`; `module.exports = ..`).
    fn module_assignment(&mut self, node: AstNode<'_>, top: bool, visibility: Visibility) {
        let (Some(left), Some(right)) = two_fields(node, self.fs.left, self.fs.right) else {
            return;
        };
        let target = self.text(left);
        if top && matches!(target, "module.exports" | "exports") {
            self.commonjs_default_export(right, node.span());
            return;
        }
        // `window.Store = store`: a global of the runtime defined by this file.
        if top && self.global_object_assignment(target, right, node.span()) {
            return;
        }
        if let Some((owner, member)) = prototype_dot_member(left, self.source, self.ks, self.fs) {
            let func = unwrap_fn(unwrap_expr(right, self.ks), self.ks);
            if self.ks.is_function_value(func.kind_id()) {
                let _: &mut Span = self
                    .prototype_types
                    .entry(owner.to_owned())
                    .or_insert_with(|| node.span());
                let ctx = ClassCtx {
                    name: owner.to_owned(),
                    ..ClassCtx::default()
                };
                let decl = Decl {
                    name: member,
                    kind: CallableKind::Method,
                    func,
                    span: node.span(),
                    is_static: false,
                    is_property: false,
                    visibility: Visibility::Public,
                };
                let callable_idx = self.hir.callables.len();
                self.callable(&decl, Some(&ctx), None);
                if func.kind_id() == self.ks.arrow_function {
                    self.hir.bindings.retain(|binding| {
                        binding.name != "this" || binding.enclosing_callable != Some(callable_idx)
                    });
                }
                return;
            }
        }
        if top
            && let Some(name) = target
                .strip_prefix("module.exports.")
                .or_else(|| target.strip_prefix("exports."))
                .filter(|name| is_dotted_name(name) && !name.contains('.'))
        {
            self.module_functions(right, Some(name.to_owned()), Visibility::Public);
            return;
        }
        let member_path = is_dotted_name(target).then(|| target.to_owned());
        // A function stored on a member of an exported name (`export function f() {}` then
        // `f.create = () => ..`) is reached through the export from other modules.
        let stored = match target.split_once('.') {
            Some((owner, member))
                if top && !member.contains('.') && self.local_exports.contains(owner) =>
            {
                Visibility::Public
            }
            _ => visibility,
        };
        self.module_functions(right, member_path, stored);
    }

    /// Lowers `module.exports = <value>`, the `CommonJS` module's export: a function is the
    /// module's `default` export (named by its own name when it has one, else `default`), as
    /// is a named function, class or value (`module.exports = Store`); an object's inline
    /// functions are exported under their keys (`module.exports = { parse() {} }`).
    fn commonjs_default_export(&mut self, value: AstNode<'_>, span: Span) {
        let ks = self.ks;
        let fs = self.fs;
        let node = unwrap_fn(value, ks);
        let nk = node.kind_id();
        if ks.is_function_value(nk) {
            let own = node
                .child_by_field_id(fs.name)
                .map(|name| self.text(name).to_owned())
                .filter(|name| !self.top_level_names.contains(name));
            if let Some(name) = own {
                self.module_callable(name.clone(), node, Visibility::Public);
                self.default_export_binding(BindingSource::FunctionValue { target: name }, span);
            } else {
                self.module_callable("default".to_owned(), node, Visibility::Public);
            }
        } else if nk == ks.identifier {
            let ident = self.text(node).to_owned();
            if let Some(Some(obj_info)) = self.top_object_literals.get(&ident).cloned() {
                self.publish_top_object_export(&obj_info, span);
            }
            self.default_export_binding(BindingSource::FunctionValue { target: ident }, span);
        } else if nk == ks.object {
            // `module.exports = { parse, run: runAll }` exports the functions it names.
            self.publish_export_entries(node, span);
            for_each_named_child(node, |member| {
                let mk = member.kind_id();
                let (key, func) = if mk == ks.method_definition {
                    (member.child_by_field_id(fs.name), Some(member))
                } else if mk == ks.pair {
                    let (key, val) = two_fields(member, fs.key, fs.value);
                    (key, val.map(|inner| unwrap_fn(inner, ks)))
                } else {
                    (None, None)
                };
                let (Some(key_node), Some(func_node)) = (key, func) else {
                    return;
                };
                let kk = key_node.kind_id();
                let is_fn = func_node.kind_id() == ks.method_definition
                    || ks.is_function_value(func_node.kind_id());
                if is_fn && (kk == ks.property_identifier || kk == ks.identifier) {
                    let name = self.text(key_node).to_owned();
                    self.module_callable(name, func_node, Visibility::Public);
                }
            });
        } else if nk == ks.new_expression || nk == ks.call_expression {
            let source = self.value_source(node);
            self.default_export_binding(source, span);
        } else {
            // Another value exports no callable.
        }
    }

    /// Returns the interface/class owner name for an object literal passed to a generic
    /// factory/constructor call (`factory<Iface>(..., { m() {} })`) or assigned to a `const`
    /// whose name matches a same-file declared type.
    fn factory_object_owner(&self, call_node: AstNode<'_>, path: Option<&str>) -> Option<String> {
        if let Some(type_args) = call_node.child_by_field_id(self.fs.type_arguments)
            && let Some(first_arg) = type_args.named_child(0)
        {
            let raw = self.type_text(first_arg);
            let base = raw.split('<').next().unwrap_or(&raw).trim();
            if is_concrete_type_name(base) && is_dotted_name(base) && !is_builtin_container(base) {
                return Some(base.to_owned());
            }
        }
        path.filter(|name| self.declared_types.contains(*name))
            .map(str::to_owned)
    }

    /// Lowers methods of an object literal passed to a typed factory call as public methods
    /// owned by `owner`, binding `this` to `owner` and applying contextual interface types.
    fn lower_factory_object_methods(&mut self, object: AstNode<'_>, owner: &str) {
        let ks = self.ks;
        let fs = self.fs;
        let ctx = ClassCtx {
            name: owner.to_owned(),
            ..ClassCtx::default()
        };
        for_each_named_child(object, |member| {
            let mk = member.kind_id();
            if mk == ks.method_definition {
                let Some(name_node) = member.child_by_field_id(fs.name).filter(|key| {
                    let kk = key.kind_id();
                    kk == ks.property_identifier || kk == ks.identifier
                }) else {
                    return;
                };
                let mods = self.modifiers(member, name_node);
                let decl = Decl {
                    name: self.text(name_node).to_owned(),
                    kind: CallableKind::Method,
                    func: member,
                    span: member.span(),
                    is_static: false,
                    is_property: mods.contains(&"get"),
                    visibility: Visibility::Public,
                };
                self.callable(&decl, Some(&ctx), None);
            } else if mk == ks.pair {
                let (Some(key_node), Some(val_raw)) = two_fields(member, fs.key, fs.value) else {
                    return;
                };
                let kk = key_node.kind_id();
                let val_node = unwrap_fn(val_raw, ks);
                if (kk == ks.property_identifier || kk == ks.identifier)
                    && ks.is_function_value(val_node.kind_id())
                {
                    let decl = Decl {
                        name: self.text(key_node).to_owned(),
                        kind: CallableKind::Method,
                        func: val_node,
                        span: member.span(),
                        is_static: false,
                        is_property: false,
                        visibility: Visibility::Public,
                    };
                    self.callable(&decl, Some(&ctx), None);
                }
            } else {
                // Other object member.
            }
        });
    }

    /// Lowers the module-level function `func` as the callable `name` with `visibility`.
    fn module_callable(&mut self, name: String, func: AstNode<'_>, visibility: Visibility) {
        let decl = Decl {
            name,
            kind: CallableKind::Function,
            func,
            span: func.span(),
            is_static: false,
            is_property: false,
            visibility,
        };
        self.callable(&decl, None, None);
    }

    /// Lowers `const x = require('./x')` / `const { a, b: c } = require('./x')` to imports.
    fn require_import(&mut self, name_node: AstNode<'_>, value: AstNode<'_>) -> bool {
        let ks = self.ks;
        let fs = self.fs;
        if value.kind_id() != ks.call_expression {
            return false;
        }
        let (func_opt, args_opt) = two_fields(value, fs.function, fs.arguments);
        if func_opt.is_none_or(|func| self.text(func) != "require") {
            return false;
        }
        let Some(spec) = args_opt
            .and_then(|args| args.named_child(0))
            .filter(|arg| arg.kind_id() == ks.string)
        else {
            return false;
        };
        let path = crate::canonical_module_spec(unquote(self.text(spec)));
        self.pattern_import(name_node, path)
    }

    /// The module a dynamic `import("./lib")` (with or without `await`) loads.
    fn dynamic_import_spec(&self, value: AstNode<'_>) -> Option<String> {
        let ks = self.ks;
        let fs = self.fs;
        let call = unwrap_expr(value, ks);
        if call.kind_id() != ks.call_expression {
            return None;
        }
        let (func, args) = two_fields(call, fs.function, fs.arguments);
        if func?.kind_id() != ks.import_kw {
            return None;
        }
        let spec = args?
            .named_child(0)
            .filter(|arg| arg.kind_id() == ks.string)?;
        Some(crate::canonical_module_spec(unquote(self.text(spec))))
    }

    /// Lowers the names `name_node` binds to the module `path` (`m` of `const m = require(..)`
    /// or `await import(..)`, `a` and `c` of `const { a, b: c } = ..`) to imports.
    fn pattern_import(&mut self, name_node: AstNode<'_>, path: String) -> bool {
        let ks = self.ks;
        let fs = self.fs;
        let nk = name_node.kind_id();
        if nk == ks.identifier {
            self.hir.imports.push(Import::new(
                path,
                None,
                Some(self.text(name_node).to_owned()),
                false,
                name_node.span(),
            ));
        } else if nk == ks.object_pattern {
            for_each_named_child(name_node, |prop| {
                let pk = prop.kind_id();
                let (symbol, alias) = if pk == ks.shorthand_property_identifier_pattern {
                    (self.text(prop), None)
                } else if pk == ks.pair_pattern {
                    let (Some(key), Some(val)) = two_fields(prop, fs.key, fs.value) else {
                        return;
                    };
                    (self.text(key), Some(self.text(val).to_owned()))
                } else {
                    return;
                };
                self.hir.imports.push(Import::new(
                    path.clone(),
                    Some(symbol.to_owned()),
                    alias,
                    false,
                    prop.span(),
                ));
            });
        } else {
            return false;
        }
        true
    }

    /// Lowers a class declaration: its bases, fields, and members.
    fn class(&mut self, node: AstNode<'_>) {
        let ks = self.ks;
        let fs = self.fs;
        let (Some(name_node), body) = two_fields(node, fs.name, fs.body) else {
            return;
        };
        let mut ctx = ClassCtx {
            name: self.text(name_node).to_owned(),
            base: None,
            members: BTreeSet::new(),
            type_params: self.type_param_names(node),
            type_param_bounds: self.type_param_bounds(node),
            method_aliases: BTreeMap::new(),
            this_object_fields: BTreeMap::new(),
            object_literal: false,
        };
        if let Some(body_node) = body {
            for_each_named_child(body_node, |member| {
                if let Some(mem_name) = member.child_by_field_id(fs.name) {
                    let _: bool = ctx.members.insert(self.text(mem_name).to_owned());
                }
            });
        }
        self.scan_class_body_ctx(body, &mut ctx);
        let mut fields = Vec::new();
        for_each_named_child(node, |heritage| {
            if heritage.kind_id() != ks.class_heritage {
                return;
            }
            for_each_named_child(heritage, |clause| {
                let ck = clause.kind_id();
                if ck == ks.extends_clause {
                    self.lower_extends_clause(clause, &mut ctx, &mut fields);
                } else if ck == ks.implements_clause {
                    for_each_named_child(clause, |ty| {
                        let primary = self.type_text(ty);
                        self.ref_fields("", ty, &primary, &ctx.type_params, &mut fields);
                        fields.push(Field::new(None, primary, ty.span()));
                    });
                } else {
                    // Other heritage clauses carry no type relation.
                }
            });
        });
        let first_member = self.hir.callables.len();
        if let Some(body_node) = body {
            // A member's span covers the decorators written before it (`@Get('/a') m() {}`).
            let mut decorated: Option<Span> = None;
            for_each_named_child(body_node, |member| {
                if member.kind_id() == ks.decorator {
                    decorated = decorated.or_else(|| Some(member.span()));
                    return;
                }
                if member.kind_id() == ks.comment {
                    return;
                }
                self.class_member(member, &ctx, &mut fields, decorated.take());
            });
        }
        self.class_initializers(node, body, &ctx, first_member);
        self.hir.types.push(TypeDecl::new(
            ctx.name,
            TypeKind::Class,
            self.type_params(node),
            fields,
            Vec::new(),
            None,
            node.span(),
        ));
    }

    /// Lowers an `extends Base<Args...>` clause, recording the base class, type-argument
    /// references, and specialized inherited generic fields from same-file base classes.
    fn lower_extends_clause(
        &self,
        clause: AstNode<'_>,
        ctx: &mut ClassCtx,
        fields: &mut Vec<Field>,
    ) {
        let ks = self.ks;
        let base_name = clause.child_by_field_id(self.fs.value).and_then(|value| {
            let base = self.text(value);
            is_dotted_name(base).then(|| base.to_owned())
        });
        if let Some(base) = base_name.as_ref() {
            ctx.base = Some(base.clone());
            fields.push(Field::new(None, base.clone(), clause.span()));
        }
        for_each_named_child(clause, |args| {
            if args.kind_id() != ks.type_arguments {
                return;
            }
            self.ref_fields("", args, "", &ctx.type_params, fields);
            if let Some(base) = base_name.as_deref()
                && let Some((base_params, base_fields)) = self.generic_fields.get(base)
            {
                let mut arg_nodes = Vec::with_capacity(args.named_child_count());
                for_each_named_child(args, |arg| arg_nodes.push(arg));
                for (field_name, field_type) in base_fields {
                    if ctx.members.contains(field_name) {
                        continue;
                    }
                    let Some(param_idx) = base_params.iter().position(|param| param == field_type)
                    else {
                        continue;
                    };
                    let Some(arg_node) = arg_nodes.get(param_idx) else {
                        continue;
                    };
                    let specialized = self.type_text(*arg_node);
                    if is_concrete_type_name(&specialized) {
                        fields.push(Field::new(
                            Some(field_name.clone()),
                            specialized,
                            clause.span(),
                        ));
                    }
                }
            }
        });
    }

    /// Pre-scans a class body for instance method aliases (`augment = this.extend`) and
    /// constructor `this.prop = { key: new Type() }` initializations.
    fn scan_class_body_ctx(&self, body: Option<AstNode<'_>>, ctx: &mut ClassCtx) {
        let ks = self.ks;
        let fs = self.fs;
        let Some(body_node) = body else {
            return;
        };
        for_each_named_child(body_node, |member| {
            let mk = member.kind_id();
            if mk == ks.public_field_definition {
                let (Some(name_node), val_raw_opt) = two_fields(member, fs.name, fs.value) else {
                    return;
                };
                let mods = self.modifiers(member, name_node);
                if mods.contains(&"static") {
                    return;
                }
                if let Some(val_node) = val_raw_opt.map(|val| unwrap_expr(val, ks))
                    && val_node.kind_id() == ks.member_expression
                    && let (Some(obj_raw), Some(prop)) =
                        two_fields(val_node, fs.object, fs.property)
                    && unwrap_expr(obj_raw, ks).kind_id() == ks.this_kw
                {
                    let target_method = self.text(prop);
                    if ctx.members.contains(target_method) {
                        drop(
                            ctx.method_aliases
                                .insert(self.text(name_node).to_owned(), target_method.to_owned()),
                        );
                    }
                }
            } else if mk == ks.method_definition {
                let (Some(name_node), ctor_body_opt) = two_fields(member, fs.name, fs.body) else {
                    return;
                };
                if self.text(name_node) == "constructor"
                    && let Some(ctor_body) = ctor_body_opt
                {
                    self.scan_ctor_this_objects(ctor_body, &mut ctx.this_object_fields);
                }
            } else {
                // Other class member.
            }
        });
    }

    /// Scans top-level statements in a constructor body for `this.prop = { key: new Type() }`.
    fn scan_ctor_this_objects(
        &self,
        ctor_body: AstNode<'_>,
        out: &mut BTreeMap<(String, String), String>,
    ) {
        let ks = self.ks;
        let fs = self.fs;
        for_each_named_child(ctor_body, |stmt| {
            if stmt.kind_id() != ks.expression_statement {
                return;
            }
            let Some(assign) = stmt
                .named_child(0)
                .filter(|expr| expr.kind_id() == ks.assignment_expression)
            else {
                return;
            };
            let (Some(left_raw), Some(right_raw)) = two_fields(assign, fs.left, fs.right) else {
                return;
            };
            let left = unwrap_expr(left_raw, ks);
            let right = unwrap_expr(right_raw, ks);
            if left.kind_id() != ks.member_expression || right.kind_id() != ks.object {
                return;
            }
            let (Some(obj_raw), Some(prop_node)) = two_fields(left, fs.object, fs.property) else {
                return;
            };
            if unwrap_expr(obj_raw, ks).kind_id() != ks.this_kw {
                return;
            }
            let prop_name = self.text(prop_node);
            for_each_named_child(right, |pair| {
                if pair.kind_id() != ks.pair {
                    return;
                }
                let (Some(key_node), Some(val_raw)) = two_fields(pair, fs.key, fs.value) else {
                    return;
                };
                let kk = key_node.kind_id();
                if kk != ks.property_identifier && kk != ks.identifier {
                    return;
                }
                let val_node = unwrap_expr(val_raw, ks);
                if let Some(ty_name) = self.new_type(val_node)
                    && is_concrete_type_name(&ty_name)
                {
                    drop(out.insert(
                        (prop_name.to_owned(), self.text(key_node).to_owned()),
                        ty_name,
                    ));
                }
            });
        });
    }

    /// Lowers the code a class runs outside its methods. Decorators, the `extends` expression,
    /// static field initializers and `static {}` blocks run when the class is defined (in
    /// `module_init` for a module-level class); instance field initializers run in the
    /// constructor, synthesized (`<Class>.constructor`, calling the base constructor) when
    /// the class declares none and an initializer makes a call.
    fn class_initializers(
        &mut self,
        node: AstNode<'_>,
        body: Option<AstNode<'_>>,
        ctx: &ClassCtx,
        first_member: usize,
    ) {
        let ks = self.ks;
        let fs = self.fs;
        let defining = Scope {
            callable: None,
            class: Some(ctx),
        };
        for_each_named_child(node, |child| {
            let ck = child.kind_id();
            if ck == ks.decorator {
                self.walk(child, defining, self.file_span, false);
            } else if ck == ks.class_heritage {
                for_each_named_child(child, |clause| {
                    if clause.kind_id() == ks.extends_clause
                        && let Some(value) = clause.child_by_field_id(fs.value)
                    {
                        self.walk(value, defining, self.file_span, false);
                    }
                });
            } else {
                // Name, type parameters, body.
            }
        });
        let Some(body_node) = body else {
            return;
        };
        let mut instance_inits = Vec::new();
        for_each_named_child(body_node, |member| {
            let mk = member.kind_id();
            if mk == ks.decorator {
                self.walk(member, defining, self.file_span, false);
            } else if mk == ks.class_static_block {
                if let Some(block) = member.child_by_field_id(fs.body) {
                    self.walk(block, defining, block.span(), false);
                }
            } else if mk == ks.public_field_definition {
                for_each_named_child(member, |part| {
                    if part.kind_id() == ks.decorator {
                        self.walk(part, defining, self.file_span, false);
                    }
                });
                let (Some(name_node), Some(value)) = two_fields(member, fs.name, fs.value) else {
                    return;
                };
                if self.modifiers(member, name_node).contains(&"static") {
                    self.walk(value, defining, self.file_span, false);
                } else {
                    instance_inits.push((member, value));
                }
            } else if mk == ks.method_definition {
                // Parameter decorators (`m(@Inject(T) t: T)`) run when the class is defined.
                if let Some(params) = member.child_by_field_id(fs.parameters) {
                    for_each_named_child(params, |param| {
                        for_each_named_child(param, |part| {
                            if part.kind_id() == ks.decorator {
                                self.walk(part, defining, self.file_span, false);
                            }
                        });
                    });
                }
            } else {
                // Other members run nothing when the class is defined.
            }
        });
        let runs_code: Vec<(AstNode<'_>, AstNode<'_>)> = instance_inits
            .into_iter()
            .filter(|(_, value)| {
                !self
                    .lowered_fns
                    .contains(&unwrap_expr(*value, ks).start_byte())
                    && self.contains_call(*value)
            })
            .collect();
        let (Some(first), Some(last)) = (runs_code.first(), runs_code.last()) else {
            return;
        };
        let ctor = self
            .hir
            .callables
            .iter()
            .enumerate()
            .skip(first_member)
            .find(|(_, callable)| {
                callable.kind == CallableKind::Constructor
                    && callable.owner_type.as_deref() == Some(ctx.name.as_str())
            })
            .map(|(idx, _)| idx);
        let ctor_idx = ctor.unwrap_or_else(|| self.synthesize_constructor(ctx, first.0, last.0));
        let in_ctor = Scope {
            callable: Some(ctor_idx),
            class: Some(ctx),
        };
        for (member, value) in runs_code {
            self.walk(value, in_ctor, member.span(), false);
        }
    }

    /// Emits the implicit constructor of a class that declares none but whose instance field
    /// initializers (`first` through `last`) make calls: it runs them, after calling the base
    /// class constructor (`super(...args)`) when the class extends one.
    fn synthesize_constructor(
        &mut self,
        ctx: &ClassCtx,
        first: AstNode<'_>,
        last: AstNode<'_>,
    ) -> usize {
        let idx = self.hir.callables.len();
        let span = join_spans(first.span(), last.span());
        self.hir.callables.push(
            Callable::new(
                "constructor".to_owned(),
                CallableKind::Constructor,
                Some(ctx.name.clone()),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                span,
            )
            .with_arity(true, 0)
            .with_visibility(Visibility::Public),
        );
        self.hir.bindings.push(Binding::new(
            "this".to_owned(),
            BindingSource::ExplicitType {
                type_name: ctx.name.clone(),
            },
            Some(idx),
            span,
            span,
        ));
        if let Some(base) = ctx.base.clone() {
            self.hir
                .calls
                .push(CallSite::new(base, None, Vec::new(), Some(idx), span));
        }
        idx
    }

    /// Whether `node` holds a call, `new` or tagged template outside nested functions.
    fn contains_call(&self, node: AstNode<'_>) -> bool {
        let ks = self.ks;
        let kind = node.kind_id();
        if kind == ks.call_expression || kind == ks.new_expression {
            return true;
        }
        if ks.is_function_value(kind) || ks.is_walk_leaf(kind) {
            return false;
        }
        any_named_child(node, |child| self.contains_call(child))
    }

    /// Lowers one class body member (method, accessor, field, or abstract signature).
    /// `decorated` is the span of the decorators written before it, if any.
    fn class_member(
        &mut self,
        member: AstNode<'_>,
        ctx: &ClassCtx,
        fields: &mut Vec<Field>,
        decorated: Option<Span>,
    ) {
        let ks = self.ks;
        let fs = self.fs;
        let mk = member.kind_id();
        let member_span =
            decorated.map_or_else(|| member.span(), |deco| join_spans(deco, member.span()));
        if mk == ks.method_definition || mk == ks.abstract_method_signature {
            let Some(name_node) = member.child_by_field_id(fs.name) else {
                return;
            };
            let nk = name_node.kind_id();
            if nk != ks.property_identifier && nk != ks.private_property_identifier {
                return;
            }
            let name = self.text(name_node).to_owned();
            let modifiers = self.modifiers(member, name_node);
            let visibility = member_visibility(&name, &modifiers);
            let is_static = modifiers.contains(&"static");
            let kind = if name == "constructor" && !is_static {
                CallableKind::Constructor
            } else {
                CallableKind::Method
            };
            let decl = Decl {
                name,
                kind,
                func: member,
                span: member_span,
                is_static,
                is_property: modifiers.contains(&"get"),
                visibility,
            };
            self.callable(&decl, Some(ctx), Some(fields));
        } else if mk == ks.public_field_definition {
            let (Some(name_node), ty_node, val_raw) =
                three_fields(member, fs.name, fs.type_, fs.value)
            else {
                return;
            };
            let nk = name_node.kind_id();
            if nk != ks.property_identifier && nk != ks.private_property_identifier {
                return;
            }
            let name = self.text(name_node).to_owned();
            let modifiers = self.modifiers(member, name_node);
            let visibility = member_visibility(&name, &modifiers);
            let is_static = modifiers.contains(&"static");
            let value = val_raw.map(|val| unwrap_expr(val, ks));
            if let Some(func) = value
                && (func.kind_id() == ks.arrow_function || func.kind_id() == ks.function_expression)
            {
                let decl = Decl {
                    name,
                    kind: CallableKind::Method,
                    func,
                    span: member_span,
                    is_static,
                    is_property: false,
                    visibility,
                };
                self.callable(&decl, Some(ctx), None);
                return;
            }
            let ty = if let Some(inline_obj) =
                ty_node.and_then(|node| self.unwrap_inline_object_type(node))
            {
                let synth_name = format!("{}.{name}", ctx.name);
                let synth_decl =
                    self.object_type(synth_name.clone(), inline_obj, Some(inline_obj), Vec::new());
                self.hir.types.push(synth_decl);
                synth_name
            } else {
                let raw_ty = if let Some(ty_ann) = ty_node {
                    self.lower_type_with_inline_objects(ty_ann)
                } else if let Some(val) = value {
                    self.lower_new_type_with_inline_objects(val)
                        .or_else(|| self.infer_this_wrapper_new_type(val))
                        .unwrap_or_default()
                } else {
                    String::new()
                };
                substitute_bound(&raw_ty, &ctx.type_param_bounds)
            };
            fields.push(Field::new(Some(name.clone()), ty.clone(), member.span()));
            if let Some(val_ty) = extract_map_value_type(&ty) {
                drop(self.known_map_values.insert(name.clone(), val_ty));
            }
            if let Some(node) = ty_node {
                self.ref_fields(&name, node, &ty, &ctx.type_params, fields);
            }
            // The initializer's calls are lowered by `class_initializers`.
        } else {
            // Other class member.
        }
    }

    /// Words before a member's name (`static`, `get`, `async`, `private`, `readonly`).
    fn modifiers(&self, member: AstNode<'_>, name: AstNode<'_>) -> Vec<&'src str> {
        let start = member.start_byte();
        let end = name.start_byte();
        self.source
            .get(start..end)
            .unwrap_or("")
            .split(|ch: char| !(ch.is_alphanumeric() || ch == '_' || ch == '@'))
            .filter(|word| !word.is_empty())
            .collect()
    }

    /// Emits one callable, binds its parameters, and walks its body. A constructor's parameter
    /// properties are appended to `fields`.
    fn callable(
        &mut self,
        decl: &Decl<'_>,
        class: Option<&ClassCtx>,
        fields: Option<&mut Vec<Field>>,
    ) {
        let fs = self.fs;
        let _: bool = self.lowered_fns.insert(decl.func.start_byte());
        let (params, return_types) = self.callable_signature(decl, class);
        let callable_idx = self.hir.callables.len();
        let ns_owner = if class.is_none() {
            self.current_namespace()
        } else {
            None
        };
        let (owner_type, kind, is_static) = class.map_or_else(
            || {
                ns_owner.map_or((None, decl.kind, decl.is_static), |ns| {
                    (Some(ns), CallableKind::Method, true)
                })
            },
            |ctx| (Some(ctx.name.clone()), decl.kind, decl.is_static),
        );
        self.hir.callables.push(
            Callable::new(
                decl.name.clone(),
                kind,
                owner_type,
                self.type_params(decl.func),
                params.list.clone(),
                return_types,
                decl.span,
            )
            .with_arity(params.is_variadic, params.optional)
            .with_static(is_static)
            .with_property(decl.is_property)
            .with_visibility(decl.visibility)
            // An `abstract m(): T;` member is a declaration: implementations override it.
            .with_body(decl.func.kind_id() != self.ks.abstract_method_signature),
        );
        let (params_node_opt, body_opt) = two_fields(decl.func, fs.parameters, fs.body);
        if let Some(body) = body_opt {
            let scope_span = body.span();
            if let Some(ctx) = class
                && !decl.is_static
            {
                // `this` is visible in parameter defaults too (`m(x = this.y)`).
                self.hir.bindings.push(Binding::new(
                    "this".to_owned(),
                    BindingSource::ExplicitType {
                        type_name: ctx.name.clone(),
                    },
                    Some(callable_idx),
                    decl.func.span(),
                    decl.span,
                ));
            }
            self.local_names.push(BTreeSet::new());
            self.local_call_callees.push(BTreeMap::new());
            self.local_uniform_objects.push(BTreeMap::new());
            self.bind_params(&params, Some(callable_idx), scope_span, decl.span, None);
            let scope = Scope {
                callable: Some(callable_idx),
                class,
            };
            // Parameters hide outer nested functions of their name; the body's own nested
            // functions (hoisted) hide both.
            let mut frame: Vec<(String, Option<String>)> = params
                .list
                .iter()
                .filter_map(|param| param.name.clone())
                .chain(params.destructured.iter().cloned())
                .map(|name| (name, None))
                .collect();
            let mut declared = BTreeSet::new();
            self.prescan_nested(body, &decl.name, &mut frame, &mut declared);
            let ret_obj_entry = self.prepare_callable_return_shape(
                callable_idx,
                decl,
                class,
                body,
                scope_span,
                &frame,
            );
            self.nested.push(frame);
            self.ret_obj_methods.push(ret_obj_entry);
            // Parameter defaults run in the callable (`#a(x = this.#req)`).
            if let Some(params_node) = params_node_opt {
                for_each_named_child(params_node, |param| {
                    if let Some(default) = param.child_by_field_id(fs.value) {
                        self.walk(default, scope, scope_span, false);
                    }
                });
            }
            self.walk(body, scope, scope_span, false);
            drop(self.local_names.pop());
            drop(self.local_call_callees.pop());
            drop(self.local_uniform_objects.pop());
            drop(self.nested.pop());
            drop(self.ret_obj_methods.pop());
        }
        if decl.kind == CallableKind::Constructor
            && let Some(out) = fields
        {
            out.extend(params.properties);
        }
    }

    /// Synthesizes a return struct for an unannotated callable that returns an object literal
    /// exposing local nested functions or inline methods, or records returned callables on
    /// [`Callable::returned_values`].
    fn prepare_callable_return_shape(
        &mut self,
        callable_idx: usize,
        decl: &Decl<'_>,
        class: Option<&ClassCtx>,
        body: AstNode<'_>,
        scope_span: Span,
        frame: &[(String, Option<String>)],
    ) -> Option<RetObjMethods> {
        let returned = self.returned_function_values(body, frame);
        if let Some(entry) = self.hir.callables.get_mut(callable_idx) {
            entry.returned_values = returned;
        }
        if !self
            .hir
            .callables
            .get(callable_idx)
            .is_some_and(|entry| entry.return_types.is_empty())
        {
            return None;
        }
        let shape = self.collect_returned_object_shape(body, frame);
        if shape.named_methods.is_empty() && shape.inline_methods.is_empty() {
            return None;
        }
        let base_synth = class.map_or_else(
            || format!("__ret_{}", decl.name),
            |ctx| format!("__ret_{}_{}", ctx.name, decl.name),
        );
        let synth_name = if self.declared_types.insert(base_synth.clone()) {
            base_synth
        } else {
            let dedup = format!("{base_synth}_{callable_idx}");
            let _: bool = self.declared_types.insert(dedup.clone());
            dedup
        };
        let self_binding = format!("__ret_self_{callable_idx}");
        let mut method_names: BTreeSet<String> = shape.named_methods.keys().cloned().collect();
        for (name, _, _, _, _) in &shape.inline_methods {
            let _: bool = method_names.insert(name.clone());
        }
        self.hir.types.push(TypeDecl::new(
            synth_name.clone(),
            TypeKind::Struct,
            Vec::new(),
            Vec::new(),
            method_names.into_iter().collect(),
            None,
            decl.span,
        ));
        if let Some(entry) = self.hir.callables.get_mut(callable_idx) {
            entry.return_types.push(synth_name.clone());
        }
        self.hir.bindings.push(Binding::new(
            self_binding.clone(),
            BindingSource::ExplicitType {
                type_name: synth_name.clone(),
            },
            Some(callable_idx),
            scope_span,
            decl.span,
        ));
        for (method_name, func_node, entry_span, is_property, is_arrow) in shape.inline_methods {
            let ret_owner_ctx = ClassCtx {
                name: synth_name.clone(),
                object_literal: !is_arrow,
                ..ClassCtx::default()
            };
            let method_idx = self.hir.callables.len();
            let method_decl = Decl {
                name: method_name,
                kind: CallableKind::Method,
                func: func_node,
                span: entry_span,
                is_static: false,
                is_property,
                visibility: Visibility::Public,
            };
            self.callable(&method_decl, Some(&ret_owner_ctx), None);
            if is_arrow {
                self.hir.bindings.retain(|binding| {
                    binding.name != "this" || binding.enclosing_callable != Some(method_idx)
                });
            }
            self.captures
                .push((callable_idx, method_idx, entry_span, is_arrow));
        }
        let mut local_to_key = BTreeMap::new();
        for (key, local) in shape.named_methods {
            let _: &mut String = local_to_key.entry(local).or_insert(key);
        }
        Some(RetObjMethods {
            synth_name,
            self_binding,
            local_to_key,
        })
    }

    /// Lowers a callable's parameters and return types, applying inline object-type param
    /// lowering, overload arity widening, contextual interface typing, and static `this` returns.
    fn callable_signature(
        &mut self,
        decl: &Decl<'_>,
        class: Option<&ClassCtx>,
    ) -> (Params, Vec<String>) {
        let fs = self.fs;
        let mut params = self.params(decl.func);
        self.lower_inline_object_params(decl, class, &mut params);
        // In TypeScript, trailing parameters typed as `void`, `undefined`, or an enclosing
        // class/callable type parameter (which may be instantiated with `void`) can be omitted
        // at call sites (`emitter.fire()` when `Emitter<void>`).
        let fn_tparams = self.type_param_names(decl.func);
        let optional_end = params.list.len().saturating_sub(
            usize::try_from(params.optional)
                .unwrap_or(0)
                .saturating_add(usize::from(params.is_variadic)),
        );
        for param in params
            .list
            .get(..optional_end)
            .unwrap_or_default()
            .iter()
            .rev()
        {
            let ty = param.type_name.trim();
            let is_omittable = ty == "void"
                || ty == "undefined"
                || fn_tparams.iter().any(|tp| tp == ty)
                || class.is_some_and(|ctx| ctx.type_params.iter().any(|tp| tp == ty));
            if is_omittable {
                params.optional = params.optional.saturating_add(1);
            } else {
                break;
            }
        }
        if class.is_none() && decl.kind == CallableKind::Function {
            self.apply_overload_arity(&decl.name, &mut params);
        }
        let (ret_opt, body_opt) = two_fields(decl.func, fs.return_type, fs.body);
        let mut return_types: Vec<String> = ret_opt
            .map(|ret| self.callable_return_type(ret, class))
            .into_iter()
            .collect();
        if decl.kind == CallableKind::Method
            && let Some(ctx) = class
        {
            self.apply_interface_context(&ctx.name, &decl.name, &mut params, &mut return_types);
        }
        if return_types.is_empty()
            && let Some(body) = body_opt
        {
            if decl.is_static
                && let Some(ctx) = class
                && self.infer_static_this_return(body, &ctx.name)
            {
                return_types.push(ctx.name.clone());
            } else if let Some(inferred) = self.infer_return_type(body, class, &fn_tparams) {
                // An `async` function returns a promise of what its `return`s return.
                if self.is_async(decl.func) && !inferred.starts_with("Promise<") {
                    return_types.push(format!("Promise<{inferred}>"));
                } else {
                    return_types.push(inferred);
                }
            } else {
                // No inferred return type.
            }
        }
        (params, return_types)
    }

    /// Emits synthetic interface [`TypeDecl`]s for parameters annotated with an inline
    /// `object_type` (`guards: { keySchema?: ZodType }`), updating each parameter's type name.
    fn lower_inline_object_params(
        &mut self,
        decl: &Decl<'_>,
        class: Option<&ClassCtx>,
        params: &mut Params,
    ) {
        let ks = self.ks;
        let fs = self.fs;
        let Some(list) = decl.func.child_by_field_id(fs.parameters) else {
            return;
        };
        let mut param_idx = 0_usize;
        for_each_named_child(list, |child| {
            let ck = child.kind_id();
            if ck != ks.required_parameter && ck != ks.optional_parameter {
                return;
            }
            let (Some(pattern), ty_opt) = two_fields(child, fs.pattern, fs.type_) else {
                return;
            };
            if pattern.kind_id() == ks.this_kw {
                return;
            }
            let cur_idx = param_idx;
            param_idx = param_idx.saturating_add(1);
            let Some(param) = params.list.get_mut(cur_idx) else {
                return;
            };
            let Some(param_name) = param.name.as_deref() else {
                return;
            };
            let Some(ty_node) = ty_opt else {
                return;
            };
            if let Some(inline_obj) = self.unwrap_inline_object_type(ty_node) {
                let synth_name = class.map_or_else(
                    || format!("{}.{param_name}", decl.name),
                    |ctx| format!("{}.{}.{param_name}", ctx.name, decl.name),
                );
                let synth_decl =
                    self.object_type(synth_name.clone(), inline_obj, Some(inline_obj), Vec::new());
                self.hir.types.push(synth_decl);
                param.type_name = synth_name;
            } else {
                let lowered = self.lower_type_with_inline_objects(ty_node);
                if lowered != param.type_name
                    && (lowered.contains("__obj_") || lowered.contains("__tuple_"))
                {
                    param.type_name = lowered;
                }
            }
        });
    }

    /// Fills unannotated (or `any`-typed) parameters and return types of a method from a
    /// same-file `interface` signature of the same owner and method name.
    fn apply_interface_context(
        &self,
        owner: &str,
        method_name: &str,
        params: &mut Params,
        return_types: &mut Vec<String>,
    ) {
        let Some(info) = self
            .interface_sigs
            .get(owner)
            .and_then(|methods| methods.get(method_name))
        else {
            return;
        };
        for (idx, param) in params.list.iter_mut().enumerate() {
            if !is_concrete_type_name(&param.type_name)
                && let Some(iface_param_ty) = info.param_types.get(idx)
                && is_concrete_type_name(iface_param_ty)
            {
                param.type_name.clone_from(iface_param_ty);
            }
        }
        let needs_return = return_types.is_empty()
            || return_types
                .first()
                .is_some_and(|ret| !is_concrete_type_name(ret));
        if needs_return && is_concrete_type_name(&info.return_type) {
            return_types.clear();
            return_types.push(info.return_type.clone());
        }
    }

    /// Widens `params`'s optional/variadic arity from any preceding `function_signature`
    /// overloads of `name`.
    fn apply_overload_arity(&self, name: &str, params: &mut Params) {
        let Some((min_required, any_variadic)) = self.overload_arities.get(name) else {
            return;
        };
        params.is_variadic = params.is_variadic || *any_variadic;
        let rest_count = usize::from(params.is_variadic);
        let non_rest = params.list.len().saturating_sub(rest_count);
        let widened = u32::try_from(non_rest.saturating_sub(*min_required)).unwrap_or(u32::MAX);
        if widened > params.optional {
            params.optional = widened;
        }
    }

    /// Whether the function, arrow or method `func` is declared `async`.
    fn is_async(&self, func: AstNode<'_>) -> bool {
        let fs = self.fs;
        let Some(params) = func
            .child_by_field_id(fs.parameters)
            .or_else(|| func.child_by_field_id(fs.parameter))
        else {
            return false;
        };
        self.source
            .get(func.start_byte()..params.start_byte())
            .unwrap_or("")
            .split(|ch: char| !(ch.is_alphanumeric() || ch == '_'))
            .any(|word| word == "async")
    }

    /// Lowers a callable's return type annotation, substituting `this` with the enclosing class.
    fn callable_return_type(&self, ret: AstNode<'_>, class: Option<&ClassCtx>) -> String {
        let text = self.type_text(ret);
        if text == "this"
            && let Some(ctx) = class
        {
            ctx.name.clone()
        } else {
            text
        }
    }

    /// Lowers a `formal_parameters` list (or a lone arrow-function parameter).
    fn params(&self, func: AstNode<'_>) -> Params {
        let ks = self.ks;
        let fs = self.fs;
        let mut out = Params::default();
        let (single_opt, list_opt) = two_fields(func, fs.parameter, fs.parameters);
        if let Some(single) = single_opt {
            out.list.push(Param::new(
                Some(self.text(single).to_owned()),
                String::new(),
            ));
            return out;
        }
        let Some(list) = list_opt else {
            return out;
        };
        for_each_named_child(list, |child| {
            let ck = child.kind_id();
            if ck != ks.required_parameter && ck != ks.optional_parameter {
                return;
            }
            let (Some(pattern), ty_opt, val_opt) =
                three_fields(child, fs.pattern, fs.type_, fs.value)
            else {
                return;
            };
            let is_optional = ck == ks.optional_parameter
                || val_opt.is_some()
                || ty_opt.is_some_and(|ty_node| {
                    type_includes_undefined_or_void(ty_node, ks, self.source)
                });
            let pk = pattern.kind_id();
            if pk == ks.this_kw {
                if let Some(ty_node) = ty_opt {
                    let ty_text = self.type_text(ty_node);
                    if !ty_text.is_empty() {
                        out.this_type = Some(ty_text);
                    }
                }
                return;
            }
            let (name, is_rest) = if pk == ks.identifier {
                (Some(self.text(pattern).to_owned()), false)
            } else if pk == ks.rest_pattern {
                (
                    pattern
                        .named_child(0)
                        .filter(|id| id.kind_id() == ks.identifier)
                        .map(|id| self.text(id).to_owned()),
                    true,
                )
            } else {
                collect_pattern_names(pattern, self.source, ks, fs, &mut out.destructured);
                (None, false)
            };
            let ty = ty_opt.map_or_else(String::new, |ty_node| self.type_text(ty_node));
            out.is_variadic = is_rest;
            if is_rest {
                // A rest parameter is not counted as optional.
            } else if is_optional {
                out.optional = out.optional.saturating_add(1);
            } else {
                out.optional = 0;
            }
            if let Some(param_name) = name.as_deref()
                && !ty.is_empty()
                && (any_named_child(child, |node| node.kind_id() == ks.accessibility_modifier)
                    || self.text(child).trim_start().starts_with("readonly "))
            {
                out.properties.push(Field::new(
                    Some(param_name.to_owned()),
                    ty.clone(),
                    child.span(),
                ));
            }
            out.list.push(Param::new(name, ty));
        });
        out
    }

    /// Binds typed parameters to their types and untyped ones to an opaque function value,
    /// so a call through a parameter (`callback()`) is an indirect call, never a declared
    /// function of the same name. An untyped parameter of an inline callback (`host`: the
    /// call it is an argument of, and its position) is a [`BindingSource::LambdaParam`]: the
    /// callee says what it is passed.
    fn bind_params(
        &mut self,
        params: &Params,
        callable: Option<usize>,
        scope_span: Span,
        decl_span: Span,
        host: Option<(Span, u32)>,
    ) {
        if let Some(this_ty) = params.this_type.as_deref() {
            let resolved_this = callable
                .and_then(|idx| self.hir.callables.get(idx))
                .and_then(|decl_fn| {
                    decl_fn.type_params.iter().find_map(|tp| {
                        let (tp_name, bound) = tp.split_once(':')?;
                        (tp_name.trim() == this_ty).then(|| bound.trim().to_owned())
                    })
                })
                .unwrap_or_else(|| this_ty.to_owned());
            self.hir.bindings.push(Binding::new(
                "this".to_owned(),
                BindingSource::ExplicitType {
                    type_name: resolved_this,
                },
                callable,
                scope_span,
                decl_span,
            ));
        }
        for (position, param) in params.list.iter().enumerate() {
            let Some(name) = param.name.as_deref() else {
                continue;
            };
            let source = if param.type_name.is_empty() {
                match (host, u32::try_from(position)) {
                    (Some((call, arg_index)), Ok(param_index)) => BindingSource::LambdaParam {
                        call: Some(call),
                        arg_index,
                        param_index,
                        declared: None,
                    },
                    (Some(_) | None, _) => BindingSource::FunctionValue {
                        target: "<closure>".to_owned(),
                    },
                }
            } else {
                BindingSource::ExplicitType {
                    type_name: param.type_name.clone(),
                }
            };
            self.hir.bindings.push(Binding::new(
                name.to_owned(),
                source,
                callable,
                scope_span,
                decl_span,
            ));
            if callable.is_some()
                && let Some(frame) = self.local_names.last_mut()
            {
                let _: bool = frame.insert(name.to_owned());
            }
        }
        for name in &params.destructured {
            self.hir.bindings.push(opaque_binding(
                name.clone(),
                callable,
                scope_span,
                decl_span,
            ));
            if callable.is_some()
                && let Some(frame) = self.local_names.last_mut()
            {
                let _: bool = frame.insert(name.clone());
            }
        }
    }

    /// Lowers an interface declaration (or an object-type alias) with fields and methods.
    fn interface(&mut self, node: AstNode<'_>) {
        let ks = self.ks;
        let fs = self.fs;
        let (Some(name_node), body) = two_fields(node, fs.name, fs.body) else {
            return;
        };
        let mut fields = Vec::new();
        let type_params = self.type_param_names(node);
        for_each_named_child(node, |clause| {
            if clause.kind_id() != ks.extends_type_clause {
                return;
            }
            for_each_named_child(clause, |ty| {
                let primary = self.type_text(ty);
                self.ref_fields("", ty, &primary, &type_params, &mut fields);
                fields.push(Field::new(None, primary, ty.span()));
            });
        });
        let iface = self.text(name_node).to_owned();
        let decl = self.object_type(iface.clone(), node, body, fields);
        self.hir.types.push(decl);
        if !self.in_global_augmentation
            && let Some(body_node) = body
        {
            self.interface_methods(&iface, body_node);
        }
    }

    /// Emits the interface method declarations ([`Self::interface_methods`]) once the file is
    /// lowered, except where the file also defines a method of that owner and name (an
    /// interface merged with a same-named object of methods: `interface Schema { check(): this }`
    /// beside `const Schema = make<Schema>({ check() {..} })`), whose definition stands for it.
    fn finish_interface_methods(&mut self) {
        for decl in mem::take(&mut self.iface_methods) {
            let defined = self.hir.callables.iter().any(|callable| {
                callable.name == decl.name && callable.owner_type == decl.owner_type
            });
            if !defined {
                self.hir.callables.push(decl);
            }
        }
    }

    /// Records each method an interface declares (`find(id: string): Repo;`) as a bodyless
    /// declaration callable of the interface: calls through the interface bind to it, and it
    /// dispatches to the implementations. Overloads and merged declarations share one.
    fn interface_methods(&mut self, iface: &str, body: AstNode<'_>) {
        let ks = self.ks;
        let fs = self.fs;
        for_each_named_child(body, |member| {
            if member.kind_id() != ks.method_signature {
                return;
            }
            let (Some(name_node), ret_opt) = two_fields(member, fs.name, fs.return_type) else {
                return;
            };
            let nk = name_node.kind_id();
            if nk != ks.property_identifier && nk != ks.private_property_identifier {
                return;
            }
            let name = self.text(name_node).to_owned();
            let exists = self.iface_methods.iter().any(|callable| {
                callable.name == name && callable.owner_type.as_deref() == Some(iface)
            });
            if exists {
                return;
            }
            let params = self.params(member);
            let returns = ret_opt
                .map(|ret| {
                    // `m(): this` returns the implementing value: the interface, here.
                    let text = self.type_text(ret);
                    if text == "this" {
                        iface.to_owned()
                    } else {
                        text
                    }
                })
                .into_iter()
                .collect();
            self.iface_methods.push(
                Callable::new(
                    name,
                    CallableKind::Method,
                    Some(iface.to_owned()),
                    self.type_params(member),
                    params.list,
                    returns,
                    member.span(),
                )
                .with_arity(params.is_variadic, params.optional)
                .with_visibility(Visibility::Public)
                .with_body(false),
            );
        });
    }

    /// Builds an interface [`TypeDecl`] from an object type body.
    fn object_type(
        &mut self,
        name: String,
        node: AstNode<'_>,
        body: Option<AstNode<'_>>,
        mut fields: Vec<Field>,
    ) -> TypeDecl {
        let ks = self.ks;
        let fs = self.fs;
        let mut methods = Vec::new();
        let mut sigs = Vec::new();
        let type_params = self.type_param_names(node);
        let bounds = self.type_param_bounds(node);
        if let Some(body_node) = body {
            for_each_named_child(body_node, |member| {
                let mk = member.kind_id();
                if mk == ks.index_signature {
                    self.ref_fields("", member, "", &type_params, &mut fields);
                    return;
                }
                if mk == ks.property_signature {
                    let (Some(name_node), ty_node) = two_fields(member, fs.name, fs.type_) else {
                        return;
                    };
                    let member_name = self.text(name_node).to_owned();
                    let ty = if let Some(inline_obj) =
                        ty_node.and_then(|ann| self.unwrap_inline_object_type(ann))
                    {
                        let synth_name = format!("{name}.{member_name}");
                        let synth_decl = self.object_type(
                            synth_name.clone(),
                            inline_obj,
                            Some(inline_obj),
                            Vec::new(),
                        );
                        self.hir.types.push(synth_decl);
                        synth_name
                    } else {
                        let raw_ty = ty_node.map_or_else(String::new, |ann| self.type_text(ann));
                        substitute_bound(&raw_ty, &bounds)
                    };
                    fields.push(Field::new(
                        Some(member_name.clone()),
                        ty.clone(),
                        member.span(),
                    ));
                    if let Some(type_node) = ty_node {
                        self.ref_fields(&member_name, type_node, &ty, &type_params, &mut fields);
                    }
                } else if mk == ks.method_signature {
                    let (Some(name_node), ret_opt) = two_fields(member, fs.name, fs.return_type)
                    else {
                        return;
                    };
                    let member_name = self.text(name_node).to_owned();
                    let params = self.params(member);
                    let returns = ret_opt.map(|ret| self.type_text(ret)).into_iter().collect();
                    let param_types = params
                        .list
                        .into_iter()
                        .map(|param| param.type_name)
                        .collect();
                    if !methods.contains(&member_name) {
                        methods.push(member_name.clone());
                    }
                    sigs.push(MethodSig::new(member_name, param_types).with_return_types(returns));
                } else {
                    // Other object type member.
                }
            });
        }
        TypeDecl::new(
            name,
            TypeKind::Interface,
            self.type_params(node),
            fields,
            methods,
            None,
            node.span(),
        )
        .with_method_sigs(sigs)
    }

    /// Lowers `type X = ...`; an object type literal is an interface unless it is a pure
    /// index-signature map (`{ [k: string]: V }`), which lowers as a `map[string]V` alias.
    fn type_alias(&mut self, node: AstNode<'_>) {
        let ks = self.ks;
        let fs = self.fs;
        let (Some(name_node), value) = two_fields(node, fs.name, fs.value) else {
            return;
        };
        let name = self.text(name_node).to_owned();
        if let Some(object) = value.filter(|val| val.kind_id() == ks.object_type) {
            if let Some(val_ty) = self.pure_index_signature_value(object) {
                let target = format!("map[string]{val_ty}");
                let mut fields = Vec::new();
                let type_params = self.type_param_names(node);
                self.ref_fields("", object, &target, &type_params, &mut fields);
                self.hir.types.push(TypeDecl::new(
                    name,
                    TypeKind::Alias,
                    self.type_params(node),
                    fields,
                    Vec::new(),
                    Some(target),
                    node.span(),
                ));
                return;
            }
            let decl = self.object_type(name, node, Some(object), Vec::new());
            self.hir.types.push(decl);
            return;
        }
        if let Some(val) = value
            && val.kind_id() == ks.intersection_type
        {
            let mut members = Vec::new();
            collect_intersection(val, ks, &mut members);
            let obj_members: Vec<AstNode<'_>> = members
                .iter()
                .copied()
                .filter(|member| member.kind_id() == ks.object_type)
                .collect();
            if !obj_members.is_empty() {
                let type_params = self.type_param_names(node);
                let mut fields = Vec::new();
                for member in &members {
                    if member.kind_id() == ks.object_type {
                        continue;
                    }
                    let primary = self.type_text(*member);
                    self.ref_fields("", *member, &primary, &type_params, &mut fields);
                    if !primary.is_empty() {
                        fields.push(Field::new(None, primary, member.span()));
                    }
                }
                let mut decl =
                    self.object_type(name.clone(), node, obj_members.first().copied(), fields);
                for extra_obj in obj_members.iter().skip(1) {
                    let extra = self.object_type(name.clone(), node, Some(*extra_obj), Vec::new());
                    decl.fields.extend(extra.fields);
                    for method in extra.methods {
                        if !decl.methods.contains(&method) {
                            decl.methods.push(method);
                        }
                    }
                    decl.method_sigs.extend(extra.method_sigs);
                }
                self.hir.types.push(decl);
                return;
            }
        }
        let target = value.map(|val| {
            self.homogeneous_tuple_elem(val)
                .map_or_else(|| self.type_text(val), |elem| format!("[]{elem}"))
        });
        let mut fields = Vec::new();
        if let Some(val) = value {
            let type_params = self.type_param_names(node);
            let primary = target.as_deref().unwrap_or_default();
            self.ref_fields("", val, primary, &type_params, &mut fields);
        }
        self.hir.types.push(TypeDecl::new(
            name,
            TypeKind::Alias,
            self.type_params(node),
            fields,
            Vec::new(),
            target,
            node.span(),
        ));
    }

    /// Names of the type parameters `node` declares (`T`, `K` in `<T, K extends keyof T>`).
    fn type_param_names(&self, node: AstNode<'_>) -> Vec<String> {
        let ks = self.ks;
        let fs = self.fs;
        let mut names = Vec::new();
        if let Some(list) = node.child_by_field_id(fs.type_parameters) {
            for_each_named_child(list, |child| {
                if child.kind_id() == ks.type_parameter
                    && let Some(name) = child.child_by_field_id(fs.name)
                {
                    names.push(self.text(name).to_owned());
                }
            });
        }
        names
    }

    /// Adds a named field `{prefix}[{Ref}]` per type `ty` names structurally beyond what
    /// `primary` (its lowered spelling) already resolves to: union and intersection members,
    /// array elements, generic and tuple arguments, `keyof`, indexed, mapped, and conditional
    /// types (`a: A | B[]` depends on `A` and `B`). The bracketed name never matches a property.
    /// Function types, `typeof`, and type parameters name no structural type.
    fn ref_fields(
        &self,
        prefix: &str,
        ty: AstNode<'_>,
        primary: &str,
        type_params: &[String],
        fields: &mut Vec<Field>,
    ) {
        let mut skip: Vec<String> = type_params.to_vec();
        let mut refs = Vec::new();
        self.collect_type_refs(ty, &mut skip, &mut refs);
        let head = primary.split('<').next().unwrap_or_default().trim();
        let mut seen = BTreeSet::new();
        for (name, span) in refs {
            if name == primary || name == head || !seen.insert(name.clone()) {
                continue;
            }
            fields.push(Field::new(Some(format!("{prefix}[{name}]")), name, span));
        }
    }

    /// Collects the type names referenced in structural positions of the type `node`.
    fn collect_type_refs(
        &self,
        node: AstNode<'_>,
        skip: &mut Vec<String>,
        out: &mut Vec<(String, Span)>,
    ) {
        let ks = self.ks;
        let fs = self.fs;
        let nk = node.kind_id();
        if nk == ks.type_identifier || nk == ks.nested_type_identifier {
            let text = self.text(node).trim();
            // `client.ClientHeaderValue` names the member of this file's `namespace client`,
            // which lowers under its simple name.
            let name = text
                .split_once('.')
                .filter(|(namespace, member)| {
                    self.namespace_members
                        .get(*namespace)
                        .is_some_and(|members| members.contains(*member))
                })
                .map_or(text, |(_, member)| member);
            if !skip.iter().any(|param| param == name) {
                out.push((name.to_owned(), node.span()));
            }
        } else if nk == ks.function_type
            || nk == ks.constructor_type
            || nk == ks.type_query
            || nk == ks.infer_type
            || nk == ks.type_predicate
            || nk == ks.method_signature
            || nk == ks.call_signature
            || nk == ks.construct_signature
            || nk == ks.literal_type
            || nk == ks.template_literal_type
            || nk == ks.predefined_type
        {
            // Non-structural or primitive type node.
        } else if nk == ks.conditional_type {
            // `S extends { getState: () => infer T } ? T : never`: `infer T` binds `T` in the
            // consequence branch only.
            let (left_opt, right_opt, consequence_opt) =
                three_fields(node, fs.left, fs.right, fs.consequence);
            if let Some(left) = left_opt {
                self.collect_type_refs(left, skip, out);
            }
            let base_len = skip.len();
            if let Some(right) = right_opt {
                self.collect_type_refs(right, skip, out);
                collect_infer_names(right, self.source, ks, skip);
            }
            if let Some(consequence) = consequence_opt {
                self.collect_type_refs(consequence, skip, out);
            }
            skip.truncate(base_len);
            if let Some(alternative) = node.child_by_field_id(fs.alternative) {
                self.collect_type_refs(alternative, skip, out);
            }
        } else if nk == ks.indexed_access_type || nk == ks.lookup_type {
            // `Options['retry']` depends on `Options`, not on the key.
            if let Some(object) = node.named_child(0) {
                self.collect_type_refs(object, skip, out);
            }
        } else if nk == ks.index_signature || nk == ks.property_signature {
            // `[K in keyof T]: V` depends on `T` and binds `K` for `V`; `[key: string]: V`
            // depends on `V` only.
            let mut mapped = None;
            for_each_named_child(node, |child| {
                if mapped.is_none() && child.kind_id() == ks.mapped_type_clause {
                    mapped = Some(child);
                }
            });
            let bound = mapped.and_then(|clause| {
                let (name_opt, domain_opt) = two_fields(clause, fs.name, fs.type_);
                if let Some(domain) = domain_opt {
                    self.collect_type_refs(domain, skip, out);
                } else {
                    for_each_named_child(clause, |child| {
                        if name_opt.is_none_or(|name_node| !name_node.same_range(child)) {
                            self.collect_type_refs(child, skip, out);
                        }
                    });
                }
                name_opt.map(|name| self.text(name).to_owned())
            });
            let pushed = bound.is_some();
            skip.extend(bound);
            if let Some(value) = node.child_by_field_id(fs.type_) {
                self.collect_type_refs(value, skip, out);
            }
            if pushed {
                drop(skip.pop());
            }
        } else {
            for_each_named_child(node, |child| self.collect_type_refs(child, skip, out));
        }
    }

    /// Lowers an `enum` declaration.
    fn enum_decl(&mut self, node: AstNode<'_>) {
        let Some(name_node) = node.child_by_field_id(self.fs.name) else {
            return;
        };
        self.hir.types.push(TypeDecl::new(
            self.text(name_node).to_owned(),
            TypeKind::Enum,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            None,
            node.span(),
        ));
    }

    /// Generic `<T, U extends Bound>` parameters (`"T"`, `"U: Bound"`).
    fn type_params(&self, node: AstNode<'_>) -> Vec<String> {
        let ks = self.ks;
        let fs = self.fs;
        let mut out = Vec::new();
        if let Some(list) = node.child_by_field_id(fs.type_parameters) {
            for_each_named_child(list, |child| {
                if child.kind_id() == ks.type_parameter
                    && let (Some(name_node), constraint_opt) =
                        two_fields(child, fs.name, fs.constraint)
                {
                    let name = self.text(name_node);
                    out.push(constraint_opt.map_or_else(
                        || name.to_owned(),
                        |bound| format!("{name}: {}", self.type_text(bound)),
                    ));
                }
            });
        }
        out
    }

    /// Maps each constrained type parameter of `node` (`T extends Upper`) to its concrete
    /// upper bound, excluding top/bottom/object constraints.
    fn type_param_bounds(&self, node: AstNode<'_>) -> BTreeMap<String, String> {
        let ks = self.ks;
        let fs = self.fs;
        let mut bounds = BTreeMap::new();
        if let Some(list) = node.child_by_field_id(fs.type_parameters) {
            for_each_named_child(list, |child| {
                if child.kind_id() != ks.type_parameter {
                    return;
                }
                let (Some(name_node), Some(constraint)) = two_fields(child, fs.name, fs.constraint)
                else {
                    return;
                };
                let bound = self.type_text(constraint);
                if is_concrete_type_name(&bound) && bound != "object" {
                    drop(bounds.insert(self.text(name_node).to_owned(), bound));
                }
            });
        }
        bounds
    }

    /// Unwraps `type_annotation`, `parenthesized_type`, `readonly_type`, and nullable unions
    /// (`{ ... } | undefined`) to an inline `object_type` containing at least one named member.
    fn unwrap_inline_object_type<'tree>(&self, node: AstNode<'tree>) -> Option<AstNode<'tree>> {
        let ks = self.ks;
        let nk = node.kind_id();
        if nk == ks.type_annotation || nk == ks.parenthesized_type || nk == ks.readonly_type {
            self.unwrap_inline_object_type(node.named_child(0)?)
        } else if nk == ks.union_type {
            let mut members = Vec::new();
            collect_union(node, ks, &mut members);
            let kept: Vec<AstNode<'_>> = members
                .into_iter()
                .filter(|member| {
                    !matches!(self.text(*member).trim(), "null" | "undefined" | "void")
                })
                .collect();
            match kept.as_slice() {
                [only] => self.unwrap_inline_object_type(*only),
                _ => None,
            }
        } else if nk == ks.object_type {
            let has_member = any_named_child(node, |child| {
                let ck = child.kind_id();
                ck == ks.property_signature || ck == ks.method_signature
            });
            has_member.then_some(node)
        } else {
            None
        }
    }

    /// For a pure index-signature or mapped object type (`{ [k: string]: V }` or
    /// `{ [K in keyof E]: V }` with no named members), returns `Some(V)` (falling back to
    /// `"unknown"` for mapped types whose value depends on `K` or indexed accesses).
    fn pure_index_signature_value(&self, object: AstNode<'_>) -> Option<String> {
        let ks = self.ks;
        let mut index_sig = None;
        let mut invalid = false;
        for_each_named_child(object, |child| {
            if invalid {
                return;
            }
            let ck = child.kind_id();
            if ck == ks.comment {
                // Ignore comments.
            } else if (ck == ks.index_signature
                || (ck == ks.property_signature
                    && any_named_child(child, |sub| sub.kind_id() == ks.mapped_type_clause)))
                && index_sig.is_none()
            {
                index_sig = Some(child);
            } else {
                invalid = true;
            }
        });
        if invalid {
            return None;
        }
        let sig = index_sig?;
        let mut mapped_clause = None;
        for_each_named_child(sig, |child| {
            if mapped_clause.is_none() && child.kind_id() == ks.mapped_type_clause {
                mapped_clause = Some(child);
            }
        });
        let val_ty = self.type_text(sig.child_by_field_id(self.fs.type_)?);
        if let Some(clause) = mapped_clause {
            let mut bound_vars = Vec::new();
            if let Some(name_node) = clause.child_by_field_id(self.fs.name) {
                bound_vars.push(self.text(name_node).to_owned());
            }
            let cleaned = strip_bound_var_in_generics(&val_ty, &bound_vars);
            return Some(if is_concrete_type_name(&cleaned) {
                cleaned
            } else {
                "unknown".to_owned()
            });
        }
        is_concrete_type_name(&val_ty).then_some(val_ty)
    }

    /// If `node` (possibly wrapped in `Readonly<...>` / parens) is a homogeneous tuple type
    /// (`[T, ...T[]]` or `[T, T]`), returns the common concrete element type `T`.
    fn homogeneous_tuple_elem(&self, node: AstNode<'_>) -> Option<String> {
        let ks = self.ks;
        let fs = self.fs;
        let nk = node.kind_id();
        if nk == ks.parenthesized_type || nk == ks.readonly_type {
            self.homogeneous_tuple_elem(node.named_child(0)?)
        } else if nk == ks.generic_type {
            let (name_opt, list_opt) = two_fields(node, fs.name, fs.type_arguments);
            let name = name_opt.map_or("", |ident| self.text(ident));
            let mut args = Vec::new();
            if let Some(list) = list_opt {
                for_each_named_child(list, |arg| args.push(arg));
            }
            match (name, args.as_slice()) {
                ("Readonly" | "Partial" | "Required" | "NonNullable", [only]) => {
                    self.homogeneous_tuple_elem(*only)
                }
                _ => None,
            }
        } else if nk == ks.tuple_type {
            let mut unified: Option<String> = None;
            let mut valid = true;
            for_each_named_child(node, |item| {
                if !valid {
                    return;
                }
                let Some(elem) = self.tuple_item_elem_type(item) else {
                    valid = false;
                    return;
                };
                if !is_concrete_type_name(&elem) {
                    valid = false;
                    return;
                }
                if let Some(prev) = unified.as_deref() {
                    if prev != elem {
                        valid = false;
                    }
                } else {
                    unified = Some(elem);
                }
            });
            valid.then_some(unified).flatten()
        } else {
            None
        }
    }

    /// Extracts the element type of one `tuple_type` member (`T`, `...T[]`, `T?`).
    fn tuple_item_elem_type(&self, item: AstNode<'_>) -> Option<String> {
        let ks = self.ks;
        let ik = item.kind_id();
        if ik == ks.rest_type {
            let inner = item.named_child(0)?;
            if inner.kind_id() == ks.array_type {
                inner.named_child(0).map(|elem| self.type_text(elem))
            } else {
                Some(self.type_text(inner))
            }
        } else if ik == ks.optional_type {
            item.named_child(0).map(|inner| self.type_text(inner))
        } else {
            Some(self.type_text(item))
        }
    }

    /// Normalizes a type node into the spelling the core resolves: `T | undefined` and
    /// `Readonly<T>` are `T`, `T[]` is `Array<T>` (a stdlib receiver, never `T` itself),
    /// `(x: A) => B` is `func(x: A) B`, and indexed or conditional types are unknown.
    fn type_text(&self, node: AstNode<'_>) -> String {
        let ks = self.ks;
        let fs = self.fs;
        let nk = node.kind_id();
        if nk == ks.type_annotation
            || nk == ks.constraint
            || nk == ks.parenthesized_type
            || nk == ks.readonly_type
            || nk == ks.asserts_annotation
        {
            node.named_child(0)
                .map_or_else(String::new, |inner| self.type_text(inner))
        } else if nk == ks.union_type {
            let mut members = Vec::new();
            collect_union(node, ks, &mut members);
            let kept: Vec<AstNode<'_>> = members
                .into_iter()
                .filter(|member| {
                    !matches!(self.text(*member).trim(), "null" | "undefined" | "void")
                })
                .collect();
            if let [only] = kept.as_slice() {
                self.type_text(*only)
            } else {
                let non_prim: Vec<AstNode<'_>> = kept
                    .into_iter()
                    .filter(|member| {
                        !matches!(
                            self.text(*member).trim(),
                            "string" | "number" | "boolean" | "symbol" | "bigint" | "never"
                        )
                    })
                    .collect();
                if let [only] = non_prim.as_slice() {
                    self.type_text(*only)
                } else {
                    self.text(node).trim().to_owned()
                }
            }
        } else if nk == ks.array_type {
            node.named_child(0).map_or_else(String::new, |elem| {
                let elem_ty = self.type_text(elem);
                if elem_ty.is_empty() {
                    "Array<unknown>".to_owned()
                } else {
                    format!("Array<{elem_ty}>")
                }
            })
        } else if nk == ks.generic_type {
            self.generic_type_text(node)
        } else if nk == ks.indexed_access_type || nk == ks.conditional_type || nk == ks.lookup_type
        {
            // `Options['retry']` / `A extends B ? C : D` would otherwise be read as `Options` / `D`.
            String::new()
        } else if nk == ks.function_type {
            let (params_opt, ret_opt) = two_fields(node, fs.parameters, fs.return_type);
            let params = params_opt.map_or("()", |list| self.text(list));
            let ret = ret_opt.map_or_else(String::new, |ret| self.type_text(ret));
            format!("func{params} {ret}").trim_end().to_owned()
        } else {
            self.text(node).trim().to_owned()
        }
    }

    /// Normalizes `Readonly<T>` / `Partial<T>` to `T`, `ReadonlyArray<T>` to `Array<T>`, and
    /// generic type arguments recursively (`Box<Todo[]>` to `Box<Array<Todo>>`, `Set<Events[K]>`
    /// to `Set`).
    fn generic_type_text(&self, node: AstNode<'_>) -> String {
        let fs = self.fs;
        let (name_opt, list_opt) = two_fields(node, fs.name, fs.type_arguments);
        let name = name_opt.map_or("", |ident| self.text(ident)).trim();
        if name == "ReturnType"
            && let Some(list) = list_opt
            && list.named_child_count() == 1
            && let Some(only) = list.named_child(0)
            && let Some(fn_name) = self.type_query_fn_name(only)
            && let Some(ret_ty) = self.fn_return_types.get(fn_name)
        {
            return ret_ty.clone();
        }
        if matches!(
            name,
            "Readonly" | "Partial" | "Required" | "NonNullable" | "Array" | "ReadonlyArray"
        ) && let Some(list) = list_opt
            && list.named_child_count() == 1
            && let Some(only) = list.named_child(0)
        {
            let inner = self.type_text(only);
            return match name {
                "Array" | "ReadonlyArray" => {
                    if inner.is_empty() {
                        "Array".to_owned()
                    } else {
                        format!("Array<{inner}>")
                    }
                }
                _ => inner,
            };
        }
        if !name.is_empty()
            && let Some(list) = list_opt
        {
            let mut args = Vec::with_capacity(list.named_child_count());
            for_each_named_child(list, |arg| {
                if arg.kind_id() != self.ks.comment {
                    args.push(self.type_text(arg));
                }
            });
            if !args.is_empty() {
                if args.iter().all(String::is_empty) {
                    return name.to_owned();
                }
                let formatted: Vec<&str> = args
                    .iter()
                    .map(|arg| {
                        if arg.is_empty() {
                            "unknown"
                        } else {
                            arg.as_str()
                        }
                    })
                    .collect();
                return format!("{name}<{}>", formatted.join(", "));
            }
        }
        self.text(node).trim().to_owned()
    }

    /// Extracts the target function name from a `typeof fn` or `typeof fn<T>` type argument.
    fn type_query_fn_name(&self, node: AstNode<'_>) -> Option<&'src str> {
        let ks = self.ks;
        let inner = unwrap_type_node(node, ks)?;
        let ik = inner.kind_id();
        let tq = if ik == ks.type_query {
            inner
        } else if ik == ks.generic_type
            && let Some(base) = inner.child_by_field_id(self.fs.name)
            && base.kind_id() == ks.type_query
        {
            base
        } else {
            return None;
        };
        let child = tq.named_child(0)?;
        let ck = child.kind_id();
        if ck == ks.identifier {
            Some(self.text(child))
        } else if ck == ks.generic_type
            && let Some(name) = child.child_by_field_id(self.fs.name)
        {
            Some(self.text(name))
        } else {
            let text = self.text(tq).trim();
            let rest = text.strip_prefix("typeof")?.trim();
            let head = rest.split('<').next().unwrap_or(rest).trim();
            (!head.is_empty() && !head.contains('.') && is_dotted_name(head)).then_some(head)
        }
    }

    /// The type a `new X(...)`, `expr as Type`, or `<Type>expr` expression produces.
    fn new_type(&self, value: AstNode<'_>) -> Option<String> {
        let ks = self.ks;
        let vk = value.kind_id();
        if vk == ks.new_expression {
            let ctor = value.child_by_field_id(self.fs.constructor)?;
            let base = self.text(ctor);
            Some(value.child_by_field_id(self.fs.type_arguments).map_or_else(
                || base.to_owned(),
                |targs| {
                    let mut args = Vec::with_capacity(targs.named_child_count());
                    for_each_named_child(targs, |arg| {
                        if arg.kind_id() != ks.comment {
                            args.push(self.type_text(arg));
                        }
                    });
                    if args.is_empty() {
                        format!("{base}{}", self.text(targs).trim())
                    } else {
                        format!("{base}<{}>", args.join(", "))
                    }
                },
            ))
        } else if vk == ks.as_expression {
            value
                .named_child(1)
                .map(|ty| self.type_text(ty))
                .filter(|ty| ty != "const")
        } else if ks.type_assertion != 0 && vk == ks.type_assertion {
            let first = value.named_child(0)?;
            let ty_node = if first.kind_id() == ks.type_arguments {
                first.named_child(0)?
            } else {
                first
            };
            let ty = self.type_text(ty_node);
            (ty != "const").then_some(ty)
        } else {
            None
        }
    }

    /// Lowers a type annotation or type expression, synthesizing `TypeDecl` nodes for inline
    /// object types `{ a: T; ... }` directly, inside `Array<{ ... }>` / `{ ... }[]`, or inside
    /// generic type arguments like `Map<K, { a: T; ... }>`.
    fn lower_type_with_inline_objects(&mut self, node: AstNode<'_>) -> String {
        let ks = self.ks;
        let fs = self.fs;
        let nk = node.kind_id();
        if nk == ks.type_annotation {
            return node.named_child(0).map_or_else(String::new, |inner| {
                self.lower_type_with_inline_objects(inner)
            });
        }
        if let Some(inline_obj) = self.unwrap_inline_object_type(node) {
            let synth_name = format!("__obj_{}", inline_obj.start_byte());
            let synth_decl =
                self.object_type(synth_name.clone(), inline_obj, Some(inline_obj), Vec::new());
            self.hir.types.push(synth_decl);
            return synth_name;
        }
        if nk == ks.array_type {
            if let Some(elem) = node.named_child(0) {
                return format!("Array<{}>", self.lower_type_with_inline_objects(elem));
            }
            return self.type_text(node);
        }
        if nk == ks.tuple_type {
            if let Some(elem) = self.homogeneous_tuple_elem(node) {
                return format!("Array<{elem}>");
            }
            let synth_name = format!("__tuple_{}", node.start_byte());
            let mut fields = Vec::new();
            let mut idx = 0_usize;
            for_each_named_child(node, |item| {
                let ik = item.kind_id();
                let ty_node = if (ik == ks.required_parameter || ik == ks.optional_parameter)
                    && let Some(ty) = item.child_by_field_id(fs.type_)
                {
                    ty
                } else {
                    item
                };
                let item_ty = self.lower_type_with_inline_objects(ty_node);
                fields.push(Field::new(Some(idx.to_string()), item_ty, item.span()));
                idx = idx.saturating_add(1);
            });
            if !fields.is_empty() {
                self.hir.types.push(TypeDecl::new(
                    synth_name.clone(),
                    TypeKind::Struct,
                    Vec::new(),
                    fields,
                    Vec::new(),
                    None,
                    node.span(),
                ));
                return synth_name;
            }
            return self.type_text(node);
        }
        if nk == ks.readonly_type {
            if let Some(inner) = node.named_child(0) {
                return self.lower_type_with_inline_objects(inner);
            }
            return self.type_text(node);
        }
        if nk == ks.generic_type {
            let (name_opt, list_opt) = two_fields(node, fs.name, fs.type_arguments);
            if let (Some(name_node), Some(list)) = (name_opt, list_opt) {
                let name = self.text(name_node);
                let mut args = Vec::with_capacity(list.named_child_count());
                for_each_named_child(list, |arg| {
                    args.push(self.lower_type_with_inline_objects(arg));
                });
                if matches!(name, "Readonly" | "Partial" | "Required" | "NonNullable")
                    && args.len() == 1
                {
                    return args.remove(0);
                }
                if matches!(name, "Array" | "ReadonlyArray") && args.len() == 1 {
                    return format!("Array<{}>", args.remove(0));
                }
                if name == "WeakMap"
                    && let [key_arg, val_arg] = args.as_slice()
                {
                    return format!("Map<{key_arg}, {val_arg}>");
                }
                if name == "WeakSet" && args.len() == 1 {
                    return format!("Set<{}>", args.remove(0));
                }
                return format!("{name}<{}>", args.join(", "));
            }
        }
        self.type_text(node)
    }

    /// Like [`Self::new_type`], but also synthesizes `TypeDecl` nodes for inline object types
    /// inside generic type arguments (`new Map<K, { a: Foo }>()`) and infers a single type
    /// argument from a 0-param factory callback (`new Wrapper(() => new Foo())` -> `Wrapper<Foo>`).
    fn lower_new_type_with_inline_objects(&mut self, value: AstNode<'_>) -> Option<String> {
        let ks = self.ks;
        let fs = self.fs;
        if value.kind_id() == ks.new_expression {
            let ctor = value.child_by_field_id(fs.constructor)?;
            let base = self.text(ctor);
            if let Some(targs) = value.child_by_field_id(fs.type_arguments) {
                let mut args = Vec::with_capacity(targs.named_child_count());
                for_each_named_child(targs, |arg| {
                    args.push(self.lower_type_with_inline_objects(arg));
                });
                let norm_base = match base {
                    "WeakMap" => "Map",
                    "WeakSet" => "Set",
                    other => other,
                };
                return Some(format!("{norm_base}<{}>", args.join(", ")));
            }
            // `new Lazy(() => new StatefulPromise(...))` -> `Lazy<StatefulPromise>`.
            if let Some(args_node) = value.child_by_field_id(fs.arguments)
                && args_node.named_child_count() == 1
                && let Some(arg0) = args_node.named_child(0).map(|arg| unwrap_fn(arg, ks))
                && ks.is_function_value(arg0.kind_id())
                && let Some(body) = arg0.child_by_field_id(fs.body)
                && body.kind_id() != ks.statement_block
                && let Some(inner_ty) =
                    self.lower_new_type_with_inline_objects(unwrap_expr(body, ks))
                && is_concrete_type_name(&inner_ty)
            {
                return Some(format!("{base}<{inner_ty}>"));
            }
            return Some(base.to_owned());
        }
        self.new_type(value)
    }

    /// For an untyped class field initialized via a 1-arg wrapper method on `this`
    /// (`field = this.register(new Foo<Bar>())`), infers `Foo<Bar>` when the argument is a
    /// `new` expression.
    fn infer_this_wrapper_new_type(&mut self, value: AstNode<'_>) -> Option<String> {
        let ks = self.ks;
        let fs = self.fs;
        if value.kind_id() != ks.call_expression {
            return None;
        }
        let (func_raw, args_opt) = two_fields(value, fs.function, fs.arguments);
        let func = unwrap_expr(func_raw?, ks);
        if func.kind_id() != ks.member_expression {
            return None;
        }
        let obj = unwrap_expr(func.child_by_field_id(fs.object)?, ks);
        if obj.kind_id() != ks.this_kw {
            return None;
        }
        let args = args_opt?;
        if args.named_child_count() != 1 {
            return None;
        }
        let first_arg = unwrap_expr(args.named_child(0)?, ks);
        if first_arg.kind_id() != ks.new_expression {
            return None;
        }
        self.lower_new_type_with_inline_objects(first_arg)
            .filter(|ty| is_concrete_type_name(ty))
    }

    /// For `obj.method.bind(...)`, returns `"obj.method"` when it is a plain dotted member path.
    fn bound_method_target(&self, node: AstNode<'_>) -> Option<String> {
        let ks = self.ks;
        let fs = self.fs;
        if node.kind_id() != ks.call_expression {
            return None;
        }
        let func = unwrap_expr(node.child_by_field_id(fs.function)?, ks);
        if func.kind_id() != ks.member_expression {
            return None;
        }
        let (obj_raw, prop_opt) = two_fields(func, fs.object, fs.property);
        let prop = prop_opt?;
        if self.text(prop) != "bind" {
            return None;
        }
        let target = unwrap_expr(obj_raw?, ks);
        if target.kind_id() != ks.member_expression {
            return None;
        }
        let text = self.text(target);
        is_dotted_name(text).then(|| text.to_owned())
    }

    /// Looks up an active `member_expr instanceof Type` narrowing covering `span`.
    fn narrowed_member_type(&self, member_text: &str, span: Span) -> Option<String> {
        self.narrowed_members
            .iter()
            .rev()
            .find(|(name, _, scope_span)| {
                name == member_text
                    && scope_span.start_byte <= span.start_byte
                    && span.end_byte <= scope_span.end_byte
            })
            .map(|(_, ty, _)| ty.clone())
    }

    /// Walks a body collecting calls, `new` expressions, property reads, and bindings.
    /// `is_callee` marks the `function` of a call (not a property read).
    fn walk(&mut self, node: AstNode<'_>, scope: Scope<'_>, scope_span: Span, is_callee: bool) {
        if self.ks.is_walk_leaf(node.kind_id()) {
            return;
        }
        let mut cursor = node.walk();
        self.walk_cursor(&mut cursor, scope, scope_span, is_callee);
    }

    /// Lowers the call expression `node` ([`Self::call`]), walks its callee and arguments, and
    /// records the functions it passes as values ([`Self::argument_refs`]).
    fn walk_call(&mut self, node: AstNode<'_>, scope: Scope<'_>, scope_span: Span) {
        let (func, args) = two_fields(node, self.fs.function, self.fs.arguments);
        if let Some(func_node) = func {
            self.call(node, func_node, args, scope);
            self.walk(func_node, scope, scope_span, true);
        }
        if let Some(args_node) = args {
            let ks = self.ks;
            let mut position = 0_u32;
            for_each_named_child(args_node, |arg| {
                if ks.is_function_value(arg.kind_id()) {
                    let _: Option<(Span, u32)> = self
                        .callback_hosts
                        .insert(arg.start_byte(), (node.span(), position));
                }
                if arg.kind_id() != ks.comment {
                    position = position.saturating_add(1);
                }
            });
            self.walk(args_node, scope, scope_span, false);
            if let Some(func_node) = func {
                self.bind_collection_callback_param(func_node, args_node, scope);
            }
        }
        self.argument_refs(args, scope);
    }

    /// Cursor-reusing worker for [`Self::walk`].
    #[expect(
        clippy::too_many_lines,
        reason = "single-pass AST dispatch for calls, assignments, declarations, and scopes"
    )]
    fn walk_cursor(
        &mut self,
        cursor: &mut TreeCursor<'_>,
        mut scope: Scope<'_>,
        scope_span: Span,
        is_callee: bool,
    ) {
        let ks = self.ks;
        let fs = self.fs;
        let node = AstNode::new(cursor.node());
        let kind = node.kind_id();
        if ks.is_walk_leaf(kind) {
            return;
        }
        let next_scope = if kind == ks.statement_block {
            node.span()
        } else {
            scope_span
        };
        if kind == ks.call_expression {
            self.walk_call(node, scope, next_scope);
            return;
        } else if kind == ks.new_expression {
            self.new_expr(node, scope);
            self.argument_refs(node.child_by_field_id(fs.arguments), scope);
        } else if kind == ks.jsx_opening_element || kind == ks.jsx_self_closing_element {
            self.jsx_element(node, scope);
        } else if kind == ks.member_expression && !is_callee {
            self.property_read(node, scope);
        } else if kind == ks.assignment_expression || kind == ks.augmented_assignment_expression {
            let (left_opt, right_opt) = two_fields(node, fs.left, fs.right);
            if let Some(left) = left_opt {
                let lk = left.kind_id();
                if lk == ks.member_expression {
                    // A write, not a read of the property: only the object is evaluated.
                    if let Some(object) = left.child_by_field_id(fs.object) {
                        self.walk(object, scope, next_scope, false);
                    }
                } else if lk == ks.subscript_expression {
                    // `self[slot(k)] = v` evaluates the object and the index.
                    self.walk(left, scope, next_scope, false);
                } else {
                    // Other assignment target.
                }
            }
            if let Some(right) = right_opt {
                if kind == ks.assignment_expression
                    && let Some(left) = left_opt
                {
                    self.bind_prototype_this(left, right, scope, node.span());
                }
                self.walk(right, scope, next_scope, false);
            }
            return;
        } else if kind == ks.lexical_declaration || kind == ks.variable_declaration {
            for_each_named_child(node, |decl| {
                if decl.kind_id() != ks.variable_declarator {
                    return;
                }
                if let Some((short, func)) = self.function_declarator(decl)
                    && let Some(qualified) = self.own_nested_name(&short)
                {
                    let is_arrow = func.kind_id() == ks.arrow_function;
                    let sig_arity =
                        self.declarator_call_sig_arity(decl, decl.child_by_field_id(fs.value));
                    let callable_idx = self.hir.callables.len();
                    self.nested_callable(qualified, func, decl.span(), scope, is_arrow);
                    if let Some((min_req, any_var)) = sig_arity
                        && let Some(entry) = self.hir.callables.get_mut(callable_idx)
                    {
                        widen_callable_arity(entry, min_req, any_var);
                    }
                    return;
                }
                self.declarator(decl, scope, next_scope);
                self.walk(decl, scope, next_scope, false);
            });
            return;
        } else if kind == ks.for_in_statement {
            self.for_of(node, scope.callable);
        } else if kind == ks.if_statement {
            if let (Some(cond), Some(consequence)) = two_fields(node, fs.condition, fs.consequence)
            {
                let mut narrowed = Vec::new();
                self.collect_instanceof(cond, scope, &mut narrowed);
                if !narrowed.is_empty() {
                    let cons_span = consequence.span();
                    for (name, type_name, decl_span) in narrowed {
                        if name.contains('.') {
                            self.narrowed_members.push((name, type_name, cons_span));
                        } else {
                            self.hir.bindings.push(Binding::new(
                                name,
                                BindingSource::ExplicitType { type_name },
                                scope.callable,
                                cons_span,
                                decl_span,
                            ));
                        }
                    }
                }
            }
        } else if (ks.is_function_value(kind) || kind == ks.method_definition)
            && self.lowered_fns.contains(&node.start_byte())
        {
            // Lowered as a callable of its own: its body is not this code's.
            return;
        } else if ks.is_function_value(kind) || kind == ks.method_definition {
            // An inline method of an object literal (`run({ fetch(request) {..} })`) binds
            // its parameters like any function value: they hide outer names in its body.
            if scope.callable.is_none()
                && node
                    .child_by_field_id(fs.body)
                    .is_some_and(|body| self.contains_call(body))
            {
                // An inline callback in module-level code (`test("x", async (t) => {..})`)
                // runs as part of `module_init`: its parameters and locals are
                // `module_init`'s, scoped to its body, never module globals.
                scope.callable = self.call_owner(scope);
            }
            if let Some(body) = node.child_by_field_id(fs.body) {
                let params = self.params(node);
                let host = self.callback_hosts.get(&node.start_byte()).copied();
                self.bind_params(&params, scope.callable, body.span(), node.span(), host);
            }
        } else if kind == ks.function_declaration || kind == ks.generator_function_declaration {
            self.nested_function(node, scope);
            return;
        } else if kind == ks.class_declaration || kind == ks.class {
            return;
        } else {
            // Recurse into children.
        }
        for_each_named_child_cursor(cursor, |child_cursor| {
            if !ks.is_walk_leaf(child_cursor.node().kind_id()) {
                self.walk_cursor(child_cursor, scope, next_scope, false);
            }
        });
    }

    /// Records the functions a body declares directly (`function inner() {}` and
    /// `const inner = () => ...`), not those of nested functions or classes, under their
    /// qualified name `{prefix}.{name}`. A name declared twice is left unqualified.
    fn prescan_nested(
        &self,
        node: AstNode<'_>,
        prefix: &str,
        frame: &mut Vec<(String, Option<String>)>,
        declared: &mut BTreeSet<String>,
    ) {
        if self.ks.is_walk_leaf(node.kind_id()) {
            return;
        }
        let mut cursor = node.walk();
        self.prescan_nested_cursor(&mut cursor, prefix, frame, declared);
    }

    /// Cursor-reusing worker for [`Self::prescan_nested`].
    fn prescan_nested_cursor(
        &self,
        cursor: &mut TreeCursor<'_>,
        prefix: &str,
        frame: &mut Vec<(String, Option<String>)>,
        declared: &mut BTreeSet<String>,
    ) {
        let ks = self.ks;
        let fs = self.fs;
        for_each_named_child_cursor(cursor, |child_cursor| {
            let child = AstNode::new(child_cursor.node());
            let ck = child.kind_id();
            if ks.is_walk_leaf(ck) || ck == ks.class_declaration || ck == ks.class {
                return;
            }
            if ck == ks.function_declaration || ck == ks.generator_function_declaration {
                if let Some(name) = child.child_by_field_id(fs.name) {
                    record_nested(frame, declared, prefix, self.text(name).to_owned());
                }
            } else if ck == ks.lexical_declaration || ck == ks.variable_declaration {
                for_each_named_child_cursor(child_cursor, |decl_cursor| {
                    let decl = AstNode::new(decl_cursor.node());
                    if decl.kind_id() != ks.variable_declarator {
                        return;
                    }
                    if let Some((name, _)) = self.function_declarator(decl) {
                        record_nested(frame, declared, prefix, name);
                    } else {
                        self.prescan_nested_cursor(decl_cursor, prefix, frame, declared);
                    }
                });
            } else {
                self.prescan_nested_cursor(child_cursor, prefix, frame, declared);
            }
        });
    }

    /// The name and function value of `const name = () => ...` / `= function () {}`.
    fn function_declarator<'tree>(&self, decl: AstNode<'tree>) -> Option<(String, AstNode<'tree>)> {
        let ks = self.ks;
        let (name_opt, val_opt) = two_fields(decl, self.fs.name, self.fs.value);
        let name = name_opt?;
        let func = unwrap_fn(val_opt?, ks);
        (name.kind_id() == ks.identifier && ks.is_function_value(func.kind_id()))
            .then(|| (self.text(name).to_owned(), func))
    }

    /// The qualified name of the nested function `name` visible here, if any.
    fn nested_name(&self, name: &str) -> Option<String> {
        self.nested.iter().rev().find_map(|frame| {
            frame
                .iter()
                .find(|(short, _)| short == name)
                .map(|(_, qualified)| qualified.clone())
        })?
    }

    /// The qualified name `name` was declared under in the innermost body.
    fn own_nested_name(&self, name: &str) -> Option<String> {
        self.nested
            .last()?
            .iter()
            .find(|(short, _)| short == name)?
            .1
            .clone()
    }

    /// If `name` resolves in the nested-function stack to a method exposed on an enclosing
    /// callable's synthesized object-literal return struct, returns `(self_binding_name, exposed_key)`.
    fn ret_obj_method_self(&self, name: &str) -> Option<(String, String)> {
        for (frame, ret_obj) in self.nested.iter().zip(self.ret_obj_methods.iter()).rev() {
            if let Some((_, qual)) = frame.iter().find(|(short, _)| short == name) {
                if qual.is_some()
                    && let Some(info) = ret_obj
                    && let Some(exposed_key) = info.local_to_key.get(name)
                {
                    return Some((info.self_binding.clone(), exposed_key.clone()));
                }
                return None;
            }
        }
        None
    }

    /// Lowers a function declared inside another function body: a callable of the enclosing
    /// class (if any) named `outer.inner`, which sees the enclosing function's bindings.
    fn nested_callable(
        &mut self,
        name: String,
        func: AstNode<'_>,
        span: Span,
        scope: Scope<'_>,
        is_arrow: bool,
    ) {
        let callable_idx = self.hir.callables.len();
        let short_name = name.rsplit('.').next().unwrap_or(&name).to_owned();
        let ret_obj_owner = self
            .ret_obj_methods
            .last()
            .and_then(|entry| entry.as_ref())
            .and_then(|info| {
                info.local_to_key
                    .get(&short_name)
                    .map(|exposed_key| (info.synth_name.clone(), exposed_key.clone()))
            });
        let decl = Decl {
            name,
            kind: CallableKind::Function,
            func,
            span,
            is_static: false,
            is_property: false,
            visibility: Visibility::File,
        };
        self.callable(&decl, scope.class, None);
        if let Some((synth_owner, exposed_name)) = ret_obj_owner
            && let Some(entry) = self.hir.callables.get_mut(callable_idx)
        {
            entry.owner_type = Some(synth_owner);
            entry.name = exposed_name;
            entry.kind = CallableKind::Method;
            entry.visibility = Visibility::Public;
        }
        if !is_arrow {
            // A `function` has its own `this`, never the enclosing method's.
            self.hir.bindings.retain(|binding| {
                binding.name != "this" || binding.enclosing_callable != Some(callable_idx)
            });
        }
        if let Some(outer) = scope.callable {
            self.captures.push((outer, callable_idx, span, is_arrow));
        }
    }

    /// Lowers a function declared inside another function body.
    fn nested_function(&mut self, node: AstNode<'_>, scope: Scope<'_>) {
        let Some(name) = node.child_by_field_id(self.fs.name) else {
            return;
        };
        let short = self.text(name).to_owned();
        if let Some(qualified) = self.own_nested_name(&short) {
            self.nested_callable(qualified, node, node.span(), scope, false);
            return;
        }
        let decl = Decl {
            name: short,
            kind: CallableKind::Function,
            func: node,
            span: node.span(),
            is_static: false,
            is_property: false,
            visibility: Visibility::File,
        };
        self.callable(&decl, None, None);
    }

    /// Gives each nested callable the bindings of its enclosing callable whose scope covers
    /// it (closures capture them), in creation order so captures chain through levels.
    fn copy_captures(&mut self) {
        for (outer, inner, span, with_this) in mem::take(&mut self.captures) {
            let captured: Vec<Binding> = self
                .hir
                .bindings
                .iter()
                .filter(|binding| {
                    binding.enclosing_callable == Some(outer)
                        && (with_this || binding.name != "this")
                        && binding.scope_span.start_byte <= span.start_byte
                        && span.end_byte <= binding.scope_span.end_byte
                })
                .cloned()
                .map(|mut binding| {
                    binding.enclosing_callable = Some(inner);
                    binding
                })
                .collect();
            self.hir.bindings.extend(captured);
        }
    }

    /// Lowers a `call_expression` (`helper()`, `obj.run()`, `super(...)`, `super.m()`).
    fn call(
        &mut self,
        node: AstNode<'_>,
        func: AstNode<'_>,
        args: Option<AstNode<'_>>,
        scope: Scope<'_>,
    ) {
        let ks = self.ks;
        let func_node = unwrap_expr(func, ks);
        let fk = func_node.kind_id();
        let (qualifier, callee) = if fk == ks.identifier {
            let name = self.text(func_node);
            if let Some((self_binding, exposed_name)) = self.ret_obj_method_self(name) {
                (Some(self_binding), exposed_name)
            } else if let Some(nested) = self.nested_name(name) {
                (None, nested)
            } else if self.module_call_aliases.contains(name) && !self.is_shadowed_locally(name) {
                // `const build = require("./single"); build()` calls its `module.exports`.
                (Some(name.to_owned()), "default".to_owned())
            } else if !self.ns_stack.is_empty() && !self.is_shadowed_locally(name) {
                let mut found_ns = None;
                for depth in (1..=self.ns_stack.len()).rev() {
                    let ns_path = self.ns_stack.get(..depth).unwrap_or_default().join(".");
                    if self
                        .ns_callables
                        .get(&ns_path)
                        .is_some_and(|members| members.contains(name))
                    {
                        found_ns = Some(ns_path);
                        break;
                    }
                }
                if found_ns.is_some() {
                    (found_ns, name.to_owned())
                } else if !self.typeof_fn_aliases.is_empty()
                    && let Some(target) = self.typeof_fn_aliases.get(name)
                {
                    (None, target.clone())
                } else {
                    (None, name.to_owned())
                }
            } else if !self.member_aliases.is_empty()
                && !self.is_shadowed_locally(name)
                && let Some(target) = self.member_aliases.get(name)
                && let Some((qual, method)) = target.rsplit_once('.')
            {
                (Some(qual.to_owned()), method.to_owned())
            } else if !self.typeof_fn_aliases.is_empty()
                && !self.is_shadowed_locally(name)
                && let Some(target) = self.typeof_fn_aliases.get(name)
            {
                (None, target.clone())
            } else {
                (None, name.to_owned())
            }
        } else if fk == ks.super_kw {
            // `super(...)` runs the base class constructor.
            let Some(base) = scope.class.and_then(|ctx| ctx.base.clone()) else {
                return;
            };
            (None, base)
        } else if fk == ks.member_expression {
            let Some((qual, target)) = self.member_call_target(func_node, scope) else {
                return;
            };
            let temp = func_node
                .child_by_field_id(self.fs.object)
                .zip(qual.as_deref())
                .and_then(|(object, qual_text)| {
                    self.element_receiver(object, qual_text, scope, node.span())
                });
            (temp.or(qual), target)
        } else if fk == ks.call_expression {
            let outer_argc = args.and_then(|list| call_arg_count_opt(list, ks));
            let Some(target) = self.resolve_curried_callee(func_node, outer_argc) else {
                return;
            };
            (None, target)
        } else {
            return;
        };
        let mut type_args = Vec::new();
        if let Some(list) = node.child_by_field_id(self.fs.type_arguments) {
            for_each_named_child(list, |arg| type_args.push(self.type_text(arg)));
        }
        // `super.m()` names the base class's `m` statically: it never dispatches back to an
        // override (the calling override included).
        let via_super = fk == ks.member_expression
            && func_node
                .child_by_field_id(self.fs.object)
                .is_some_and(|object| unwrap_expr(object, ks).kind_id() == ks.super_kw);
        let owner = self.call_owner(scope);
        let site = CallSite::new(callee, qualifier, type_args, owner, node.span())
            .with_non_virtual(via_super);
        self.push_call_site(site, node, args);
    }

    /// Resolves a curried call chain `f(...)(...)` (up to 4 hops) through
    /// [`Self::returned_callables`], using `arg_count` to pick between multi-branch targets.
    fn resolve_curried_callee(
        &self,
        mut inner_call: AstNode<'_>,
        outer_argc: Option<usize>,
    ) -> Option<String> {
        let ks = self.ks;
        let fs = self.fs;
        let mut hop_argcs = vec![outer_argc];
        let head_name = loop {
            if hop_argcs.len() > 4 {
                return None;
            }
            let inner_fn_raw = inner_call.child_by_field_id(fs.function)?;
            let inner_fn = unwrap_expr(inner_fn_raw, ks);
            if inner_fn.kind_id() == ks.identifier {
                let name = self.text(inner_fn);
                if self.is_shadowed_locally(name) {
                    return None;
                }
                break name.to_owned();
            }
            if inner_fn.kind_id() == ks.call_expression {
                let hop_argc = inner_call
                    .child_by_field_id(fs.arguments)
                    .and_then(|list| call_arg_count_opt(list, ks));
                hop_argcs.push(hop_argc);
                inner_call = inner_fn;
            } else {
                return None;
            }
        };
        let mut current = head_name;
        for argc in hop_argcs.into_iter().rev() {
            let candidates = self.returned_callables.get(&current)?;
            let chosen = self.filter_callables_by_arity(candidates, argc);
            current = chosen.into_iter().next()?;
        }
        Some(current)
    }

    /// Records `site` with its argument count and, when every argument is counted,
    /// [`CallSite::arg_types`] ([`Self::call_arg_types`]).
    fn push_call_site(&mut self, site: CallSite, node: AstNode<'_>, args: Option<AstNode<'_>>) {
        let counted = with_args(site, node, args, self.ks);
        let typed = match (counted.arg_count, args) {
            (Some(_), Some(list)) => {
                let arg_types = self.call_arg_types(list);
                counted.with_arg_types(arg_types)
            }
            _ => counted,
        };
        self.hir.calls.push(typed);
    }

    /// [`CallSite::arg_types`] of a call's arguments: a function value is a lambda
    /// ([`hir::LAMBDA_ARG`]), `new T(..)` and `x as T` are a `T`, a name or member chain is
    /// left for the core to type (`#expr:pets`), anything else (a literal, a call, an
    /// operator) unknown.
    fn call_arg_types(&self, args: AstNode<'_>) -> Vec<Option<String>> {
        let ks = self.ks;
        let mut out = Vec::new();
        for_each_named_child(args, |arg| {
            if arg.kind_id() == ks.comment {
                return;
            }
            let value = unwrap_expr(arg, ks);
            let vk = value.kind_id();
            let ty = if ks.is_function_value(unwrap_fn(arg, ks).kind_id()) {
                Some(hir::LAMBDA_ARG.to_owned())
            } else if vk == ks.new_expression {
                self.new_type(value)
            } else if vk == ks.as_expression {
                value
                    .named_child(1)
                    .map(|ty| self.type_text(ty))
                    .filter(|ty| is_concrete_type_name(ty))
            } else if (vk == ks.identifier && !matches!(self.text(value), "undefined" | "NaN"))
                || (vk == ks.member_expression && is_dotted_name(self.text(value)))
            {
                Some(format!("#expr:{}", self.text(value)))
            } else {
                None
            };
            out.push(ty);
        });
        out
    }

    /// A temporary typing a call's receiver `object` (written `qual`) as an element of
    /// another value, when it is one: `(await r.load())` is what the promise resolves to, and
    /// `items.get(k)` on a `Map<K, V>` is a `V` (the map's values, typed by the resolver from
    /// `items`'s own declared type, so a same-named map elsewhere never types it). `None` for
    /// any other receiver.
    fn element_receiver(
        &mut self,
        object: AstNode<'_>,
        qual: &str,
        scope: Scope<'_>,
        call_span: Span,
    ) -> Option<String> {
        let ks = self.ks;
        let fs = self.fs;
        let collection = if awaits(object, ks) {
            qual.to_owned()
        } else {
            let inner = unwrap_expr(object, ks);
            let (func_raw, args) = two_fields(inner, fs.function, fs.arguments);
            let func = unwrap_expr(func_raw?, ks);
            let (recv, prop) = two_fields(func, fs.object, fs.property);
            if inner.kind_id() != ks.call_expression
                || func.kind_id() != ks.member_expression
                || self.text(prop?) != "get"
                || args?.named_child_count() != 1
            {
                return None;
            }
            let recv_text = self.rewrite_object_qualifier(self.qualifier_text(recv?));
            let last_seg = recv_text.rsplit('.').next().unwrap_or(&recv_text);
            if !self.known_map_values.contains_key(last_seg) {
                return None;
            }
            format!("{recv_text}.values()")
        };
        let temp = format!("__elem_{}", object.start_byte());
        self.hir.bindings.push(Binding::new(
            temp.clone(),
            BindingSource::CollectionElem { collection },
            scope.callable,
            call_span,
            object.span(),
        ));
        Some(temp)
    }

    /// Binds the first untyped parameter of a collection-iteration callback
    /// (`items.map((item) => ...)`, `.forEach`, `.filter`, `.find`, `.some`, `.every`,
    /// `.flatMap`) to [`BindingSource::CollectionElem`] of the receiver.
    fn bind_collection_callback_param(
        &mut self,
        func_node: AstNode<'_>,
        args_node: AstNode<'_>,
        scope: Scope<'_>,
    ) {
        let ks = self.ks;
        let fs = self.fs;
        let func = unwrap_expr(func_node, ks);
        if func.kind_id() != ks.member_expression {
            return;
        }
        let (Some(recv_raw), Some(prop)) = two_fields(func, fs.object, fs.property) else {
            return;
        };
        // Which parameter of the callback is handed an element: a promise's `then` hands
        // its value (as `await` gives it), `reduce` its accumulator first.
        let element_param = match self.text(prop) {
            "map" | "forEach" | "filter" | "find" | "findLast" | "findIndex" | "some" | "every"
            | "flatMap" | "then" => 0_usize,
            "reduce" | "reduceRight" => 1_usize,
            _ => return,
        };
        let Some(callback) = args_node
            .named_child(0)
            .map(|arg| unwrap_fn(arg, ks))
            .filter(|node| ks.is_function_value(node.kind_id()))
        else {
            return;
        };
        let Some(body) = callback.child_by_field_id(fs.body) else {
            return;
        };
        let recv = unwrap_expr(recv_raw, ks);
        let object_iter = unwrap_object_iter_call(recv, ks, fs, self.source);
        let body_span = body.span();
        let cb_span = callback.span();
        let owner_matches = |enclosing: Option<usize>| -> bool {
            enclosing == scope.callable
                || (scope.callable.is_none() && enclosing == self.module_init)
        };
        let entries_arg = match object_iter {
            Some(("entries", arg0)) => Some(arg0),
            None => unwrap_method_entries_call(recv, ks, fs, self.source),
            _ => None,
        };
        if let Some(arg0) = entries_arg {
            self.bind_entries_callback_param(
                arg0,
                callback,
                element_param,
                scope,
                (body_span, cb_span),
            );
            return;
        }
        let params = self.params(callback);
        let Some(first_param) = params.list.get(element_param) else {
            return;
        };
        if !first_param.type_name.is_empty() {
            return;
        }
        let Some(param_name) = first_param.name.as_deref() else {
            return;
        };
        let base_coll = if let Some(("values", arg0)) = object_iter {
            let base = self.rewrite_object_qualifier(self.qualifier_text(arg0));
            if base.ends_with(".values()") {
                base
            } else {
                format!("{base}.values()")
            }
        } else {
            self.rewrite_object_qualifier(self.qualifier_text(recv))
        };
        let last_seg = base_coll.rsplit('.').next().unwrap_or(&base_coll);
        // `byName.forEach((v, k) => ..)` on a `Map<K, V>` (built here, or declared so) hands
        // its values.
        let declared_map = || {
            self.hir.bindings.iter().rev().any(|entry| {
                entry.name == last_seg
                    && matches!(&entry.source, BindingSource::ExplicitType { type_name }
                        if ["Map<", "ReadonlyMap<", "WeakMap<"]
                            .iter()
                            .any(|map| type_name.trim_start().starts_with(map)))
            })
        };
        let collection = if self.text(prop) == "forEach"
            && (self.known_map_values.contains_key(last_seg) || declared_map())
            && !base_coll.ends_with(".values()")
        {
            format!("{base_coll}.values()")
        } else {
            base_coll
        };
        if let Some(binding) = self.hir.bindings.iter_mut().rev().find(|entry| {
            entry.name == param_name
                && owner_matches(entry.enclosing_callable)
                && entry.scope_span == body_span
                && entry.span == cb_span
        }) {
            binding.source = BindingSource::CollectionElem { collection };
        }
    }

    /// Rebinds `([k, v])` / `([, v])` destructured callback parameters of `Object.entries(arg0)`
    /// or `<map>.entries()` to [`BindingSource::CollectionKey`] and [`BindingSource::CollectionElem`].
    fn bind_entries_callback_param(
        &mut self,
        arg0: AstNode<'_>,
        callback: AstNode<'_>,
        element_param: usize,
        scope: Scope<'_>,
        (body_span, cb_span): (Span, Span),
    ) {
        let ks = self.ks;
        let fs = self.fs;
        let Some((pattern, ty_opt)) = callback_nth_param_pattern(callback, element_param, ks, fs)
        else {
            return;
        };
        if ty_opt.is_some() || pattern.kind_id() != ks.array_pattern {
            return;
        }
        let arg0_qual = self.rewrite_object_qualifier(self.qualifier_text(arg0));
        let values_coll = if arg0_qual.ends_with(".values()") {
            arg0_qual.clone()
        } else {
            format!("{arg0_qual}.values()")
        };
        let owner_matches = |enclosing: Option<usize>| -> bool {
            enclosing == scope.callable
                || (scope.callable.is_none() && enclosing == self.module_init)
        };
        let mut slot_idx = 0_usize;
        let mut cursor = pattern.walk();
        if cursor.goto_first_child() {
            loop {
                let child = AstNode::new(cursor.node());
                let text = self.text(child);
                if text == "," {
                    slot_idx = slot_idx.saturating_add(1);
                } else if child.kind_id() == ks.identifier {
                    let new_source = match slot_idx {
                        0 => Some(BindingSource::CollectionKey {
                            collection: arg0_qual.clone(),
                        }),
                        1 => Some(BindingSource::CollectionElem {
                            collection: values_coll.clone(),
                        }),
                        _ => None,
                    };
                    if let Some(source) = new_source
                        && let Some(binding) = self.hir.bindings.iter_mut().rev().find(|entry| {
                            entry.name == text
                                && owner_matches(entry.enclosing_callable)
                                && entry.scope_span == body_span
                                && entry.span == cb_span
                        })
                    {
                        binding.source = source;
                    }
                } else {
                    // Punctuation or nested destructuring.
                }
                if !cursor.goto_next_sibling() {
                    break;
                }
            }
        }
    }

    /// Binds `this` to `Owner` inside the body of a function assigned to
    /// `Owner.prototype[key]` or `Owner.prototype.method`.
    fn bind_prototype_this(
        &mut self,
        left: AstNode<'_>,
        right: AstNode<'_>,
        scope: Scope<'_>,
        assign_span: Span,
    ) {
        let ks = self.ks;
        let fs = self.fs;
        let Some(owner) = prototype_owner(left, self.source, ks, fs) else {
            return;
        };
        let func = unwrap_fn(right, ks);
        let fk = func.kind_id();
        if fk != ks.function_expression && fk != ks.generator_function {
            return;
        }
        let Some(func_body) = func.child_by_field_id(fs.body) else {
            return;
        };
        self.hir.bindings.push(Binding::new(
            "this".to_owned(),
            BindingSource::ExplicitType {
                type_name: owner.to_owned(),
            },
            scope.callable,
            func_body.span(),
            assign_span,
        ));
    }

    /// Resolves the `(qualifier, callee)` pair of a `member_expression` call, unwrapping
    /// parens/`!`/`await`/`as Type` and rewriting unshadowed top-level object/class aliases.
    fn member_call_target(
        &self,
        func: AstNode<'_>,
        scope: Scope<'_>,
    ) -> Option<(Option<String>, String)> {
        let ks = self.ks;
        let fs = self.fs;
        let (object_opt, property_opt) = two_fields(func, fs.object, fs.property);
        let (object, property) = (object_opt?, property_opt?);
        let pk = property.kind_id();
        if pk != ks.property_identifier && pk != ks.private_property_identifier {
            return None;
        }
        let callee = self.text(property).to_owned();
        let unwrapped_obj = unwrap_expr(object, ks);
        let ok = unwrapped_obj.kind_id();
        if ok == ks.super_kw {
            // `super.m()` skips the class's own `m`.
            let super_qual = match scope.class {
                Some(ctx) if ctx.members.contains(&callee) => ctx.base.clone(),
                Some(_) => Some("super".to_owned()),
                None => None,
            }?;
            return Some((Some(super_qual), callee));
        }
        if ok == ks.this_kw
            && let Some(ctx) = scope.class
            && let Some(aliased_method) = ctx.method_aliases.get(&callee)
        {
            return Some((Some("this".to_owned()), aliased_method.clone()));
        }
        if ok == ks.this_kw
            && let Some(ctx) = scope.class
            && ctx.object_literal
        {
            // `this.log()` in a method of `const store = { inc() { this.log(); } }`.
            return Some((Some(ctx.name.clone()), callee));
        }
        if let Some(ctor_ty) = self.resolve_this_object_field(unwrapped_obj, scope) {
            return Some((Some(ctor_ty), callee));
        }
        if ok == ks.member_expression
            && !self.narrowed_members.is_empty()
            && let Some(narrowed_ty) =
                self.narrowed_member_type(self.text(unwrapped_obj), unwrapped_obj.span())
        {
            return Some((Some(narrowed_ty), callee));
        }
        if ok == ks.identifier {
            let raw_ident = self.text(unwrapped_obj);
            if let Some(aliased) = self.resolve_object_member(raw_ident, &callee) {
                return Some((None, aliased.to_owned()));
            }
            if !self.static_method_aliases.is_empty()
                && !self.is_shadowed_locally(raw_ident)
                && let Some(static_target) = self
                    .static_method_aliases
                    .get(&(raw_ident.to_owned(), callee.clone()))
            {
                return Some((None, static_target.clone()));
            }
        }
        let qual = self.qualifier_text(unwrapped_obj);
        Some((Some(self.rewrite_object_qualifier(qual)), callee))
    }

    /// Resolves `this.prop.key` when the enclosing class's constructor initialized
    /// `this.prop = { key: new Type() }`.
    fn resolve_this_object_field(&self, obj: AstNode<'_>, scope: Scope<'_>) -> Option<String> {
        let ks = self.ks;
        let fs = self.fs;
        let ctx = scope.class?;
        if ctx.this_object_fields.is_empty() || obj.kind_id() != ks.member_expression {
            return None;
        }
        let (inner_raw, key_opt) = two_fields(obj, fs.object, fs.property);
        let inner = unwrap_expr(inner_raw?, ks);
        let key_node = key_opt?;
        if inner.kind_id() != ks.member_expression {
            return None;
        }
        let (base_raw, prop_opt) = two_fields(inner, fs.object, fs.property);
        let base = unwrap_expr(base_raw?, ks);
        let prop_node = prop_opt?;
        if base.kind_id() != ks.this_kw {
            return None;
        }
        let ty_name = ctx.this_object_fields.get(&(
            self.text(prop_node).to_owned(),
            self.text(key_node).to_owned(),
        ))?;
        (!self.is_shadowed_locally(ty_name)).then(|| ty_name.clone())
    }

    /// Formats a receiver/qualifier expression, unwrapping parens/`!`/`await`, resolving
    /// `expr as ConcreteType` casts to `ConcreteType`, and expanding unshadowed member aliases
    /// on call heads (`stringType()` -> `ZodString.create()`).
    fn qualifier_text(&self, node: AstNode<'_>) -> String {
        let ks = self.ks;
        let fs = self.fs;
        let inner = unwrap_expr(node, ks);
        let ik = inner.kind_id();
        if ik == ks.as_expression {
            if let Some(ty_name) = self.new_type(inner)
                && is_concrete_type_name(&ty_name)
            {
                return ty_name;
            }
            inner.named_child(0).map_or_else(
                || self.text(inner).to_owned(),
                |lhs| self.qualifier_text(lhs),
            )
        } else if ks.type_assertion != 0 && ik == ks.type_assertion {
            if let Some(ty_name) = self.new_type(inner)
                && is_concrete_type_name(&ty_name)
            {
                return ty_name;
            }
            inner.named_child(1).map_or_else(
                || self.text(inner).to_owned(),
                |rhs| self.qualifier_text(rhs),
            )
        } else if ik == ks.new_expression {
            if let Some(ty_name) = self.new_type(inner)
                && is_concrete_type_name(&ty_name)
            {
                return ty_name;
            }
            self.text(inner).to_owned()
        } else if ik == ks.member_expression {
            if let (Some(obj), Some(prop)) = two_fields(inner, fs.object, fs.property) {
                format!("{}.{}", self.qualifier_text(obj), self.text(prop))
            } else {
                self.text(inner).to_owned()
            }
        } else if ik == ks.subscript_expression {
            if let (Some(obj), Some(idx_raw)) = two_fields(inner, fs.object, fs.index) {
                let idx = unwrap_expr(idx_raw, ks);
                if idx.kind_id() == ks.number {
                    // A heterogeneous tuple (`[A, B]`, lowered as a `__tuple_` struct) reads
                    // the field of that position; an array's index reads its element.
                    let base = self.qualifier_text(obj);
                    let is_tuple = self.hir.bindings.iter().rev().any(|binding| {
                        binding.name == base
                            && matches!(&binding.source, BindingSource::ExplicitType { type_name }
                                if type_name.starts_with("__tuple_"))
                    });
                    return if is_tuple {
                        format!("{base}.{}", self.text(idx))
                    } else {
                        format!("{base}[{}]", self.text(idx))
                    };
                }
            }
            self.text(inner).to_owned()
        } else if ik == ks.call_expression {
            self.call_qualifier_text(inner)
        } else {
            self.text(inner).to_owned()
        }
    }

    /// Formats a `call_expression` receiver for [`Self::qualifier_text`], normalizing explicit
    /// type arguments and expanding unshadowed member aliases.
    fn call_qualifier_text(&self, call_node: AstNode<'_>) -> String {
        let ks = self.ks;
        let fs = self.fs;
        if let (Some(func_raw), Some(args)) = two_fields(call_node, fs.function, fs.arguments) {
            let func = unwrap_expr(func_raw, ks);
            let fk = func.kind_id();
            let targs_suffix =
                call_node
                    .child_by_field_id(fs.type_arguments)
                    .map_or_else(String::new, |targs| {
                        let mut norm_args = Vec::with_capacity(targs.named_child_count());
                        for_each_named_child(targs, |arg| {
                            if arg.kind_id() != ks.comment {
                                norm_args.push(self.type_text(arg));
                            }
                        });
                        if norm_args.is_empty() {
                            self.text(targs).trim().to_owned()
                        } else {
                            format!("<{}>", norm_args.join(", "))
                        }
                    });
            if !self.member_aliases.is_empty() && fk == ks.identifier {
                let fn_name = self.text(func);
                if !self.is_shadowed_locally(fn_name)
                    && let Some(target) = self.member_aliases.get(fn_name)
                {
                    return format!("{target}{targs_suffix}{}", self.text(args));
                }
            } else if fk == ks.member_expression
                && let (Some(obj), Some(prop)) = two_fields(func, fs.object, fs.property)
            {
                let prop_name = self.text(prop);
                let obj_unwrapped = unwrap_expr(obj, ks);
                let ok = obj_unwrapped.kind_id();
                if ok == ks.new_expression
                    || ok == ks.as_expression
                    || (ks.type_assertion != 0 && ok == ks.type_assertion)
                {
                    return format!(
                        "{}.{}{targs_suffix}{}",
                        self.qualifier_text(obj_unwrapped),
                        prop_name,
                        self.text(args)
                    );
                }
            } else {
                // Other call target.
            }
            if !targs_suffix.is_empty() {
                return format!(
                    "{}{targs_suffix}{}",
                    self.qualifier_text(func),
                    self.text(args)
                );
            }
        }
        self.text(call_node).to_owned()
    }

    /// Lowers a `new Server(...)` / `new ns.Server(...)` constructor call.
    fn new_expr(&mut self, node: AstNode<'_>, scope: Scope<'_>) {
        let ks = self.ks;
        let fs = self.fs;
        let (Some(ctor), args) = two_fields(node, fs.constructor, fs.arguments) else {
            return;
        };
        let ck = ctor.kind_id();
        if ck == ks.this_kw {
            // `new this()` in a static method constructs the method's class (or a subclass
            // it is called through); elsewhere `this` is an instance, not a class.
            if let Some(owner) = self.static_owner(scope.callable) {
                let site = CallSite::new(owner, None, Vec::new(), scope.callable, node.span())
                    .with_constructs_this_class(true);
                self.hir.calls.push(with_args(site, node, args, ks));
            }
            return;
        }
        let (qualifier, callee) = if ck == ks.identifier {
            (None, self.text(ctor).to_owned())
        } else if ck == ks.member_expression {
            let (Some(object), Some(property)) = two_fields(ctor, fs.object, fs.property) else {
                return;
            };
            (
                Some(self.text(object).to_owned()),
                self.text(property).to_owned(),
            )
        } else {
            return;
        };
        let owner = self.call_owner(scope);
        let site = CallSite::new(callee, qualifier, Vec::new(), owner, node.span());
        self.hir.calls.push(with_args(site, node, args, ks));
    }

    /// The class a static method `callable` belongs to: what `this` holds in its body.
    fn static_owner(&self, callable: Option<usize>) -> Option<String> {
        let method = self.hir.callables.get(callable?)?;
        method
            .is_static
            .then(|| method.owner_type.clone())
            .flatten()
    }

    /// Records a member read (`obj.prop`), which links only to getters.
    fn property_read(&mut self, node: AstNode<'_>, scope: Scope<'_>) {
        if scope.callable.is_none() {
            return;
        }
        let ks = self.ks;
        let fs = self.fs;
        let (Some(object), Some(property)) = two_fields(node, fs.object, fs.property) else {
            return;
        };
        let pk = property.kind_id();
        if pk != ks.property_identifier && pk != ks.private_property_identifier {
            return;
        }
        let unwrapped_obj = unwrap_expr(object, ks);
        let qualifier = if unwrapped_obj.kind_id() == ks.super_kw {
            "super".to_owned()
        } else {
            let qual = self.qualifier_text(unwrapped_obj);
            self.rewrite_object_qualifier(qual)
        };
        self.hir.calls.push(
            CallSite::new(
                self.text(property).to_owned(),
                Some(qualifier),
                Vec::new(),
                scope.callable,
                node.span(),
            )
            .with_property_access(true),
        );
    }

    /// Lowers one `variable_declarator` into a binding (or one binding per destructured name).
    #[expect(
        clippy::too_many_lines,
        reason = "handles object/array destructuring, typeof aliases, inline object types, and tuple indexing"
    )]
    fn declarator(&mut self, decl: AstNode<'_>, scope: Scope<'_>, scope_span: Span) {
        let ks = self.ks;
        let fs = self.fs;
        let (Some(name_node), ty_opt, value_raw) = three_fields(decl, fs.name, fs.type_, fs.value)
        else {
            return;
        };
        let value_opt = value_raw.map(|val| unwrap_expr(val, ks));
        if let Some(path) = value_opt.and_then(|val| self.dynamic_import_spec(val))
            && self.pattern_import(name_node, path)
        {
            // `const m = await import("./lib")` binds the module like `import * as m`.
            return;
        }
        let nk = name_node.kind_id();
        if nk != ks.identifier {
            if nk == ks.object_pattern
                && let Some(init_val) = value_opt
            {
                self.destructure_object_pattern(
                    name_node,
                    init_val,
                    scope,
                    scope_span,
                    decl.span(),
                );
                return;
            }
            let mut names = Vec::new();
            collect_pattern_names(name_node, self.source, ks, fs, &mut names);
            if !names.is_empty() {
                let decl_span = decl.span();
                for name in names {
                    if scope.callable.is_some()
                        && let Some(frame) = self.local_names.last_mut()
                    {
                        let _: bool = frame.insert(name.clone());
                    }
                    self.hir.bindings.push(opaque_binding(
                        name,
                        scope.callable,
                        scope_span,
                        decl_span,
                    ));
                }
            }
            return;
        }
        let name = self.text(name_node).to_owned();
        if scope.callable.is_some()
            && let Some(frame) = self.local_names.last_mut()
        {
            let _: bool = frame.insert(name.clone());
        }
        if ty_opt.is_none()
            && let Some(val) = value_opt
            && val.kind_id() == ks.subscript_expression
            && let (Some(outer_obj_raw), Some(outer_idx_raw)) =
                (val.child_by_field_id(fs.object), val.named_child(1))
            && unwrap_expr(outer_idx_raw, ks).kind_id() == ks.number
        {
            let outer_obj = unwrap_expr(outer_obj_raw, ks);
            let idx_text = self.text(unwrap_expr(outer_idx_raw, ks));
            if outer_obj.kind_id() == ks.subscript_expression
                && let Some(base_obj) = outer_obj.child_by_field_id(fs.object)
            {
                let base = self.rewrite_object_qualifier(self.qualifier_text(base_obj));
                let temp = format!("__sub_{}", val.start_byte());
                self.hir.bindings.push(Binding::new(
                    temp.clone(),
                    BindingSource::CollectionElem { collection: base },
                    scope.callable,
                    scope_span,
                    decl.span(),
                ));
                self.hir.bindings.push(Binding::new(
                    name,
                    BindingSource::FieldAccess {
                        expr: format!("{temp}.{idx_text}"),
                    },
                    scope.callable,
                    scope_span,
                    decl.span(),
                ));
                return;
            }
        }
        let source = if let Some(ty) = ty_opt {
            let inner_ty = if ty.kind_id() == ks.type_annotation {
                ty.named_child(0)
            } else {
                Some(ty)
            };
            if let Some(tq) = inner_ty.filter(|node| node.kind_id() == ks.type_query)
                && let Some(target_id) = tq
                    .named_child(0)
                    .filter(|child| child.kind_id() == ks.identifier)
            {
                let target_name = self.text(target_id).to_owned();
                if scope.callable.is_none() {
                    drop(
                        self.typeof_fn_aliases
                            .insert(name.clone(), target_name.clone()),
                    );
                }
                BindingSource::FunctionValue {
                    target: target_name,
                }
            } else if let Some(coll_name) = inner_ty.and_then(|node| self.typeof_indexed_elem(node))
            {
                BindingSource::CollectionElem {
                    collection: coll_name,
                }
            } else {
                let type_name = self.lower_type_with_inline_objects(ty);
                if type_name.starts_with("func(") {
                    BindingSource::FunctionValue {
                        target: "<closure>".to_owned(),
                    }
                } else {
                    BindingSource::ExplicitType { type_name }
                }
            }
        } else if let Some(value) = value_opt {
            self.record_local_object_or_call(&name, value);
            if value_raw.is_some_and(|raw| awaits(raw, ks)) {
                // `await e` is what the `Promise<T>` `e` resolves to: its element, or directly
                // `Array<...>` when awaiting a non-generic same-file `Promise<Array<T>>` function
                // so subsequent `us[0]` / `for..of` keeps the inner element type.
                let awaited_collection = value
                    .kind_id()
                    .eq(&ks.call_expression)
                    .then(|| value.child_by_field_id(fs.function))
                    .flatten()
                    .map(|func| unwrap_expr(func, ks))
                    .filter(|func| func.kind_id() == ks.identifier)
                    .map(|func| self.text(func))
                    .filter(|fn_name| {
                        !self.is_shadowed_locally(fn_name)
                            && !self.generic_fn_names.contains(*fn_name)
                    })
                    .and_then(|fn_name| self.fn_return_types.get(fn_name))
                    .and_then(|ret| {
                        ret.trim()
                            .strip_prefix("Promise<")
                            .or_else(|| ret.trim().strip_prefix("PromiseLike<"))
                            .and_then(|rest| rest.strip_suffix('>'))
                            .map(str::trim)
                    })
                    .filter(|inner| inner.starts_with("Array<"));
                awaited_collection.map_or_else(
                    || BindingSource::CollectionElem {
                        collection: self.rewrite_object_qualifier(self.qualifier_text(value)),
                    },
                    |inner_arr| BindingSource::ExplicitType {
                        type_name: inner_arr.to_owned(),
                    },
                )
            } else if value.kind_id() == ks.subscript_expression
                && let Some(obj_raw) = value.child_by_field_id(fs.object)
                && let obj = unwrap_expr(obj_raw, ks)
                && obj.kind_id() == ks.identifier
                && let Some(rep) = self.lookup_uniform_object_elem(self.text(obj))
            {
                BindingSource::Alias { target: rep }
            } else {
                let this_class = (value.kind_id() == ks.new_expression
                    && value
                        .child_by_field_id(fs.constructor)
                        .is_some_and(|ctor| ctor.kind_id() == ks.this_kw))
                .then(|| self.static_owner(scope.callable))
                .flatten();
                this_class.map_or_else(
                    || self.value_source(value),
                    |type_name| BindingSource::ExplicitType { type_name },
                )
            }
        } else {
            // `let done;`: a local whose value is assigned later. Unbound, the name would
            // read as one nothing declares (a runtime global).
            BindingSource::FunctionValue {
                target: "<closure>".to_owned(),
            }
        };
        if let BindingSource::ExplicitType { type_name } = &source {
            if let Some(val_ty) = extract_map_value_type(type_name) {
                drop(self.known_map_values.insert(name.clone(), val_ty));
            }
            if scope.callable.is_none() && is_concrete_type_name(type_name) {
                drop(self.top_var_types.insert(name.clone(), type_name.clone()));
            }
        }
        self.hir.bindings.push(Binding::new(
            name,
            source,
            scope.callable,
            scope_span,
            decl.span(),
        ));
    }

    /// Lowers `const { a, b: c } = rhs` into typed bindings when `rhs` is a call returning a
    /// known inline `object_type` or a member/identifier expression; nested patterns stay opaque.
    fn destructure_object_pattern(
        &mut self,
        pattern: AstNode<'_>,
        rhs: AstNode<'_>,
        scope: Scope<'_>,
        scope_span: Span,
        decl_span: Span,
    ) {
        let ks = self.ks;
        let fs = self.fs;
        let rk = rhs.kind_id();
        let rhs_field_base =
            (rk == ks.identifier || rk == ks.this_kw || rk == ks.member_expression)
                .then(|| self.rewrite_object_qualifier(self.qualifier_text(rhs)));
        let call_temp = (rk == ks.call_expression).then(|| {
            let temp_name = format!("__destr_{}", rhs.start_byte());
            self.hir.bindings.push(Binding::new(
                temp_name.clone(),
                BindingSource::CallReturn {
                    expr: self.qualifier_text(rhs),
                    return_index: 0,
                },
                scope.callable,
                scope_span,
                decl_span,
            ));
            temp_name
        });
        for_each_named_child(pattern, |entry| {
            if let Some((prop_key, local_name)) = object_pattern_entry(entry, self.source, ks, fs) {
                if scope.callable.is_some()
                    && let Some(frame) = self.local_names.last_mut()
                {
                    let _: bool = frame.insert(local_name.clone());
                }
                let source = self
                    .resolve_call_object_return(rhs, scope, prop_key)
                    .map_or_else(
                        || {
                            rhs_field_base
                                .as_deref()
                                .or(call_temp.as_deref())
                                .map_or_else(
                                    || BindingSource::FunctionValue {
                                        target: "<closure>".to_owned(),
                                    },
                                    |base| BindingSource::FieldAccess {
                                        expr: format!("{base}.{prop_key}"),
                                    },
                                )
                        },
                        |ty_name| BindingSource::ExplicitType {
                            type_name: ty_name.to_owned(),
                        },
                    );
                self.hir.bindings.push(Binding::new(
                    local_name,
                    source,
                    scope.callable,
                    scope_span,
                    decl_span,
                ));
            } else {
                let mut nested_names = Vec::new();
                collect_pattern_names(entry, self.source, ks, fs, &mut nested_names);
                for nested_name in nested_names {
                    if scope.callable.is_some()
                        && let Some(frame) = self.local_names.last_mut()
                    {
                        let _: bool = frame.insert(nested_name.clone());
                    }
                    self.hir.bindings.push(opaque_binding(
                        nested_name,
                        scope.callable,
                        scope_span,
                        decl_span,
                    ));
                }
            }
        });
    }

    /// Resolves `(typeof arr)[number]` (possibly in a union with `null` / `undefined`) to `"arr"`.
    fn typeof_indexed_elem(&self, node: AstNode<'_>) -> Option<String> {
        let ks = self.ks;
        let inner = if node.kind_id() == ks.union_type {
            let mut members = Vec::new();
            collect_union(node, ks, &mut members);
            let kept: Vec<AstNode<'_>> = members
                .into_iter()
                .filter(|member| {
                    !matches!(self.text(*member).trim(), "null" | "undefined" | "void")
                })
                .collect();
            let [only] = kept.as_slice() else {
                return None;
            };
            *only
        } else {
            node
        };
        let unwrapped = unwrap_type_node(inner, ks)?;
        let uk = unwrapped.kind_id();
        if uk != ks.lookup_type && uk != ks.indexed_access_type {
            return None;
        }
        let obj_raw = unwrapped.named_child(0)?;
        let idx_raw = unwrapped.named_child(1)?;
        if self.text(idx_raw).trim() != "number" {
            return None;
        }
        let obj = unwrap_type_node(obj_raw, ks)?;
        if obj.kind_id() != ks.type_query {
            return None;
        }
        let target = obj.named_child(0)?;
        (target.kind_id() == ks.identifier).then(|| self.text(target).to_owned())
    }

    /// Tracks local variables initialized by a call (`const a = f(...)`) and local object
    /// literals whose properties all reference calls to the same callee (`const m = { a, b }`).
    fn record_local_object_or_call(&mut self, name: &str, value: AstNode<'_>) {
        let ks = self.ks;
        let fs = self.fs;
        let vk = value.kind_id();
        if vk == ks.call_expression
            && let Some(func_raw) = value.child_by_field_id(fs.function)
        {
            let func = unwrap_expr(func_raw, ks);
            let callee_key = if func.kind_id() == ks.identifier {
                Some(self.text(func).to_owned())
            } else if func.kind_id() == ks.member_expression {
                Some(self.qualifier_text(func))
            } else {
                None
            };
            if let Some(key) = callee_key
                && let Some(frame) = self.local_call_callees.last_mut()
            {
                drop(frame.insert(name.to_owned(), key));
            }
        } else if vk == ks.object {
            let mut first_ident: Option<String> = None;
            let mut common_callee: Option<String> = None;
            let mut valid = true;
            for_each_named_child(value, |member| {
                if !valid {
                    return;
                }
                let mk = member.kind_id();
                if mk == ks.comment {
                    return;
                }
                let ident_name = if mk == ks.shorthand_property_identifier {
                    Some(self.text(member))
                } else if mk == ks.pair
                    && let Some(val_raw) = member.child_by_field_id(fs.value)
                    && let val = unwrap_expr(val_raw, ks)
                    && val.kind_id() == ks.identifier
                {
                    Some(self.text(val))
                } else {
                    None
                };
                let Some(ident) = ident_name else {
                    valid = false;
                    return;
                };
                let callee = self
                    .local_call_callees
                    .iter()
                    .rev()
                    .find_map(|frame| frame.get(ident))
                    .cloned();
                let Some(callee_key) = callee else {
                    valid = false;
                    return;
                };
                if let Some(prev) = &common_callee {
                    if *prev != callee_key {
                        valid = false;
                    }
                } else {
                    common_callee = Some(callee_key);
                    first_ident = Some(ident.to_owned());
                }
            });
            if valid
                && let Some(rep) = first_ident
                && let Some(frame) = self.local_uniform_objects.last_mut()
            {
                drop(frame.insert(name.to_owned(), rep));
            }
        } else {
            // Other initializer.
        }
    }

    /// Looks up a representative element identifier for a local uniform object literal.
    fn lookup_uniform_object_elem(&self, obj_name: &str) -> Option<String> {
        self.local_uniform_objects
            .iter()
            .rev()
            .find_map(|frame| frame.get(obj_name).cloned())
    }

    /// Looks up `prop_key`'s type when `rhs` is `fn(...)` or `this.method(...)` calling a
    /// same-file callable whose return annotation is an inline `object_type`.
    fn resolve_call_object_return(
        &self,
        rhs: AstNode<'_>,
        scope: Scope<'_>,
        prop_key: &str,
    ) -> Option<&str> {
        let ks = self.ks;
        let fs = self.fs;
        if rhs.kind_id() != ks.call_expression {
            return None;
        }
        let func = unwrap_expr(rhs.child_by_field_id(fs.function)?, ks);
        let fk = func.kind_id();
        if fk == ks.identifier {
            let fn_name = self.text(func);
            self.lookup_object_return_field(None, fn_name, prop_key)
        } else if fk == ks.member_expression {
            let (obj_raw, prop_opt) = two_fields(func, fs.object, fs.property);
            let obj = unwrap_expr(obj_raw?, ks);
            let prop = prop_opt?;
            if obj.kind_id() != ks.this_kw {
                return None;
            }
            let class_name = scope.class.map(|ctx| ctx.name.as_str())?;
            self.lookup_object_return_field(Some(class_name), self.text(prop), prop_key)
        } else {
            None
        }
    }

    /// How a variable initialized with `value` is typed. Values whose type is unknown are
    /// opaque function values: calling the variable is an indirect call.
    #[expect(
        clippy::too_many_lines,
        reason = "single-pass dispatch over JS/TS initializer expression kinds"
    )]
    fn value_source(&mut self, value: AstNode<'_>) -> BindingSource {
        let ks = self.ks;
        let fs = self.fs;
        let opaque = || BindingSource::FunctionValue {
            target: "<closure>".to_owned(),
        };
        let vk = value.kind_id();
        if vk == ks.new_expression
            || vk == ks.as_expression
            || (ks.type_assertion != 0 && vk == ks.type_assertion)
        {
            self.lower_new_type_with_inline_objects(value)
                .map_or_else(opaque, |ty| BindingSource::ExplicitType { type_name: ty })
        } else if vk == ks.call_expression {
            if let Some(arr_ty) = self.infer_array_map_type(value) {
                return BindingSource::ExplicitType { type_name: arr_ty };
            }
            if let (Some(func_raw), Some(args)) = two_fields(value, fs.function, fs.arguments) {
                let func = unwrap_expr(func_raw, ks);
                if func.kind_id() == ks.member_expression
                    && let (Some(recv_raw), Some(prop)) = two_fields(func, fs.object, fs.property)
                {
                    let prop_name = self.text(prop);
                    let arg_count = args.named_child_count();
                    let recv = self.rewrite_object_qualifier(self.qualifier_text(recv_raw));
                    if (matches!(prop_name, "shift" | "pop") && arg_count == 0)
                        || (prop_name == "at" && arg_count == 1)
                    {
                        return BindingSource::CollectionElem { collection: recv };
                    }
                    if prop_name == "get" && arg_count == 1 && !self.known_map_values.is_empty() {
                        let last_seg = recv.rsplit('.').next().unwrap_or(&recv);
                        if self.known_map_values.contains_key(last_seg) {
                            return BindingSource::CollectionElem {
                                collection: format!("{recv}.values()"),
                            };
                        }
                    }
                }
            }
            // For a 1-arg call with no explicit type arguments whose argument is `new T(...)`,
            // pass `<T>` on the call expression so generic identity wrappers (`add<T>(o: T): T`)
            // resolve their return type to `T`, while non-generic functions ignore the type arg.
            if value.child_by_field_id(fs.type_arguments).is_none()
                && let (Some(func_raw), Some(args)) = two_fields(value, fs.function, fs.arguments)
                && args.named_child_count() == 1
                && let Some(arg0) = args.named_child(0).map(|arg| unwrap_expr(arg, ks))
                && arg0.kind_id() == ks.new_expression
                && let Some(arg_ty) = self.lower_new_type_with_inline_objects(arg0)
                && is_concrete_type_name(&arg_ty)
            {
                let callee = self.qualifier_text(func_raw);
                return BindingSource::CallReturn {
                    expr: format!("{callee}<{arg_ty}>{}", self.text(args)),
                    return_index: 0,
                };
            }
            BindingSource::CallReturn {
                expr: self.qualifier_text(value),
                return_index: 0,
            }
        } else if vk == ks.member_expression {
            let raw = self.qualifier_text(value);
            if let Some(rewritten) = self.try_rewrite_object_qualifier(&raw) {
                if rewritten != raw && !rewritten.contains('.') {
                    BindingSource::Alias { target: rewritten }
                } else {
                    BindingSource::FieldAccess { expr: rewritten }
                }
            } else {
                BindingSource::FieldAccess { expr: raw }
            }
        } else if vk == ks.identifier || vk == ks.this_kw {
            BindingSource::Alias {
                target: self.text(value).to_owned(),
            }
        } else if vk == ks.subscript_expression {
            value
                .child_by_field_id(fs.object)
                .map_or_else(opaque, |obj| {
                    let base = self.rewrite_object_qualifier(self.qualifier_text(obj));
                    BindingSource::CollectionElem { collection: base }
                })
        } else if vk == ks.array {
            // `[...collection]` clones a collection, preserving its element type.
            if value.named_child_count() == 1
                && let Some(only) = value.named_child(0)
                && only.kind_id() == ks.spread_element
                && let Some(spread_expr) = only.named_child(0).map(|node| unwrap_expr(node, ks))
            {
                return self.value_source(spread_expr);
            }
            opaque()
        } else if vk == ks.ternary_expression {
            let (Some(cons_raw), Some(alt_raw)) = two_fields(value, fs.consequence, fs.alternative)
            else {
                return opaque();
            };
            let cons = unwrap_expr(cons_raw, ks);
            let alt = unwrap_expr(alt_raw, ks);
            let is_nullish = |node: AstNode<'_>| {
                let nk = node.kind_id();
                nk == ks.null_kw || nk == ks.undefined_kw
            };
            if is_nullish(alt) && !is_nullish(cons) {
                return self.value_source(cons);
            }
            if is_nullish(cons) && !is_nullish(alt) {
                return self.value_source(alt);
            }
            let cons_src = self.value_source(cons);
            let alt_src = self.value_source(alt);
            if cons_src == alt_src {
                return cons_src;
            }
            if cons.kind_id() == ks.identifier
                && alt.kind_id() == ks.identifier
                && let (Some(ty_a), Some(ty_b)) = (
                    self.top_var_types.get(self.text(cons)),
                    self.top_var_types.get(self.text(alt)),
                )
                && ty_a == ty_b
            {
                return BindingSource::ExplicitType {
                    type_name: ty_a.clone(),
                };
            }
            opaque()
        } else if vk == ks.object {
            let mut targets = spread_targets(value, self.source, ks);
            match targets.len() {
                0 => opaque(),
                1 => BindingSource::Alias {
                    target: targets.remove(0),
                },
                _ => BindingSource::Merged { targets },
            }
        } else {
            opaque()
        }
    }

    /// Infers `Array<T>` for `Array.from(...).map(cb)` or `[...].map(cb)` when every return
    /// of `cb` constructs `new T(...)` (directly or via a single local variable).
    fn infer_array_map_type(&self, call_node: AstNode<'_>) -> Option<String> {
        let ks = self.ks;
        let fs = self.fs;
        let (func_raw, args_opt) = two_fields(call_node, fs.function, fs.arguments);
        let func = unwrap_expr(func_raw?, ks);
        if func.kind_id() != ks.member_expression {
            return None;
        }
        let (recv_raw, prop_opt) = two_fields(func, fs.object, fs.property);
        let prop = prop_opt?;
        if self.text(prop) != "map" {
            return None;
        }
        let recv = unwrap_expr(recv_raw?, ks);
        let rk = recv.kind_id();
        let is_known_array = rk == ks.array
            || (rk == ks.call_expression
                && recv
                    .child_by_field_id(fs.function)
                    .is_some_and(|head| self.text(head) == "Array.from"));
        if !is_known_array {
            return None;
        }
        let callback = unwrap_fn(args_opt?.named_child(0)?, ks);
        if !ks.is_function_value(callback.kind_id()) {
            return None;
        }
        let body = callback.child_by_field_id(fs.body)?;
        if body.kind_id() != ks.statement_block {
            let elem_ty = self.new_type(unwrap_expr(body, ks))?;
            return is_concrete_type_name(&elem_ty).then(|| format!("Array<{elem_ty}>"));
        }
        let local_types = self.collect_local_new_types(body);
        let mut returns = Vec::new();
        collect_return_exprs(body, ks, &mut returns);
        if returns.is_empty() {
            return None;
        }
        let mut unified: Option<String> = None;
        for ret_opt in returns {
            let ret_node = unwrap_expr(ret_opt?, ks);
            let elem_ty = self.new_type(ret_node).or_else(|| {
                (ret_node.kind_id() == ks.identifier)
                    .then(|| local_types.get(self.text(ret_node)).cloned())
                    .flatten()
            })?;
            if !is_concrete_type_name(&elem_ty) {
                return None;
            }
            if let Some(prev) = unified.as_deref() {
                if prev != elem_ty {
                    return None;
                }
            } else {
                unified = Some(elem_ty);
            }
        }
        unified.map(|elem_ty| format!("Array<{elem_ty}>"))
    }

    /// Collects direct `const x = new T(...)` local bindings inside `body`.
    fn collect_local_new_types(&self, body: AstNode<'_>) -> BTreeMap<&'src str, String> {
        let ks = self.ks;
        let fs = self.fs;
        let mut out = BTreeMap::new();
        for_each_named_child(body, |stmt| {
            let sk = stmt.kind_id();
            if sk != ks.lexical_declaration && sk != ks.variable_declaration {
                return;
            }
            for_each_named_child(stmt, |decl| {
                if decl.kind_id() != ks.variable_declarator {
                    return;
                }
                let (Some(name_node), Some(init_raw)) = two_fields(decl, fs.name, fs.value) else {
                    return;
                };
                if name_node.kind_id() == ks.identifier
                    && let Some(ty_name) = self.new_type(unwrap_expr(init_raw, ks))
                {
                    drop(out.insert(self.text(name_node), ty_name));
                }
            });
        });
        out
    }

    /// Binds the element of `for (const item of items)` (including `[k, v]` and `{ prop }`
    /// destructuring and `.values()` / `.entries()` iterators).
    #[expect(
        clippy::too_many_lines,
        reason = "handles for-in, simple for-of, array [k, v], and object { prop } destructuring"
    )]
    fn for_of(&mut self, node: AstNode<'_>, callable: Option<usize>) {
        let ks = self.ks;
        let fs = self.fs;
        let (Some(left), Some(right), Some(body)) = three_fields(node, fs.left, fs.right, fs.body)
        else {
            return;
        };
        let between_start = left.end_byte();
        let between_end = right.start_byte();
        let is_of = self
            .source
            .get(between_start..between_end)
            .is_some_and(|between| between.split_whitespace().any(|word| word == "of"));
        let right_unwrapped = unwrap_expr(right, ks);
        let collection = if is_of
            && let Some((method, arg0)) =
                unwrap_object_iter_call(right_unwrapped, ks, fs, self.source)
        {
            let base = self.rewrite_object_qualifier(self.qualifier_text(arg0));
            if method == "values" {
                if base.ends_with(".values()") {
                    base
                } else {
                    format!("{base}.values()")
                }
            } else {
                base
            }
        } else if is_of
            && let Some(recv) = unwrap_method_entries_call(right_unwrapped, ks, fs, self.source)
        {
            self.rewrite_object_qualifier(self.qualifier_text(recv))
        } else {
            self.rewrite_object_qualifier(self.qualifier_text(right_unwrapped))
        };
        let values_collection = if collection.ends_with(".values()") {
            collection.clone()
        } else {
            format!("{collection}.values()")
        };
        let lk = left.kind_id();
        if lk != ks.identifier {
            let body_span = body.span();
            let node_span = node.span();
            if is_of && lk == ks.array_pattern {
                // `for (const [k, v] of map)` / `for (const [, v] of map)`: slot 0 is key,
                // slot 1 is value.
                let mut slot_idx = 0_usize;
                let mut cursor = left.walk();
                if cursor.goto_first_child() {
                    loop {
                        let child = AstNode::new(cursor.node());
                        let text = self.text(child);
                        if text == "," {
                            slot_idx = slot_idx.saturating_add(1);
                        } else if child.kind_id() == ks.identifier {
                            let name = text.to_owned();
                            if callable.is_some()
                                && let Some(frame) = self.local_names.last_mut()
                            {
                                let _: bool = frame.insert(name.clone());
                            }
                            let source = if slot_idx == 0 {
                                BindingSource::CollectionKey {
                                    collection: collection.clone(),
                                }
                            } else if slot_idx == 1 {
                                BindingSource::CollectionElem {
                                    collection: values_collection.clone(),
                                }
                            } else {
                                BindingSource::FunctionValue {
                                    target: "<closure>".to_owned(),
                                }
                            };
                            self.hir
                                .bindings
                                .push(Binding::new(name, source, callable, body_span, node_span));
                        } else if child.kind_id() == ks.object_pattern {
                            let temp = format!("__for_elem_{}", child.start_byte());
                            let elem_source = if slot_idx == 0 {
                                BindingSource::CollectionKey {
                                    collection: collection.clone(),
                                }
                            } else {
                                BindingSource::CollectionElem {
                                    collection: values_collection.clone(),
                                }
                            };
                            self.hir.bindings.push(Binding::new(
                                temp.clone(),
                                elem_source,
                                callable,
                                body_span,
                                node_span,
                            ));
                            self.bind_for_object_pattern(
                                child, &temp, callable, body_span, node_span,
                            );
                        } else {
                            // Punctuation or unsupported pattern element.
                        }
                        if !cursor.goto_next_sibling() {
                            break;
                        }
                    }
                }
                return;
            }
            if is_of && lk == ks.object_pattern {
                let temp = format!("__for_elem_{}", left.start_byte());
                let base_no_values = collection.strip_suffix(".values()").unwrap_or(&collection);
                let last_seg = base_no_values.rsplit('.').next().unwrap_or(base_no_values);
                let elem_source = if collection.ends_with(".values()")
                    && let Some(val_ty) = self.known_map_values.get(last_seg)
                {
                    BindingSource::ExplicitType {
                        type_name: val_ty.clone(),
                    }
                } else {
                    BindingSource::CollectionElem { collection }
                };
                self.hir.bindings.push(Binding::new(
                    temp.clone(),
                    elem_source,
                    callable,
                    body_span,
                    node_span,
                ));
                self.bind_for_object_pattern(left, &temp, callable, body_span, node_span);
                return;
            }
            let mut names = Vec::new();
            collect_pattern_names(left, self.source, ks, fs, &mut names);
            if !names.is_empty() {
                for name in names {
                    if callable.is_some()
                        && let Some(frame) = self.local_names.last_mut()
                    {
                        let _: bool = frame.insert(name.clone());
                    }
                    self.hir
                        .bindings
                        .push(opaque_binding(name, callable, body_span, node_span));
                }
            }
            return;
        }
        let loop_name = self.text(left).to_owned();
        if callable.is_some()
            && let Some(frame) = self.local_names.last_mut()
        {
            let _: bool = frame.insert(loop_name.clone());
        }
        if !is_of {
            // `for (const key in obj)` binds a string key.
            self.hir.bindings.push(Binding::new(
                loop_name,
                BindingSource::ExplicitType {
                    type_name: "string".to_owned(),
                },
                callable,
                body.span(),
                node.span(),
            ));
            return;
        }
        self.hir.bindings.push(Binding::new(
            loop_name,
            BindingSource::CollectionElem { collection },
            callable,
            body.span(),
            node.span(),
        ));
    }

    /// Binds each `{ prop }` / `{ prop: alias }` entry in a `for...of` object pattern to
    /// `FieldAccess { expr: "<temp>.<prop>" }`.
    fn bind_for_object_pattern(
        &mut self,
        pattern: AstNode<'_>,
        temp_name: &str,
        callable: Option<usize>,
        body_span: Span,
        node_span: Span,
    ) {
        let ks = self.ks;
        let fs = self.fs;
        for_each_named_child(pattern, |entry| {
            if let Some((prop_key, local_name)) = object_pattern_entry(entry, self.source, ks, fs) {
                if callable.is_some()
                    && let Some(frame) = self.local_names.last_mut()
                {
                    let _: bool = frame.insert(local_name.clone());
                }
                self.hir.bindings.push(Binding::new(
                    local_name,
                    BindingSource::FieldAccess {
                        expr: format!("{temp_name}.{prop_key}"),
                    },
                    callable,
                    body_span,
                    node_span,
                ));
            } else {
                let mut nested_names = Vec::new();
                collect_pattern_names(entry, self.source, ks, fs, &mut nested_names);
                for nested_name in nested_names {
                    if callable.is_some()
                        && let Some(frame) = self.local_names.last_mut()
                    {
                        let _: bool = frame.insert(nested_name.clone());
                    }
                    self.hir.bindings.push(opaque_binding(
                        nested_name,
                        callable,
                        body_span,
                        node_span,
                    ));
                }
            }
        });
    }

    /// Whether every `return` statement directly in `body` yields `new this(...)`,
    /// `new ClassName(...)`, or `x instanceof this ? x : new this(...)`.
    fn infer_static_this_return(&self, body: AstNode<'_>, class_name: &str) -> bool {
        let mut returns = Vec::new();
        collect_return_exprs(body, self.ks, &mut returns);
        !returns.is_empty()
            && returns.into_iter().all(|expr| {
                expr.is_some_and(|node| {
                    returns_this_instance(node, class_name, self.source, self.ks, self.fs)
                })
            })
    }

    /// Collects `(var_name, type_name, span)` pairs from `x instanceof T` guards in `cond`
    /// (including `&&` conjunctions).
    fn collect_instanceof(
        &self,
        cond: AstNode<'_>,
        scope: Scope<'_>,
        out: &mut Vec<(String, String, Span)>,
    ) {
        let ks = self.ks;
        let fs = self.fs;
        let inner = unwrap_expr(cond, ks);
        if inner.kind_id() != ks.binary_expression {
            return;
        }
        let (Some(op), left_opt, right_opt) = three_fields(inner, fs.operator, fs.left, fs.right)
        else {
            return;
        };
        let op_kind = op.kind_id();
        if op_kind == ks.op_and {
            if let Some(left) = left_opt {
                self.collect_instanceof(left, scope, out);
            }
            if let Some(right) = right_opt {
                self.collect_instanceof(right, scope, out);
            }
        } else if op_kind == ks.op_instanceof {
            let (Some(left_raw), Some(right_raw)) = (left_opt, right_opt) else {
                return;
            };
            let left = unwrap_expr(left_raw, ks);
            let lk = left.kind_id();
            if lk != ks.identifier && lk != ks.member_expression {
                return;
            }
            let right = unwrap_expr(right_raw, ks);
            let type_name = if right.kind_id() == ks.this_kw {
                self.static_owner(scope.callable)
            } else {
                let text = self.text(right);
                is_dotted_name(text).then(|| text.to_owned())
            };
            if let Some(ty) = type_name {
                out.push((self.text(left).to_owned(), ty, inner.span()));
            }
        } else {
            // Other binary operator.
        }
    }
}

/// Whether `node` awaits its value: an `await_expression`, possibly in parentheses, `!` or
/// `satisfies` ([`unwrap_expr`] strips all of them).
fn awaits(mut node: AstNode<'_>, ks: &TsKindIds) -> bool {
    loop {
        let nk = node.kind_id();
        if nk == ks.await_expression {
            return true;
        }
        if (nk == ks.parenthesized_expression
            || nk == ks.non_null_expression
            || nk == ks.satisfies_expression)
            && let Some(child) = node.named_child(0)
        {
            node = child;
            continue;
        }
        return false;
    }
}

/// Whether a module specifier names a file relative to the importer (`./a`, `../b`, `.`).
fn is_relative_spec(spec: &str) -> bool {
    spec == "." || spec == ".." || spec.starts_with("./") || spec.starts_with("../")
}

/// The smallest span covering both `left` and `right`.
const fn join_spans(left: Span, right: Span) -> Span {
    Span::new(
        if left.start_line < right.start_line {
            left.start_line
        } else {
            right.start_line
        },
        if left.end_line > right.end_line {
            left.end_line
        } else {
            right.end_line
        },
        if left.start_byte < right.start_byte {
            left.start_byte
        } else {
            right.start_byte
        },
        if left.end_byte > right.end_byte {
            left.end_byte
        } else {
            right.end_byte
        },
    )
}

/// Visibility of a class member: `private` and `#name` members are file-private.
fn member_visibility(name: &str, modifiers: &[&str]) -> Visibility {
    if name.starts_with('#') || modifiers.contains(&"private") {
        Visibility::File
    } else if modifiers.contains(&"protected") {
        Visibility::Unknown
    } else {
        Visibility::Public
    }
}

/// A binding whose value is unknown: calling it is an indirect call, never a declared function.
fn opaque_binding(
    name: String,
    callable: Option<usize>,
    scope_span: Span,
    decl_span: Span,
) -> Binding {
    Binding::new(
        name,
        BindingSource::FunctionValue {
            target: "<closure>".to_owned(),
        },
        callable,
        scope_span,
        decl_span,
    )
}

/// Collects the names a destructuring pattern (`{a, b: c, ...rest}`, `[x, y = 1]`) binds.
fn collect_pattern_names(
    node: AstNode<'_>,
    source: &str,
    ks: &TsKindIds,
    fs: &TsFieldIds,
    out: &mut Vec<String>,
) {
    let nk = node.kind_id();
    if nk == ks.identifier || nk == ks.shorthand_property_identifier_pattern {
        out.push(node.text(source).to_owned());
    } else if nk == ks.pair_pattern {
        if let Some(value) = node.child_by_field_id(fs.value) {
            collect_pattern_names(value, source, ks, fs, out);
        }
    } else if nk == ks.assignment_pattern || nk == ks.object_assignment_pattern {
        if let Some(left) = node.child_by_field_id(fs.left) {
            collect_pattern_names(left, source, ks, fs, out);
        }
    } else if nk == ks.object_pattern || nk == ks.array_pattern || nk == ks.rest_pattern {
        for_each_named_child(node, |child| {
            collect_pattern_names(child, source, ks, fs, out);
        });
    } else {
        // Other pattern node.
    }
}

/// Records the argument count of a call or `new` expression (unknown with a spread).
fn with_args(
    site: CallSite,
    node: AstNode<'_>,
    args_opt: Option<AstNode<'_>>,
    ks: &TsKindIds,
) -> CallSite {
    let Some(args) = args_opt else {
        return if node.kind_id() == ks.new_expression {
            site.with_arg_count(0)
        } else {
            site
        };
    };
    if args.kind_id() != ks.arguments
        || any_named_child(args, |arg| arg.kind_id() == ks.spread_element)
    {
        return site;
    }
    match u32::try_from(args.named_child_count()) {
        Ok(count) => site.with_arg_count(count),
        Err(_) => site,
    }
}

/// Flattens nested `A | B | C` union members.
fn collect_union<'tree>(node: AstNode<'tree>, ks: &TsKindIds, out: &mut Vec<AstNode<'tree>>) {
    for_each_named_child(node, |member| {
        if member.kind_id() == ks.union_type {
            collect_union(member, ks, out);
        } else {
            out.push(member);
        }
    });
}

/// Flattens nested `intersection_type` / `parenthesized_type` nodes into their leaf members.
fn collect_intersection<'tree>(
    node: AstNode<'tree>,
    ks: &TsKindIds,
    out: &mut Vec<AstNode<'tree>>,
) {
    let nk = node.kind_id();
    if nk == ks.intersection_type || nk == ks.parenthesized_type {
        for_each_named_child(node, |child| collect_intersection(child, ks, out));
    } else {
        out.push(node);
    }
}

/// Collects type names introduced by `infer T` within `node`.
fn collect_infer_names(node: AstNode<'_>, source: &str, ks: &TsKindIds, out: &mut Vec<String>) {
    if node.kind_id() == ks.infer_type
        && let Some(name) = node.named_child(0)
    {
        out.push(name.text(source).to_owned());
    }
    for_each_named_child(node, |child| collect_infer_names(child, source, ks, out));
}

/// Collects the returned expressions of `return` statements directly inside `node`,
/// without descending into nested functions or classes.
fn collect_return_exprs<'tree>(
    node: AstNode<'tree>,
    ks: &TsKindIds,
    out: &mut Vec<Option<AstNode<'tree>>>,
) {
    let nk = node.kind_id();
    if nk == ks.return_statement {
        out.push(node.named_child(0));
    } else if ks.is_function_value(nk)
        || nk == ks.function_declaration
        || nk == ks.generator_function_declaration
        || nk == ks.class_declaration
        || nk == ks.class
        || nk == ks.method_definition
        || ks.is_walk_leaf(nk)
    {
        // Do not descend into nested callables, classes, or leaves.
    } else {
        for_each_named_child(node, |child| collect_return_exprs(child, ks, out));
    }
}

/// Whether `expr` constructs or narrows to an instance of `this` (`new this(...)` or
/// `x instanceof this ? x : new this(...)`).
fn returns_this_instance(
    expr: AstNode<'_>,
    class_name: &str,
    source: &str,
    ks: &TsKindIds,
    fs: &TsFieldIds,
) -> bool {
    let inner = unwrap_expr(expr, ks);
    let ik = inner.kind_id();
    if ik == ks.new_expression {
        inner
            .child_by_field_id(fs.constructor)
            .is_some_and(|ctor| ctor.kind_id() == ks.this_kw || ctor.text(source) == class_name)
    } else if ik == ks.ternary_expression {
        let (Some(cond_raw), Some(then_raw), Some(alt_raw)) =
            three_fields(inner, fs.condition, fs.consequence, fs.alternative)
        else {
            return false;
        };
        let cond = unwrap_expr(cond_raw, ks);
        let consequence = unwrap_expr(then_raw, ks);
        let alternative = unwrap_expr(alt_raw, ks);
        if cond.kind_id() != ks.binary_expression {
            return false;
        }
        let (Some(op), Some(left_raw), Some(right_raw)) =
            three_fields(cond, fs.operator, fs.left, fs.right)
        else {
            return false;
        };
        let left = unwrap_expr(left_raw, ks);
        let right = unwrap_expr(right_raw, ks);
        op.kind_id() == ks.op_instanceof
            && left.kind_id() == ks.identifier
            && consequence.kind_id() == ks.identifier
            && left.text(source) == consequence.text(source)
            && right.kind_id() == ks.this_kw
            && returns_this_instance(alternative, class_name, source, ks, fs)
    } else {
        false
    }
}

/// Records the nested function `short` of a body, unqualifying a name declared twice.
fn record_nested(
    frame: &mut Vec<(String, Option<String>)>,
    declared: &mut BTreeSet<String>,
    prefix: &str,
    short: String,
) {
    let qualified = (!declared.contains(&short)).then(|| format!("{prefix}.{short}"));
    frame.retain(|(name, _)| *name != short);
    let _: bool = declared.insert(short.clone());
    frame.push((short, qualified));
}

/// The function an `export default` value evaluates to: the value itself, or the function
/// operand of a guard (`supported && function (config) {}`, `ok ? function () {} : null`).
/// Two function operands (`a ? f : g`) name no single function.
fn default_export_function<'tree>(
    node: AstNode<'tree>,
    ks: &TsKindIds,
    fs: &TsFieldIds,
) -> Option<AstNode<'tree>> {
    let value = unwrap_fn(node, ks);
    if ks.is_function_value(value.kind_id()) {
        return Some(value);
    }
    let vk = value.kind_id();
    let operands: Vec<AstNode<'_>> = if vk == ks.binary_expression {
        let (op_opt, right_opt) = two_fields(value, fs.operator, fs.right);
        if op_opt.is_some_and(|op| {
            let ok = op.kind_id();
            ok == ks.op_and || ok == ks.op_or || ok == ks.op_nullish
        }) {
            right_opt.into_iter().collect()
        } else {
            return None;
        }
    } else if vk == ks.ternary_expression {
        let (cons_opt, alt_opt) = two_fields(value, fs.consequence, fs.alternative);
        cons_opt.into_iter().chain(alt_opt).collect()
    } else {
        return None;
    };
    let mut funcs = operands
        .into_iter()
        .filter_map(|operand| default_export_function(operand, ks, fs));
    match (funcs.next(), funcs.next()) {
        (Some(func), None) => Some(func),
        _ => None,
    }
}

/// [`unwrap_expr`], also through casts (`as Fn`, `<Fn>fn`, `fn as unknown as Fn`) when
/// the underlying expression is a function value.
fn unwrap_fn<'tree>(node: AstNode<'tree>, ks: &TsKindIds) -> AstNode<'tree> {
    let inner = unwrap_expr(node, ks);
    let stripped = strip_type_casts(inner, ks);
    if ks.is_function_value(stripped.kind_id()) {
        return stripped;
    }
    inner
}

/// Inserts or merges `(required, is_variadic)` into an arity table keyed by `name`.
fn record_arity(
    map: &mut BTreeMap<String, (usize, bool)>,
    name: String,
    required: usize,
    is_variadic: bool,
) {
    match map.get_mut(&name) {
        Some((min_req, any_var)) => {
            if required < *min_req {
                *min_req = required;
            }
            *any_var = *any_var || is_variadic;
        }
        None => {
            let _prev = map.insert(name, (required, is_variadic));
        }
    }
}

/// Widens a lowered `Callable`'s `optional_params` and `is_variadic` from an external
/// overload/call-signature minimum arity `(min_required, any_variadic)`.
fn widen_callable_arity(callable: &mut Callable, min_required: usize, any_variadic: bool) {
    callable.is_variadic = callable.is_variadic || any_variadic;
    let rest_count = usize::from(callable.is_variadic);
    let non_rest = callable.params.len().saturating_sub(rest_count);
    let widened = u32::try_from(non_rest.saturating_sub(min_required)).unwrap_or(u32::MAX);
    if widened > callable.optional_params {
        callable.optional_params = widened;
    }
}

/// Returns the argument count of `arguments` when it contains no `spread_element`.
fn call_arg_count_opt(args: AstNode<'_>, ks: &TsKindIds) -> Option<usize> {
    if args.kind_id() != ks.arguments
        || any_named_child(args, |arg| arg.kind_id() == ks.spread_element)
    {
        return None;
    }
    let mut count = 0_usize;
    for_each_named_child(args, |arg| {
        if arg.kind_id() != ks.comment {
            count = count.saturating_add(1);
        }
    });
    Some(count)
}

/// Whether a CST parameter type annotation includes `undefined` or `void` (including inside a
/// `union_type` before `type_text` strips nullable members).
fn type_includes_undefined_or_void(node: AstNode<'_>, ks: &TsKindIds, source: &str) -> bool {
    let Some(inner) = unwrap_type_node(node, ks) else {
        return false;
    };
    if inner.kind_id() == ks.union_type {
        let mut members = Vec::new();
        collect_union(inner, ks, &mut members);
        return members
            .iter()
            .any(|member| matches!(member.text(source).trim(), "undefined" | "void"));
    }
    matches!(inner.text(source).trim(), "undefined" | "void")
}

/// Splits `ternary_expression` and logical `binary_expression` (`&&`, `||`, `??`) into their
/// returned branch expressions, stripping casts via [`strip_type_casts`].
fn collect_branch_returns<'tree>(
    expr: AstNode<'tree>,
    ks: &TsKindIds,
    fs: &TsFieldIds,
    out: &mut Vec<AstNode<'tree>>,
) {
    let inner = strip_type_casts(expr, ks);
    let ik = inner.kind_id();
    if ik == ks.ternary_expression {
        let (cons_opt, alt_opt) = two_fields(inner, fs.consequence, fs.alternative);
        if let Some(cons) = cons_opt {
            collect_branch_returns(cons, ks, fs, out);
        }
        if let Some(alt) = alt_opt {
            collect_branch_returns(alt, ks, fs, out);
        }
    } else if ik == ks.binary_expression {
        let (op_opt, left_opt, right_opt) = three_fields(inner, fs.operator, fs.left, fs.right);
        if let Some(op) = op_opt {
            let ok = op.kind_id();
            if ok == ks.op_and {
                if let Some(right) = right_opt {
                    collect_branch_returns(right, ks, fs, out);
                }
                return;
            }
            if ok == ks.op_or || ok == ks.op_nullish {
                if let Some(left) = left_opt {
                    collect_branch_returns(left, ks, fs, out);
                }
                if let Some(right) = right_opt {
                    collect_branch_returns(right, ks, fs, out);
                }
                return;
            }
        }
        out.push(inner);
    } else {
        out.push(inner);
    }
}

/// Strips mapped-type bound variables (`K`, etc.) inside generic type arguments (`Set<K>` ->
/// `"Set"`, `Map<K, V>` -> `"Map<unknown, V>"`), or clears an exact bound-var match.
fn strip_bound_var_in_generics(ty: &str, bound_vars: &[String]) -> String {
    let trimmed = ty.trim();
    if bound_vars.is_empty() || trimmed.is_empty() {
        return trimmed.to_owned();
    }
    if bound_vars.iter().any(|var| var == trimmed) {
        return String::new();
    }
    let Some(open) = trimmed.find('<') else {
        return trimmed.to_owned();
    };
    let Some(close) = trimmed.rfind('>') else {
        return trimmed.to_owned();
    };
    let Some(head) = trimmed.get(..open).map(str::trim) else {
        return trimmed.to_owned();
    };
    let Some(args_str) = trimmed.get(open.saturating_add(1)..close) else {
        return trimmed.to_owned();
    };
    let mut args = Vec::new();
    let mut depth = 0_u32;
    let mut start = 0_usize;
    for (idx, ch) in args_str.char_indices() {
        match ch {
            '<' | '(' | '[' | '{' => depth = depth.saturating_add(1),
            '>' | ')' | ']' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                if let Some(part) = args_str.get(start..idx) {
                    args.push(strip_bound_var_in_generics(part, bound_vars));
                }
                start = idx.saturating_add(1);
            }
            _ => {}
        }
    }
    if let Some(tail) = args_str.get(start..) {
        args.push(strip_bound_var_in_generics(tail, bound_vars));
    }
    if args.iter().all(String::is_empty) {
        head.to_owned()
    } else {
        let formatted: Vec<&str> = args
            .iter()
            .map(|arg| {
                if arg.is_empty() {
                    "unknown"
                } else {
                    arg.as_str()
                }
            })
            .collect();
        format!("{head}<{}>", formatted.join(", "))
    }
}

/// Matches `Object.values(arg0)` or `Object.entries(arg0)` with a single non-spread argument,
/// returning `("values" | "entries", arg0)`.
fn unwrap_object_iter_call<'tree>(
    node: AstNode<'tree>,
    ks: &TsKindIds,
    fs: &TsFieldIds,
    source: &str,
) -> Option<(&'static str, AstNode<'tree>)> {
    let inner = unwrap_expr(node, ks);
    if inner.kind_id() != ks.call_expression {
        return None;
    }
    let (func_raw, args_opt) = two_fields(inner, fs.function, fs.arguments);
    let func = unwrap_expr(func_raw?, ks);
    let method = match func.text(source).trim() {
        "Object.values" => "values",
        "Object.entries" => "entries",
        _ => return None,
    };
    let arg_list = args_opt?;
    let mut single_arg = None;
    let mut count = 0_usize;
    for_each_named_child(arg_list, |arg| {
        if arg.kind_id() != ks.comment {
            count = count.saturating_add(1);
            if single_arg.is_none() {
                single_arg = Some(arg);
            }
        }
    });
    if count != 1 {
        return None;
    }
    let target_arg = single_arg?;
    if target_arg.kind_id() == ks.spread_element {
        return None;
    }
    Some((method, unwrap_expr(target_arg, ks)))
}

/// Matches `<recv>.entries()` with 0 arguments, returning `recv`.
fn unwrap_method_entries_call<'tree>(
    node: AstNode<'tree>,
    ks: &TsKindIds,
    fs: &TsFieldIds,
    source: &str,
) -> Option<AstNode<'tree>> {
    let inner = unwrap_expr(node, ks);
    if inner.kind_id() != ks.call_expression {
        return None;
    }
    let (func_raw, args_opt) = two_fields(inner, fs.function, fs.arguments);
    let func = unwrap_expr(func_raw?, ks);
    if func.kind_id() != ks.member_expression {
        return None;
    }
    let (recv_opt, prop_opt) = two_fields(func, fs.object, fs.property);
    if prop_opt?.text(source) != "entries" {
        return None;
    }
    if let Some(args) = args_opt
        && call_arg_count_opt(args, ks) != Some(0)
    {
        return None;
    }
    recv_opt.map(|recv| unwrap_expr(recv, ks))
}

/// Returns `(pattern, type_annotation)` for the `target_idx`-th formal parameter of `callback`
/// (excluding any `this:` parameter).
fn callback_nth_param_pattern<'tree>(
    callback: AstNode<'tree>,
    target_idx: usize,
    ks: &TsKindIds,
    fs: &TsFieldIds,
) -> Option<(AstNode<'tree>, Option<AstNode<'tree>>)> {
    let list = callback.child_by_field_id(fs.parameters)?;
    let mut idx = 0_usize;
    let mut found = None;
    for_each_named_child(list, |child| {
        if found.is_some() {
            return;
        }
        let ck = child.kind_id();
        if ck != ks.required_parameter && ck != ks.optional_parameter {
            return;
        }
        let (Some(pattern), ty_opt) = two_fields(child, fs.pattern, fs.type_) else {
            return;
        };
        if pattern.kind_id() == ks.this_kw {
            return;
        }
        if idx == target_idx {
            found = Some((pattern, ty_opt));
        }
        idx = idx.saturating_add(1);
    });
    found
}

/// Strips parentheses, `!`, `satisfies`, `as T` and `<T>x` around an expression: the value
/// itself, whatever type it is asserted to have.
fn strip_type_casts<'tree>(mut node: AstNode<'tree>, ks: &TsKindIds) -> AstNode<'tree> {
    loop {
        let nk = node.kind_id();
        let inner = if nk == ks.parenthesized_expression
            || nk == ks.non_null_expression
            || nk == ks.satisfies_expression
            || nk == ks.as_expression
        {
            node.named_child(0)
        } else if ks.type_assertion != 0 && nk == ks.type_assertion {
            node.named_child(1)
        } else {
            None
        };
        match inner {
            Some(child) => node = child,
            None => return node,
        }
    }
}

/// Strips parentheses, `!`, `satisfies`, and `await` around an expression.
fn unwrap_expr<'tree>(mut node: AstNode<'tree>, ks: &TsKindIds) -> AstNode<'tree> {
    loop {
        let nk = node.kind_id();
        if (nk == ks.parenthesized_expression
            || nk == ks.non_null_expression
            || nk == ks.satisfies_expression
            || nk == ks.await_expression)
            && let Some(child) = node.named_child(0)
        {
            node = child;
            continue;
        }
        return node;
    }
}

/// Extracts explicit `key: ident` and shorthand `ident` entries from an object literal that
/// are not overwritten by a later entry, computed key, or spread.
fn extract_object_members(
    object: AstNode<'_>,
    source: &str,
    ks: &TsKindIds,
    fs: &TsFieldIds,
) -> BTreeMap<String, String> {
    let mut members = BTreeMap::new();
    for_each_named_child(object, |member| {
        let mk = member.kind_id();
        if mk == ks.shorthand_property_identifier {
            let prop_name = member.text(source).to_owned();
            drop(members.insert(prop_name.clone(), prop_name));
        } else if mk == ks.pair {
            let (key_opt, val_opt) = two_fields(member, fs.key, fs.value);
            let Some(key_node) = key_opt else {
                members.clear();
                return;
            };
            let kk = key_node.kind_id();
            if kk != ks.property_identifier && kk != ks.identifier {
                members.clear();
                return;
            }
            let prop_key = key_node.text(source).to_owned();
            let ident_val = val_opt
                .map(|val| unwrap_expr(val, ks))
                .filter(|val_node| val_node.kind_id() == ks.identifier);
            if let Some(val_node) = ident_val {
                drop(members.insert(prop_key, val_node.text(source).to_owned()));
            } else {
                drop(members.remove(&prop_key));
            }
        } else if mk == ks.method_definition {
            if let Some(name_node) = member.child_by_field_id(fs.name)
                && (name_node.kind_id() == ks.property_identifier
                    || name_node.kind_id() == ks.identifier)
            {
                drop(members.remove(name_node.text(source)));
            }
        } else if mk == ks.comment {
            // Ignore comments.
        } else {
            members.clear();
        }
    });
    members
}

/// Collects plain identifier (or `this`) targets of `spread_element` children in `object`,
/// in source order, for aliasing (`1` spread) or merging (`2+` spreads).
fn spread_targets(object: AstNode<'_>, source: &str, ks: &TsKindIds) -> Vec<String> {
    let mut out = Vec::new();
    for_each_named_child(object, |child| {
        if child.kind_id() == ks.spread_element
            && let Some(arg) = child.named_child(0).map(|inner| unwrap_expr(inner, ks))
            && (arg.kind_id() == ks.identifier || arg.kind_id() == ks.this_kw)
        {
            out.push(arg.text(source).to_owned());
        }
    });
    out
}

/// Extracts `(property_key, local_name)` from a flat entry of an `object_pattern`
/// (`{ a }`, `{ a: b }`, `{ a = 1 }`, `{ a: b = 1 }`). Returns `None` for nested patterns
/// or rest elements.
fn object_pattern_entry<'src>(
    entry: AstNode<'_>,
    source: &'src str,
    ks: &TsKindIds,
    fs: &TsFieldIds,
) -> Option<(&'src str, String)> {
    let ek = entry.kind_id();
    if ek == ks.shorthand_property_identifier_pattern {
        let key = entry.text(source);
        Some((key, key.to_owned()))
    } else if ek == ks.object_assignment_pattern {
        let left = entry.child_by_field_id(fs.left)?;
        (left.kind_id() == ks.shorthand_property_identifier_pattern).then(|| {
            let key = left.text(source);
            (key, key.to_owned())
        })
    } else if ek == ks.pair_pattern {
        let (key_opt, val_opt) = two_fields(entry, fs.key, fs.value);
        let key_node = key_opt?;
        let kk = key_node.kind_id();
        if kk != ks.property_identifier && kk != ks.identifier {
            return None;
        }
        let val_node = val_opt?;
        let target = if val_node.kind_id() == ks.assignment_pattern {
            val_node.child_by_field_id(fs.left)?
        } else {
            val_node
        };
        (target.kind_id() == ks.identifier)
            .then(|| (key_node.text(source), target.text(source).to_owned()))
    } else {
        None
    }
}

/// Unwraps `type_annotation` / `parenthesized_type` / `readonly_type` wrappers around a type.
fn unwrap_type_node<'tree>(mut node: AstNode<'tree>, ks: &TsKindIds) -> Option<AstNode<'tree>> {
    loop {
        let nk = node.kind_id();
        if nk == ks.type_annotation || nk == ks.parenthesized_type || nk == ks.readonly_type {
            node = node.named_child(0)?;
        } else {
            return Some(node);
        }
    }
}

/// Merges outer and inner type-parameter upper-bound maps (inner shadows outer).
fn merge_bounds(
    outer: &BTreeMap<String, String>,
    inner: &BTreeMap<String, String>,
) -> BTreeMap<String, String> {
    let mut merged = outer.clone();
    for (param_name, bound) in inner {
        drop(merged.insert(param_name.clone(), bound.clone()));
    }
    merged
}

/// Replaces an exact type-parameter name `T` (or `Array<T>`) with its recorded upper bound.
fn substitute_bound(type_name: &str, bounds: &BTreeMap<String, String>) -> String {
    if bounds.is_empty() {
        return type_name.to_owned();
    }
    if let Some(bound) = bounds.get(type_name) {
        return bound.clone();
    }
    if let Some(inner) = type_name
        .strip_prefix("Array<")
        .and_then(|rest| rest.strip_suffix('>'))
        && let Some(bound) = bounds.get(inner)
    {
        return format!("Array<{bound}>");
    }
    type_name.to_owned()
}

/// Substitutes polymorphic `this` return types (`this` or `Wrapper<this>`) with `owner`.
fn substitute_this_type(type_name: &str, owner: &str) -> String {
    if type_name == "this" {
        return owner.to_owned();
    }
    if let Some(inner) = type_name.strip_suffix("<this>") {
        return format!("{inner}<{owner}>");
    }
    type_name.to_owned()
}

/// Whether `name` is a TypeScript/JS built-in container or utility type (not a nominal owner).
fn is_builtin_container(name: &str) -> bool {
    matches!(
        name,
        "Record"
            | "Partial"
            | "Required"
            | "Readonly"
            | "Pick"
            | "Omit"
            | "NonNullable"
            | "ReturnType"
            | "Parameters"
            | "Array"
            | "ReadonlyArray"
            | "Map"
            | "Set"
            | "WeakMap"
            | "WeakSet"
            | "Promise"
            | "Object"
            | "Function"
    )
}

/// Extracts the value type `V` from `Map<K, V>` or `WeakMap<K, V>` (respecting nested `<>`).
fn extract_map_value_type(ty: &str) -> Option<String> {
    let trimmed = ty.trim();
    let rest = trimmed
        .strip_prefix("Map<")
        .or_else(|| trimmed.strip_prefix("WeakMap<"))?
        .strip_suffix('>')?;
    let mut depth = 0_u32;
    for (idx, ch) in rest.char_indices() {
        match ch {
            '<' | '(' | '[' | '{' => depth = depth.saturating_add(1),
            '>' | ')' | ']' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                let val = rest.get(idx.saturating_add(1)..)?.trim();
                return (!val.is_empty()).then(|| val.to_owned());
            }
            _ => {}
        }
    }
    None
}

/// Whether `type_name` is a concrete non-top/non-bottom TypeScript type name.
fn is_concrete_type_name(type_name: &str) -> bool {
    let trimmed = type_name.trim();
    !trimmed.is_empty()
        && !matches!(
            trimmed,
            "any" | "unknown" | "never" | "const" | "void" | "undefined" | "null"
        )
}

/// For `Owner.prototype.prop` or `Owner.prototype[expr]`, returns `"Owner"`.
fn prototype_owner<'src>(
    left: AstNode<'_>,
    source: &'src str,
    ks: &TsKindIds,
    fs: &TsFieldIds,
) -> Option<&'src str> {
    let lk = left.kind_id();
    if lk != ks.subscript_expression && lk != ks.member_expression {
        return None;
    }
    let proto_expr = unwrap_expr(left.child_by_field_id(fs.object)?, ks);
    if proto_expr.kind_id() != ks.member_expression {
        return None;
    }
    let (owner_raw, prop_opt) = two_fields(proto_expr, fs.object, fs.property);
    let prop = prop_opt?;
    if prop.text(source) != "prototype" {
        return None;
    }
    let owner = unwrap_expr(owner_raw?, ks);
    (owner.kind_id() == ks.identifier).then(|| owner.text(source))
}

/// For `Owner.prototype.prop` (a `member_expression`), returns `("Owner", "prop")`.
fn prototype_dot_member<'src>(
    left: AstNode<'_>,
    source: &'src str,
    ks: &TsKindIds,
    fs: &TsFieldIds,
) -> Option<(&'src str, String)> {
    let inner = unwrap_expr(left, ks);
    if inner.kind_id() != ks.member_expression {
        return None;
    }
    let owner = prototype_owner(inner, source, ks, fs)?;
    let prop = inner.child_by_field_id(fs.property)?;
    let pk = prop.kind_id();
    if pk != ks.property_identifier && pk != ks.identifier {
        return None;
    }
    Some((owner, prop.text(source).to_owned()))
}

/// Whether `text` is a plain dotted name (`Base`, `ns.Base`).
fn is_dotted_name(text: &str) -> bool {
    !text.is_empty()
        && text.split('.').all(|seg| {
            !seg.is_empty()
                && seg
                    .chars()
                    .all(|ch| ch.is_alphanumeric() || ch == '_' || ch == '$')
        })
}

/// Strips the quotes of a string literal.
fn unquote(text: &str) -> String {
    text.trim_matches(|ch| ch == '"' || ch == '\'' || ch == '`')
        .to_owned()
}

#[cfg(test)]
mod tests {
    use uhdiff_hir::hir::{BindingSource, CallableKind, TypeKind, Visibility};

    use super::file;

    #[test]
    fn extracts_ts_imports_classes_interfaces_bindings_and_calls() {
        let source = concat!(
            "import { Store as S } from './store';\n",
            "interface Runner { run(): void; }\n",
            "export class Server<T> {\n",
            "    store: S;\n",
            "    constructor(store: S) { this.store = store; }\n",
            "    run(items: Item[]): void {\n",
            "        const client = new Client();\n",
            "        for (const item of items) {\n",
            "            client.send<T>(item);\n",
            "        }\n",
            "    }\n",
            "}\n",
        );

        let hir = file(source).expect("valid TS should extract");

        assert_eq!(hir.imports.len(), 1);
        assert_eq!(hir.imports[0].path, "./store");
        assert_eq!(hir.imports[0].symbol.as_deref(), Some("Store"));
        assert_eq!(hir.imports[0].alias.as_deref(), Some("S"));

        assert_eq!(hir.types.len(), 2);
        assert_eq!(hir.types[0].kind, TypeKind::Interface);
        assert_eq!(hir.types[1].kind, TypeKind::Class);
        assert_eq!(hir.types[1].type_params, ["T"]);

        // The class's constructor and method, then the interface's `run` declaration.
        assert_eq!(hir.callables.len(), 3);
        assert_eq!(hir.callables[0].kind, CallableKind::Constructor);
        assert_eq!(hir.callables[1].kind, CallableKind::Method);
        assert_eq!(hir.callables[2].owner_type.as_deref(), Some("Runner"));
        assert!(!hir.callables[2].has_body);

        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "client"
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "Client".to_owned(),
                    }
        }));
        let send = hir
            .calls
            .iter()
            .find(|call| call.callee == "send")
            .expect("generic TS call");
        assert_eq!(send.type_args, ["T"]);
        assert_eq!(send.arg_count, Some(1));
    }

    #[test]
    fn lowers_members_arity_visibility_and_function_values() {
        let source = concat!(
            "export class A extends Base implements I {\n",
            "  static make(a: number, b?: string, ...rest: number[]): A { return new A(1); }\n",
            "  private p(x = 1, y = 2) {}\n",
            "  #q() { super.p(); super.other(); }\n",
            "  get size(): number { return this.#n; }\n",
            "  handler = (ev) => ev();\n",
            "  constructor(private readonly dep: Dep) { super(dep); }\n",
            "}\n",
            "export const isObject = (value: unknown): boolean => helper(value);\n",
            "function helper(value: unknown, cb: () => void) { cb(); }\n",
            "type Hook = (x: number) => Promise<void>;\n",
            "type Opts = { retry?: Readonly<RetryOptions> | undefined; run(): void };\n",
        );
        let hir = file(source).expect("valid TS should extract");
        let get = |name: &str| {
            hir.callables
                .iter()
                .find(|callable| callable.name == name)
                .unwrap_or_else(|| panic!("{name} missing"))
        };
        let make = get("make");
        assert!(make.is_static);
        assert!(make.is_variadic);
        assert_eq!(make.optional_params, 1);
        assert_eq!(get("p").optional_params, 2);
        assert_eq!(get("p").visibility, Visibility::File);
        assert_eq!(get("#q").visibility, Visibility::File);
        assert!(get("size").is_property);
        assert_eq!(get("handler").kind, CallableKind::Method);
        assert_eq!(get("constructor").kind, CallableKind::Constructor);
        assert_eq!(get("isObject").visibility, Visibility::Public);
        assert_eq!(get("helper").visibility, Visibility::File);

        let class = hir.types.iter().find(|ty| ty.name == "A").expect("class A");
        let field_types: Vec<(Option<&str>, &str)> = class
            .fields
            .iter()
            .map(|field| (field.name.as_deref(), field.type_name.as_str()))
            .collect();
        assert!(field_types.contains(&(None, "Base")), "{field_types:?}");
        assert!(field_types.contains(&(None, "I")), "{field_types:?}");
        assert!(
            field_types.contains(&(Some("dep"), "Dep")),
            "{field_types:?}"
        );

        let super_calls: Vec<(Option<&str>, &str)> = hir
            .calls
            .iter()
            .filter(|call| !call.is_property_access)
            .map(|call| (call.qualifier.as_deref(), call.callee.as_str()))
            .collect();
        assert!(
            super_calls.contains(&(Some("Base"), "p")),
            "{super_calls:?}"
        );
        assert!(
            super_calls.contains(&(Some("super"), "other")),
            "{super_calls:?}"
        );
        assert!(super_calls.contains(&(None, "Base")), "{super_calls:?}");
        assert!(
            hir.calls
                .iter()
                .any(|call| call.is_property_access && call.callee == "#n")
        );

        let hook = hir.types.iter().find(|ty| ty.name == "Hook").expect("Hook");
        assert_eq!(
            hook.alias_target.as_deref(),
            Some("func(x: number) Promise<void>")
        );
        let opts = hir.types.iter().find(|ty| ty.name == "Opts").expect("Opts");
        assert_eq!(opts.kind, TypeKind::Interface);
        assert_eq!(opts.fields[0].type_name, "RetryOptions");
        assert_eq!(opts.methods, ["run"]);
    }

    #[test]
    fn lowers_re_exports_and_require() {
        let source = concat!(
            "export {a as b, c} from './z';\n",
            "export * as ns from './y';\n",
            "const {d, e: f} = require('./w');\n",
            "import * as path from 'node:path';\n",
        );
        let hir = file(source).expect("valid TS should extract");
        let imports: Vec<(&str, Option<&str>, Option<&str>, bool)> = hir
            .imports
            .iter()
            .map(|import| {
                (
                    import.path.as_str(),
                    import.symbol.as_deref(),
                    import.alias.as_deref(),
                    import.is_glob,
                )
            })
            .collect();
        assert_eq!(
            imports,
            [
                ("./z", Some("a"), Some("b"), false),
                ("./z", Some("c"), None, false),
                ("./y", None, Some("ns"), false),
                ("./w", Some("d"), None, false),
                ("./w", Some("e"), Some("f"), false),
                // A Node built-in is one module with or without the `node:` scheme.
                ("path", None, Some("path"), false),
            ]
        );
    }

    #[test]
    fn a_const_naming_a_function_through_casts_is_that_function() {
        let source = concat!(
            "type Pub = (n: number) => number\n",
            "const impl = (n: number) => n + 1\n",
            "export const pub = impl as unknown as Pub\n",
            "export const same = impl\n",
            "export const value = other as unknown as Pub\n",
        );
        let hir = file(source).expect("valid TS should extract");
        let aliases: Vec<(&str, &str)> = hir
            .bindings
            .iter()
            .filter_map(|binding| {
                if let BindingSource::FunctionValue { target } = &binding.source {
                    Some((binding.name.as_str(), target.as_str()))
                } else {
                    None
                }
            })
            .collect();
        assert_eq!(aliases, [("pub", "impl"), ("same", "impl")]);
    }

    #[test]
    fn nested_functions_are_qualified_callables_that_capture_outer_bindings() {
        let source = concat!(
            "function helper() { return 1; }\n",
            "export function outer(c: Client) {\n",
            "  const inner = (): number => helper() + c.run();\n",
            "  function decl() { return inner(); }\n",
            "  return inner() + decl();\n",
            "}\n",
            "export class K {\n",
            "  m() { const go = () => this.n(); go(); }\n",
            "  n() {}\n",
            "}\n",
        );
        let hir = file(source).expect("valid TS should extract");
        let names: Vec<(&str, Option<&str>)> = hir
            .callables
            .iter()
            .map(|callable| (callable.name.as_str(), callable.owner_type.as_deref()))
            .collect();
        assert_eq!(
            names,
            [
                ("helper", None),
                ("outer", None),
                ("outer.inner", None),
                ("outer.decl", None),
                ("m", Some("K")),
                ("m.go", Some("K")),
                ("n", Some("K")),
            ]
        );
        let callees = |idx: usize| -> Vec<&str> {
            hir.calls
                .iter()
                .filter(|call| call.enclosing_callable == Some(idx))
                .map(|call| call.callee.as_str())
                .collect()
        };
        assert_eq!(callees(1), ["outer.inner", "outer.decl"]);
        assert_eq!(callees(2), ["helper", "run"]);
        assert_eq!(callees(3), ["outer.inner"]);
        assert_eq!(callees(4), ["m.go"]);
        assert_eq!(callees(5), ["n"]);
        // `inner` sees `outer`'s parameter; the arrow `go` sees `m`'s `this`.
        assert!(
            hir.bindings
                .iter()
                .any(|binding| { binding.name == "c" && binding.enclosing_callable == Some(2) })
        );
        assert!(
            hir.bindings
                .iter()
                .any(|binding| { binding.name == "this" && binding.enclosing_callable == Some(5) })
        );
        assert!(!hir.bindings.iter().any(|binding| binding.name == "inner"));
    }

    #[test]
    fn lowers_cast_and_guarded_function_values_ambient_classes_and_namespaces() {
        let source = concat!(
            "export const wrapped = ((x: number) => impl(x)) as Fn;\n",
            "export default supported && function adapter(config) { return helper(); };\n",
            "declare class AErr extends Error { code?: string; o?: ns.Opts; a?: ns.AErr; }\n",
            "declare namespace ns { interface Opts { e: AErr; } type AErr = Opts; }\n",
            "declare module 'pkg' { interface Augmented {} }\n",
        );
        let hir = file(source).expect("valid TS should extract");
        let callables: Vec<&str> = hir
            .callables
            .iter()
            .map(|callable| callable.name.as_str())
            .collect();
        assert_eq!(callables, ["wrapped", "default"]);
        let types: Vec<(&str, TypeKind)> = hir
            .types
            .iter()
            .map(|decl| (decl.name.as_str(), decl.kind))
            .collect();
        assert_eq!(
            types,
            [("AErr", TypeKind::Class), ("Opts", TypeKind::Interface)]
        );
        // `ns.Opts` names the namespace member lowered as `Opts`; `ns.AErr` has no node.
        let refs: Vec<&str> = hir.types[0]
            .fields
            .iter()
            .map(|field| field.type_name.as_str())
            .collect();
        assert!(refs.contains(&"Opts"), "{refs:?}");
        assert!(refs.contains(&"ns.AErr"), "{refs:?}");
    }

    #[test]
    fn new_this_in_a_static_method_constructs_the_class() {
        let source = concat!(
            "class H {\n",
            "  static from(t) { const c = new this(t); return c; }\n",
            "  inst() { return new this(); }\n",
            "}\n",
        );
        let hir = file(source).expect("valid TS should extract");
        let sites: Vec<(&str, bool, u32)> = hir
            .calls
            .iter()
            .map(|call| {
                (
                    call.callee.as_str(),
                    call.constructs_this_class,
                    call.span.start_line,
                )
            })
            .collect();
        assert_eq!(sites, [("H", true, 2)]);
        let computed = hir
            .bindings
            .iter()
            .find(|binding| binding.name == "c")
            .map(|binding| &binding.source);
        assert!(
            matches!(computed, Some(BindingSource::ExplicitType { type_name }) if type_name == "H"),
            "{computed:?}"
        );
    }

    #[test]
    fn records_the_entries_of_a_default_exported_object() {
        let source = concat!(
            "function findKey() {}\n",
            "function hasOwnProperty() {}\n",
            "export default {\n",
            "  findKey,\n",
            "  hasOwnProp: hasOwnProperty,\n",
            "  z: () => 1,\n",
            "  m() {},\n",
            "  'quoted': 2,\n",
            "  ...more,\n",
            "  [computed]: findKey,\n",
            "};\n",
        );
        let hir = file(source).expect("valid TS should extract");
        let entries: Vec<(Option<&str>, Option<&str>)> = hir
            .default_export_members
            .iter()
            .map(|member| (member.key.as_deref(), member.value.as_deref()))
            .collect();
        assert_eq!(
            entries,
            [
                (Some("findKey"), Some("findKey")),
                (Some("hasOwnProp"), Some("hasOwnProperty")),
                (Some("z"), Some("default.z")),
                (Some("m"), Some("default.m")),
                (Some("quoted"), None),
                (None, None),
                (None, Some("findKey")),
            ]
        );
        let exported: Vec<(&str, Visibility)> = hir
            .callables
            .iter()
            .map(|callable| (callable.name.as_str(), callable.visibility))
            .collect();
        assert!(
            exported.contains(&("hasOwnProperty", Visibility::Public)),
            "{exported:?}"
        );
    }

    #[test]
    fn walks_parameter_defaults_and_subscript_assignment_targets() {
        let source = concat!(
            "export class K {\n",
            "  get req(): number { return 1; }\n",
            "  a(x: number = this.req): number { return x; }\n",
            "}\n",
            "export function put(self, k, v) { self[slot(k)] = v; }\n",
        );
        let hir = file(source).expect("valid TS should extract");
        let a_idx = hir
            .callables
            .iter()
            .position(|callable| callable.name == "a");
        assert!(
            hir.calls
                .iter()
                .any(|call| { call.callee == "req" && call.enclosing_callable == a_idx })
        );
        assert!(hir.calls.iter().any(|call| call.callee == "slot"));
    }

    #[test]
    fn lowers_module_level_object_members_and_named_callbacks() {
        let source = concat!(
            "const cookies = { read(name) { return decode(name); }, write: (v) => enc(v) };\n",
            "export default { list: [function first() { a(); }], nested: { go() { b(); } } };\n",
            "validators.transitional = function transitional() { c(); };\n",
            "forEach(xs, function each() { d(); });\n",
            "forEach(xs, () => e());\n",
            "const rows = [{ verify() { f(); } }];\n",
        );
        let hir = file(source).expect("valid TS should extract");
        let callables: Vec<(Option<&str>, &str)> = hir
            .callables
            .iter()
            .map(|callable| (callable.owner_type.as_deref(), callable.name.as_str()))
            .collect();
        // `cookies` is an object of methods (a type); the module's own top-level code (the
        // `forEach` calls and the calls of the inline callbacks and the array's object
        // method) runs in `module_init`.
        assert_eq!(
            callables,
            [
                (Some("cookies"), "read"),
                (Some("cookies"), "write"),
                (None, "default.list"),
                (None, "default.nested.go"),
                (None, "validators.transitional"),
                (None, "each"),
                (None, "module-init"),
            ]
        );
        let callers: Vec<(&str, Option<usize>)> = hir
            .calls
            .iter()
            .map(|call| (call.callee.as_str(), call.enclosing_callable))
            .collect();
        assert!(callers.contains(&("decode", Some(0))), "{callers:?}");
        assert!(callers.contains(&("d", Some(5))), "{callers:?}");
        assert!(callers.contains(&("forEach", Some(6))), "{callers:?}");
        assert!(callers.contains(&("e", Some(6))), "{callers:?}");
        assert!(callers.contains(&("f", Some(6))), "{callers:?}");
        assert!(
            !callers.iter().any(|(_, owner)| owner.is_none()),
            "{callers:?}"
        );
    }

    #[test]
    fn javascript_parameters_are_all_optional() {
        let source = "function f(a, b, c) { return a; }\nclass E { constructor(m, c) {} }\n";
        let js = super::js_file(source, false).expect("valid JS should extract");
        let js_optional: Vec<u32> = js
            .callables
            .iter()
            .map(|callable| callable.optional_params)
            .collect();
        assert_eq!(js_optional, [3, 2]);
        let ts = file(source).expect("valid TS should extract");
        let ts_optional: Vec<u32> = ts
            .callables
            .iter()
            .map(|callable| callable.optional_params)
            .collect();
        assert_eq!(ts_optional, [0, 0]);
    }

    #[test]
    fn collects_keyof_mapped_and_conditional_type_refs_skipping_infer() {
        let source = concat!(
            "type StoreMutatorId = keyof StoreMutators<unknown>;\n",
            "type Registry = { [K in keyof KyOptions]-?: true };\n",
            "type ExtractState<S> = S extends { getState: () => infer T } ? T : Fallback;\n",
            "interface Mgr<V> { use: V extends Resp ? RespUse<V> : ReqUse<V>; }\n",
        );
        let hir = file(source).expect("valid TS should extract");
        let refs_of = |name: &str| -> Vec<&str> {
            hir.types
                .iter()
                .find(|ty| ty.name == name)
                .map_or_default(|ty| {
                    ty.fields
                        .iter()
                        .map(|field| field.type_name.as_str())
                        .collect()
                })
        };
        assert!(refs_of("StoreMutatorId").contains(&"StoreMutators"));
        assert!(refs_of("Registry").contains(&"KyOptions"));
        let extract = refs_of("ExtractState");
        assert!(extract.contains(&"Fallback"), "{extract:?}");
        assert!(!extract.contains(&"T"), "{extract:?}");
        let mgr = refs_of("Mgr");
        assert!(mgr.contains(&"Resp"), "{mgr:?}");
        assert!(mgr.contains(&"RespUse"), "{mgr:?}");
        assert!(mgr.contains(&"ReqUse"), "{mgr:?}");
    }

    #[test]
    fn lowers_default_export_object_public_this_alias_instanceof_and_static_return() {
        let source = concat!(
            "export default { isReady() { return true; } };\n",
            "class Headers {\n",
            "  constructor() { const selfRef = this; selfRef.run(); }\n",
            "  run() {}\n",
            "  static from(thing) { return thing instanceof this ? thing : new this(thing); }\n",
            "}\n",
            "function inspect(source) {\n",
            "  if (source instanceof Headers) { source.run(); }\n",
            "}\n",
        );
        let hir = file(source).expect("valid TS should extract");
        let is_ready = hir
            .callables
            .iter()
            .find(|callable| callable.name == "default.isReady")
            .expect("default.isReady");
        assert_eq!(is_ready.visibility, Visibility::Public);
        let from_method = hir
            .callables
            .iter()
            .find(|callable| callable.name == "from")
            .expect("Headers.from");
        assert_eq!(from_method.return_types, ["Headers"]);
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "selfRef"
                && binding.source
                    == BindingSource::Alias {
                        target: "this".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "source"
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "Headers".to_owned(),
                    }
        }));
    }

    #[test]
    fn rewrites_object_member_aliases_single_spreads_and_unwrapped_receivers() {
        let source = concat!(
            "import * as _schemas from './schemas.js';\n",
            "import * as _checks from './checks.js';\n",
            "import * as _iso from './iso.js';\n",
            "const z = { ..._schemas, ..._checks, iso: _iso };\n",
            "const api = { run: doRun };\n",
            "function doRun() {}\n",
            "async function useAll(base: Params) {\n",
            "  z.iso.datetime();\n",
            "  api.run();\n",
            "  const params = { ...base, extra: 1 };\n",
            "  const client = await getClient();\n",
            "  client!.send();\n",
            "  return params;\n",
            "}\n",
            "function shadowed(z: Other) {\n",
            "  z.iso.datetime();\n",
            "}\n",
        );
        let hir = file(source).expect("valid TS should extract");
        let use_all = hir
            .callables
            .iter()
            .position(|callable| callable.name == "useAll");
        let shadowed = hir
            .callables
            .iter()
            .position(|callable| callable.name == "shadowed");
        let calls_in = |idx: Option<usize>| -> Vec<(Option<&str>, &str)> {
            hir.calls
                .iter()
                .filter(|call| !call.is_property_access && call.enclosing_callable == idx)
                .map(|call| (call.qualifier.as_deref(), call.callee.as_str()))
                .collect()
        };
        let main_calls = calls_in(use_all);
        assert!(
            main_calls.contains(&(Some("_iso"), "datetime")),
            "{main_calls:?}"
        );
        assert!(main_calls.contains(&(None, "doRun")), "{main_calls:?}");
        assert!(
            main_calls.contains(&(Some("client"), "send")),
            "{main_calls:?}"
        );
        let shadowed_calls = calls_in(shadowed);
        assert!(
            shadowed_calls.contains(&(Some("z.iso"), "datetime")),
            "{shadowed_calls:?}"
        );
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "params"
                && binding.source
                    == BindingSource::Alias {
                        target: "base".to_owned(),
                    }
        }));
        // `await getClient()` is what the returned promise resolves to.
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "client"
                && binding.source
                    == BindingSource::CollectionElem {
                        collection: "getClient()".to_owned(),
                    }
        }));
    }

    #[test]
    fn specializes_generic_extends_destructures_and_rewrites_casts_and_aliases() {
        let source = concat!(
            "class ParseStatus { dirty() {} }\n",
            "interface BoxDef<T> { inner: T; }\n",
            "abstract class Base<Out, Def> {\n",
            "  readonly _def!: Def;\n",
            "  prep(): { status: ParseStatus; label: string } { return { status: new ParseStatus(), label: '' }; }\n",
            "}\n",
            "class Sub<T> extends Base<string, BoxDef<T>> {\n",
            "  augment = this.extend;\n",
            "  extend() {}\n",
            "  min(): this { return this; }\n",
            "  static create = makeSub;\n",
            "  run() {\n",
            "    const { status } = this.prep();\n",
            "    const { inner } = this._def;\n",
            "    status.dirty();\n",
            "    this.augment();\n",
            "    Sub.create();\n",
            "    (inner as unknown as Sub<T>).extend();\n",
            "  }\n",
            "}\n",
            "function makeSub(): Sub<string> { return new Sub(); }\n",
            "export function literal(val: string, opts?: string): void;\n",
            "export function literal(val: any, opts: any) {}\n",
            "const makeAlias = Sub.create;\n",
            "const runAlias = () => makeAlias().min();\n",
        );
        let hir = file(source).expect("valid TS should extract");

        let sub_type = hir.types.iter().find(|ty| ty.name == "Sub").expect("Sub");
        assert!(
            sub_type.fields.iter().any(
                |field| field.name.as_deref() == Some("_def") && field.type_name == "BoxDef<T>"
            ),
            "{:?}",
            sub_type.fields
        );
        let min_fn = hir
            .callables
            .iter()
            .find(|callable| callable.name == "min")
            .expect("Sub.min");
        assert_eq!(min_fn.return_types, ["Sub"]);

        let literal_fn = hir
            .callables
            .iter()
            .find(|callable| callable.name == "literal")
            .expect("literal");
        assert_eq!(literal_fn.optional_params, 1);

        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "status"
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "ParseStatus".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "inner"
                && binding.source
                    == BindingSource::FieldAccess {
                        expr: "this._def.inner".to_owned(),
                    }
        }));

        let call_pairs: Vec<(Option<&str>, &str)> = hir
            .calls
            .iter()
            .filter(|call| !call.is_property_access)
            .map(|call| (call.qualifier.as_deref(), call.callee.as_str()))
            .collect();
        assert!(
            call_pairs.contains(&(Some("this"), "extend")),
            "{call_pairs:?}"
        );
        assert!(call_pairs.contains(&(None, "makeSub")), "{call_pairs:?}");
        assert!(
            call_pairs.contains(&(Some("Sub<T>"), "extend")),
            "{call_pairs:?}"
        );
        assert!(
            call_pairs.contains(&(Some("Sub.create()"), "min")),
            "{call_pairs:?}"
        );
    }

    #[test]
    fn lowers_ctor_object_fields_prototype_this_array_map_and_call_arg_objects() {
        let source = concat!(
            "class Manager { forEach() {} }\n",
            "class Client {\n",
            "  constructor() {\n",
            "    this.hooks = { req: new Manager() };\n",
            "  }\n",
            "  run() { this.hooks.req.forEach(); }\n",
            "  request() {}\n",
            "}\n",
            "function attach(method) {\n",
            "  Client.prototype[method] = function () { return this.request(); };\n",
            "}\n",
            "class Part { encode() {} }\n",
            "function stream(entries) {\n",
            "  const parts = Array.from(entries).map((item) => {\n",
            "    const part = new Part(item);\n",
            "    return part;\n",
            "  });\n",
            "  for (const part of parts) { part.encode(); }\n",
            "}\n",
            "const Wrapper = makeCtor('Wrapper', () => {}, { helper() { return go(); } });\n",
        );
        let hir = file(source).expect("valid TS should extract");

        let call_pairs: Vec<(Option<&str>, &str)> = hir
            .calls
            .iter()
            .filter(|call| !call.is_property_access)
            .map(|call| (call.qualifier.as_deref(), call.callee.as_str()))
            .collect();
        assert!(
            call_pairs.contains(&(Some("Manager"), "forEach")),
            "{call_pairs:?}"
        );

        let attach_idx = hir
            .callables
            .iter()
            .position(|callable| callable.name == "attach");
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "this"
                && binding.enclosing_callable == attach_idx
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "Client".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "parts"
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "Array<Part>".to_owned(),
                    }
        }));
        assert!(
            hir.callables
                .iter()
                .any(|callable| callable.name == "Wrapper.helper")
        );
    }

    #[test]
    fn lowers_factory_object_methods_with_this_and_contextual_interface_types() {
        let source = concat!(
            "interface Registry { add(item: unknown): void; get(item: unknown): unknown; }\n",
            "interface Schema {\n",
            "  check(): this;\n",
            "  clone(): this;\n",
            "  register<R extends Registry>(reg: R): this;\n",
            "}\n",
            "interface StringSchema extends Schema { email(): this; }\n",
            "const Schema = makeCtor<Schema>('Schema', () => {}, {\n",
            "  check() { return this.clone(); },\n",
            "  clone() { return this; },\n",
            "  register(reg) { reg.add(this); return this; },\n",
            "});\n",
            "const StringSchema = makeCtor<StringSchema>('StringSchema', () => {}, {\n",
            "  email() { return this.check(); },\n",
            "});\n",
        );
        let hir = file(source).expect("valid TS should extract");

        let check_method = hir
            .callables
            .iter()
            .find(|callable| {
                callable.name == "check" && callable.owner_type.as_deref() == Some("Schema")
            })
            .expect("Schema.check method");
        assert_eq!(check_method.kind, CallableKind::Method);
        assert_eq!(check_method.visibility, Visibility::Public);
        assert_eq!(check_method.return_types, ["Schema"]);

        let reg_method_idx = hir
            .callables
            .iter()
            .position(|callable| {
                callable.name == "register" && callable.owner_type.as_deref() == Some("Schema")
            })
            .expect("Schema.register method");
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "reg"
                && binding.enclosing_callable == Some(reg_method_idx)
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "Registry".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "this"
                && binding.enclosing_callable == Some(reg_method_idx)
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "Schema".to_owned(),
                    }
        }));

        let email_idx = hir
            .callables
            .iter()
            .position(|callable| {
                callable.name == "email" && callable.owner_type.as_deref() == Some("StringSchema")
            })
            .expect("StringSchema.email method");
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "this"
                && binding.enclosing_callable == Some(email_idx)
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "StringSchema".to_owned(),
                    }
        }));
    }

    #[test]
    fn lowers_type_param_bounds_inline_objects_collection_callbacks_and_aliased_exports() {
        let source = concat!(
            "interface Registry { get(item: unknown): unknown; }\n",
            "interface Schema { check(): this; }\n",
            "type RawShape = { [k: string]: Schema };\n",
            "type UnionOpts = Readonly<[Schema, ...Schema[]]>;\n",
            "interface Def<T extends Schema = Schema> { inner: T; }\n",
            "interface Ctx { external?: { registry: Registry } | undefined; }\n",
            "function guard(opts: { keySchema?: Schema | undefined }, items: Schema[], shape: RawShape) {\n",
            "  const first = shape['a'];\n",
            "  first.check();\n",
            "  return items.map((item) => item.check());\n",
            "}\n",
            "export function _null() {}\n",
            "export { _null as null };\n",
        );
        let hir = file(source).expect("valid TS should extract");

        let def_ty = hir.types.iter().find(|ty| ty.name == "Def").expect("Def");
        assert!(
            def_ty
                .fields
                .iter()
                .any(|field| field.name.as_deref() == Some("inner") && field.type_name == "Schema"),
            "{:?}",
            def_ty.fields
        );
        let raw_shape = hir
            .types
            .iter()
            .find(|ty| ty.name == "RawShape")
            .expect("RawShape");
        assert_eq!(raw_shape.kind, TypeKind::Alias);
        assert_eq!(raw_shape.alias_target.as_deref(), Some("map[string]Schema"));
        let union_opts = hir
            .types
            .iter()
            .find(|ty| ty.name == "UnionOpts")
            .expect("UnionOpts");
        assert_eq!(union_opts.kind, TypeKind::Alias);
        assert_eq!(union_opts.alias_target.as_deref(), Some("[]Schema"));

        let ctx_ext = hir
            .types
            .iter()
            .find(|ty| ty.name == "Ctx.external")
            .expect("Ctx.external synthetic interface");
        assert!(ctx_ext.fields.iter().any(|field| {
            field.name.as_deref() == Some("registry") && field.type_name == "Registry"
        }));
        let guard_opts = hir
            .types
            .iter()
            .find(|ty| ty.name == "guard.opts")
            .expect("guard.opts synthetic interface");
        assert!(guard_opts.fields.iter().any(|field| {
            field.name.as_deref() == Some("keySchema") && field.type_name == "Schema"
        }));

        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "first"
                && binding.source
                    == BindingSource::CollectionElem {
                        collection: "shape".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "item"
                && binding.source
                    == BindingSource::CollectionElem {
                        collection: "items".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "null"
                && binding.enclosing_callable.is_none()
                && binding.source
                    == BindingSource::FunctionValue {
                        target: "_null".to_owned(),
                    }
        }));
    }

    #[test]
    fn normalizes_generic_array_args_mapped_types_and_curried_call_signatures() {
        let source = concat!(
            "interface Todo { id: number; }\n",
            "class Box<T> { value!: T; }\n",
            "function useBox(b: Box<Todo[]>, m: Map<string, Todo[]>, r: Box<readonly Todo[]>) {}\n",
            "interface Events { ready: () => void; }\n",
            "type EventMap = { [K in keyof Events]: Set<Events[K]> };\n",
            "type Mirror<T> = { [K in keyof T]: T[K] };\n",
            "type Create = {\n",
            "  <T>(init: () => T): () => T;\n",
            "  <T>(): (init: () => T) => () => T;\n",
            "};\n",
            "const impl = <T>(init: () => T) => {\n",
            "  function useStore() { return init(); }\n",
            "  return useStore;\n",
            "};\n",
            "export const create = (<T>(init: (() => T) | undefined) => (init ? impl(init) : impl)) as Create;\n",
            "export function run() {\n",
            "  const s1 = create(() => ({ a: 1 }));\n",
            "  const s2 = create<{ a: number }>()(() => ({ a: 1 }));\n",
            "  return [s1, s2];\n",
            "}\n",
            "export {};\n",
            "declare global {\n",
            "  interface Window { extraTrack(): void; }\n",
            "}\n",
        );
        let hir = file(source).expect("valid TS should extract");

        let use_box = hir
            .callables
            .iter()
            .find(|callable| callable.name == "useBox")
            .expect("useBox");
        assert_eq!(use_box.params[0].type_name, "Box<Array<Todo>>");
        assert_eq!(use_box.params[1].type_name, "Map<string, Array<Todo>>");
        assert_eq!(use_box.params[2].type_name, "Box<Array<Todo>>");

        let event_map = hir
            .types
            .iter()
            .find(|ty| ty.name == "EventMap")
            .expect("EventMap");
        assert_eq!(event_map.kind, TypeKind::Alias);
        assert_eq!(event_map.alias_target.as_deref(), Some("map[string]Set"));

        let mirror = hir
            .types
            .iter()
            .find(|ty| ty.name == "Mirror")
            .expect("Mirror");
        assert_eq!(mirror.kind, TypeKind::Alias);
        assert_eq!(mirror.alias_target.as_deref(), Some("map[string]unknown"));

        let create_fn = hir
            .callables
            .iter()
            .find(|callable| callable.name == "create")
            .expect("create");
        assert_eq!(create_fn.optional_params, 1);
        let returned_names: Vec<&str> = create_fn
            .returned_values
            .iter()
            .filter_map(|val| val.name.as_deref())
            .collect();
        assert!(
            returned_names.contains(&"impl.useStore"),
            "{returned_names:?}"
        );
        assert!(returned_names.contains(&"impl"), "{returned_names:?}");

        let run_idx = hir
            .callables
            .iter()
            .position(|callable| callable.name == "run")
            .expect("run");
        let run_calls: Vec<&str> = hir
            .calls
            .iter()
            .filter(|call| call.enclosing_callable == Some(run_idx) && !call.is_property_access)
            .map(|call| call.callee.as_str())
            .collect();
        assert!(run_calls.contains(&"create"), "{run_calls:?}");
        assert!(run_calls.contains(&"impl"), "{run_calls:?}");

        assert!(
            !hir.callables
                .iter()
                .any(|callable| callable.owner_type.as_deref() == Some("Window")),
            "{:?}",
            hir.callables
        );
        assert!(hir.types.iter().any(|ty| ty.name == "Window"));
    }

    #[test]
    fn lowers_object_values_entries_and_prototype_methods() {
        let source = concat!(
            "function Widget() { this.ready(); }\n",
            "Widget.prototype.ready = function () {};\n",
            "Widget.prototype.render = function () { return this.ready(); };\n",
            "Widget.prototype.arrow = () => 1;\n",
            "function iterRec(rec: Record<string, Widget>) {\n",
            "  for (const w of Object.values(rec)) { w.render(); }\n",
            "  for (const [k, w] of Object.entries(rec)) { w.render(); }\n",
            "  Object.values(rec).forEach((v) => v.render());\n",
            "  Object.entries(rec).forEach(([, v2]) => v2.render());\n",
            "}\n",
        );
        let hir = file(source).expect("valid TS should extract");

        assert!(
            hir.types
                .iter()
                .any(|ty| ty.name == "Widget" && ty.kind == TypeKind::Class)
        );
        assert!(hir.callables.iter().any(|callable| {
            callable.owner_type.as_deref() == Some("Widget")
                && callable.name == "render"
                && !callable.is_static
        }));
        let widget_arrow_idx = hir
            .callables
            .iter()
            .position(|callable| {
                callable.owner_type.as_deref() == Some("Widget") && callable.name == "arrow"
            })
            .expect("Widget.arrow");
        assert!(
            !hir.bindings.iter().any(|binding| {
                binding.enclosing_callable == Some(widget_arrow_idx) && binding.name == "this"
            }),
            "arrow prototype method must not bind `this` to Widget"
        );
        for (var_name, expected_coll) in [
            ("w", "rec.values()"),
            ("v", "rec.values()"),
            ("v2", "rec.values()"),
        ] {
            assert!(
                hir.bindings.iter().any(|binding| {
                    binding.name == var_name
                        && binding.source
                            == BindingSource::CollectionElem {
                                collection: expected_coll.to_owned(),
                            }
                }),
                "missing binding for {var_name}"
            );
        }
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "k"
                && binding.source
                    == BindingSource::CollectionKey {
                        collection: "rec".to_owned(),
                    }
        }));
    }

    #[test]
    fn lowers_exported_objects_and_ret_inline_methods() {
        let source = concat!(
            "function build() { return helper(); }\n",
            "function helper() { return 1; }\n",
            "const API = { build, renamed: helper, inline() { return helper(); } };\n",
            "module.exports = API;\n",
            "export const api = { build, renamed: helper, inline() { return 2; } };\n",
            "let state = {};\n",
            "globalThis.acquireVsCodeApi = () => ({\n",
            "  postMessage(msg) { state = msg; },\n",
            "  getState() { return this.setState(state); },\n",
            "  setState(s) { return s; },\n",
            "});\n",
        );
        let hir = file(source).expect("valid TS should extract");

        assert!(hir.types.iter().any(|ty| ty.name == "API"));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "API.renamed"
                && binding.source
                    == BindingSource::FunctionValue {
                        target: "helper".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "api.renamed"
                && binding.source
                    == BindingSource::FunctionValue {
                        target: "helper".to_owned(),
                    }
        }));
        let helper_fn = hir
            .callables
            .iter()
            .find(|callable| callable.name == "helper" && callable.owner_type.is_none())
            .expect("helper");
        assert_eq!(helper_fn.visibility, Visibility::Public);

        let acquire = hir
            .callables
            .iter()
            .find(|callable| callable.name == "acquireVsCodeApi")
            .expect("acquireVsCodeApi");
        assert_eq!(acquire.return_types, ["__ret_acquireVsCodeApi"]);
        assert!(hir.callables.iter().any(|callable| {
            callable.owner_type.as_deref() == Some("__ret_acquireVsCodeApi")
                && callable.name == "postMessage"
                && !callable.is_static
        }));
        assert!(hir.callables.iter().any(|callable| {
            callable.owner_type.as_deref() == Some("__ret_acquireVsCodeApi")
                && callable.name == "getState"
                && !callable.is_static
        }));
    }
}
