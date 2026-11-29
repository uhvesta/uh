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
        object_return_fields: BTreeMap::new(),
        class_bases: BTreeMap::new(),
        generic_fields: BTreeMap::new(),
        declared_types: BTreeSet::new(),
        interface_sigs: BTreeMap::new(),
        narrowed_members: Vec::new(),
        known_map_values: BTreeMap::new(),
        top_var_types: BTreeMap::new(),
        typeof_fn_aliases: BTreeMap::new(),
        fn_return_types: BTreeMap::new(),
        ret_obj_methods: Vec::new(),
        returned_callables: BTreeMap::new(),
        local_call_callees: Vec::new(),
        local_uniform_objects: Vec::new(),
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
    lowerer.scan_top_metadata(root);
    lowerer.statements(root);
    lowerer.finalize_namespaces();
    lowerer.copy_captures();
    lowerer.hir.is_module = lowerer.is_module;
    lowerer.hir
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
    /// Parallel to [`Self::nested`]: when an enclosing callable returns an object literal
    /// exposing local nested functions, holds `(synth_type_name, self_binding_name, method_names)`.
    ret_obj_methods: Vec<Option<(String, String, BTreeSet<String>)>>,
    /// Maps top-level function names to the qualified nested callable they return (for
    /// curried calls like `makeFactory(cfg)(arg)`).
    returned_callables: BTreeMap<String, String>,
    /// Per enclosing callable body, maps local variable names initialized by a call (`const a = f()`)
    /// to their normalized callee key (`"f"`), for uniform object-literal indexing.
    local_call_callees: Vec<BTreeMap<String, String>>,
    /// Per enclosing callable body, maps local object-literal variables whose properties all
    /// share the same call callee to a representative property identifier (`loaders -> query`).
    local_uniform_objects: Vec<BTreeMap<String, String>>,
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
    }

    /// Pre-scans top-level declarations for metadata needed during lowering: member aliases,
    /// static method aliases, function overload signatures, inline object return types, and
    /// generic class fields for `extends Base<Args>` specialization.
    fn scan_top_metadata(&mut self, root: AstNode<'_>) {
        let ks = self.ks;
        let fs = self.fs;
        let mut seen_aliases = BTreeSet::new();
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
            } else if dk == ks.function_signature {
                self.scan_overload_signature(decl_node);
            } else if dk == ks.function_declaration || dk == ks.generator_function_declaration {
                if let Some(name_node) = decl_node.child_by_field_id(fs.name) {
                    let fn_name = self.text(name_node);
                    let fn_bounds = self.type_param_bounds(decl_node);
                    self.record_object_return(None, fn_name, decl_node, &fn_bounds);
                    self.scan_top_fn_return(fn_name, decl_node);
                }
            } else if dk == ks.class_declaration || dk == ks.abstract_class_declaration {
                self.scan_class_metadata(decl_node);
            } else if dk == ks.interface_declaration {
                self.scan_interface_metadata(decl_node);
            } else {
                // Other declaration.
            }
        });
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
        let params = self.params(sig_node);
        let optional_count = usize::try_from(params.optional).unwrap_or(0);
        let rest_count = usize::from(params.is_variadic);
        let required = params
            .list
            .len()
            .saturating_sub(optional_count)
            .saturating_sub(rest_count);
        match self.overload_arities.get_mut(&fn_name) {
            Some((min_req, any_var)) => {
                if required < *min_req {
                    *min_req = required;
                }
                *any_var = *any_var || params.is_variadic;
            }
            None => {
                let _prev = self
                    .overload_arities
                    .insert(fn_name, (required, params.is_variadic));
            }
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
    /// (with type-parameter upper bounds and `this` resolved) for contextual typing.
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
    /// (for `ReturnType<typeof fn>`) and any single returned nested callable (for curried calls).
    fn scan_top_fn_return(&mut self, fn_name: &str, func_node: AstNode<'_>) {
        let fs = self.fs;
        let fn_tparams = self.type_param_names(func_node);
        let (ret_opt, body_opt) = two_fields(func_node, fs.return_type, fs.body);
        if let Some(ret) = ret_opt {
            let ret_ty = self.type_text(ret);
            if is_concrete_type_name(&ret_ty) {
                drop(self.fn_return_types.insert(fn_name.to_owned(), ret_ty));
            }
            return;
        }
        let Some(body) = body_opt else {
            return;
        };
        if let Some(inferred) = self.infer_return_type(body, None, &fn_tparams) {
            drop(self.fn_return_types.insert(fn_name.to_owned(), inferred));
            return;
        }
        let mut frame = Vec::new();
        let mut declared = BTreeSet::new();
        self.prescan_nested(body, fn_name, &mut frame, &mut declared);
        let returned_methods = self.infer_returned_object_methods(body, &frame);
        if !returned_methods.is_empty() {
            let synth_name = format!("__ret_{fn_name}");
            drop(self.fn_return_types.insert(fn_name.to_owned(), synth_name));
            return;
        }
        if let Some((qualified, _)) = self.infer_returned_nested_callable(body, &frame) {
            drop(
                self.returned_callables
                    .insert(fn_name.to_owned(), qualified),
            );
        }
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

    /// Collects names of nested functions in `frame` that are exposed as properties of a
    /// returned object literal (`return { load }` or `return { load: load }`) when every
    /// non-empty return of `body` returns an object literal.
    fn infer_returned_object_methods(
        &self,
        body: AstNode<'_>,
        frame: &[(String, Option<String>)],
    ) -> BTreeSet<String> {
        let ks = self.ks;
        let fs = self.fs;
        let mut methods = BTreeSet::new();
        if frame.is_empty() {
            return methods;
        }
        let mut returns = Vec::new();
        if body.kind_id() == ks.statement_block {
            collect_return_exprs(body, ks, &mut returns);
        } else {
            returns.push(Some(body));
        }
        if returns.is_empty() {
            return methods;
        }
        let mut found_object = false;
        for ret_opt in returns {
            let Some(ret_raw) = ret_opt else {
                continue;
            };
            let ret_expr = unwrap_expr(ret_raw, ks);
            let rk = ret_expr.kind_id();
            if rk == ks.null_kw || rk == ks.undefined_kw {
                continue;
            }
            if rk != ks.object {
                return BTreeSet::new();
            }
            found_object = true;
            for_each_named_child(ret_expr, |member| {
                let mk = member.kind_id();
                let short = if mk == ks.shorthand_property_identifier {
                    Some(self.text(member))
                } else if mk == ks.pair
                    && let (Some(key), Some(val_raw)) = two_fields(member, fs.key, fs.value)
                    && (key.kind_id() == ks.property_identifier || key.kind_id() == ks.identifier)
                {
                    let val = unwrap_expr(val_raw, ks);
                    (val.kind_id() == ks.identifier && self.text(key) == self.text(val))
                        .then(|| self.text(key))
                } else {
                    None
                };
                if let Some(name) = short
                    && frame
                        .iter()
                        .any(|(nested_short, qual)| nested_short == name && qual.is_some())
                {
                    let _: bool = methods.insert(name.to_owned());
                }
            });
        }
        if !found_object {
            methods.clear();
        }
        methods
    }

    /// If every non-empty return of `body` returns the same local nested function from `frame`,
    /// returns `(qualified_name, return_expr_span)`.
    fn infer_returned_nested_callable(
        &self,
        body: AstNode<'_>,
        frame: &[(String, Option<String>)],
    ) -> Option<(String, Span)> {
        let ks = self.ks;
        if frame.is_empty() {
            return None;
        }
        let mut returns = Vec::new();
        if body.kind_id() == ks.statement_block {
            collect_return_exprs(body, ks, &mut returns);
        } else {
            returns.push(Some(body));
        }
        let mut unified: Option<(String, Span)> = None;
        for ret_opt in returns {
            let Some(ret_raw) = ret_opt else {
                continue;
            };
            let ret_expr = unwrap_expr(ret_raw, ks);
            if ret_expr.kind_id() != ks.identifier {
                return None;
            }
            let name = self.text(ret_expr);
            let qualified = frame
                .iter()
                .find(|(short, _)| short == name)
                .and_then(|(_, qual)| qual.as_ref())?;
            if let Some((prev, _)) = &unified {
                if prev != qualified {
                    return None;
                }
            } else {
                unified = Some((qualified.clone(), ret_expr.span()));
            }
        }
        unified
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

    /// Extracts top-level statements.
    fn statements(&mut self, root: AstNode<'_>) {
        let export_kind = self.ks.export_statement;
        for_each_named_child(root, |child| {
            if child.kind_id() == export_kind {
                self.export_statement(child);
            } else {
                self.declaration(child, false);
            }
        });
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
            return;
        }
        let Some(exported) = exported_opt else {
            self.local_aliased_exports(node);
            return;
        };
        if let Some(value) = default_export_function(exported, self.ks, fs) {
            let decl = Decl {
                name: "default".to_owned(),
                kind: CallableKind::Function,
                func: value,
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
                if alias_name != orig_name {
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
        let path = unquote(self.text(src));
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
            // `declare class X {}` / `declare enum E {}` / `declare namespace ns {}`.
            for_each_named_child(node, |child| self.declaration(child, true));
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
        let pushed_count = raw_name.split('.').count();
        for seg in raw_name.split('.') {
            self.ns_stack.push(seg.to_owned());
        }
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
            if is_type_decl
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
        let path = unquote(self.text(src));
        let mut emitted = false;
        for_each_named_child(node, |clause| {
            if clause.kind_id() != ks.import_clause {
                return;
            }
            emitted = true;
            for_each_named_child(clause, |child| {
                let ck = child.kind_id();
                if ck == ks.identifier {
                    // `import Foo from './foo'` binds the default export, which by
                    // convention (linter `import/no-named-as-default`) is the entity of
                    // the same name: `export default class Foo` / `export default Foo`.
                    self.hir.imports.push(Import::new(
                        path.clone(),
                        Some(self.text(child).to_owned()),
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
                return;
            }
            if exported
                && name_node.kind_id() == ks.identifier
                && let Some(init) = value
            {
                let obj_node = if init.kind_id() == ks.object {
                    Some(init)
                } else if init.kind_id() == ks.call_expression
                    && let (Some(func_raw), Some(args)) =
                        two_fields(init, fs.function, fs.arguments)
                    && self.text(unwrap_expr(func_raw, ks)) == "Object.freeze"
                    && args.named_child_count() == 1
                    && let Some(arg0) = args.named_child(0).map(|arg| unwrap_expr(arg, ks))
                    && arg0.kind_id() == ks.object
                {
                    Some(arg0)
                } else {
                    None
                };
                if let Some(obj) = obj_node
                    && self.lower_exported_fn_object(self.text(name_node), obj, decl.span())
                {
                    return;
                }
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

    /// Lowers an exported object literal whose properties are all functions/methods (e.g.
    /// `export const Utils = { parse: (s) => ... }` or `Object.freeze({ ... })`) as a `TypeDecl`
    /// with static methods so `Utils.parse(...)` resolves both same-file and cross-file.
    fn lower_exported_fn_object(&mut self, obj_name: &str, obj: AstNode<'_>, span: Span) -> bool {
        let ks = self.ks;
        let fs = self.fs;
        if self.declared_types.contains(obj_name) || obj.named_child_count() == 0 {
            return false;
        }
        let mut entries: Vec<(String, AstNode<'_>, Span)> = Vec::new();
        let mut all_funcs = true;
        for_each_named_child(obj, |member| {
            if !all_funcs {
                return;
            }
            let mk = member.kind_id();
            if mk == ks.method_definition {
                if let Some(name_node) = member.child_by_field_id(fs.name)
                    && (name_node.kind_id() == ks.property_identifier
                        || name_node.kind_id() == ks.identifier)
                {
                    entries.push((self.text(name_node).to_owned(), member, member.span()));
                } else {
                    all_funcs = false;
                }
            } else if mk == ks.pair {
                if let (Some(key_node), Some(val_raw)) = two_fields(member, fs.key, fs.value)
                    && (key_node.kind_id() == ks.property_identifier
                        || key_node.kind_id() == ks.identifier)
                    && let val = unwrap_fn(unwrap_expr(val_raw, ks), ks)
                    && ks.is_function_value(val.kind_id())
                {
                    entries.push((self.text(key_node).to_owned(), val, member.span()));
                } else {
                    all_funcs = false;
                }
            } else {
                all_funcs = false;
            }
        });
        if !all_funcs || entries.is_empty() {
            return false;
        }
        let owner_ctx = ClassCtx {
            name: obj_name.to_owned(),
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
        for (prop_name, func_node, entry_span) in entries {
            let decl = Decl {
                name: prop_name,
                kind: CallableKind::Method,
                func: func_node,
                span: entry_span,
                is_static: true,
                is_property: false,
                visibility: Visibility::Public,
            };
            self.callable(&decl, Some(&owner_ctx), None);
        }
        true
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
            let (Some(left), Some(right)) = two_fields(node, fs.left, fs.right) else {
                return;
            };
            let target = self.text(left);
            let member_path = is_dotted_name(target).then(|| target.to_owned());
            self.module_functions(right, member_path, visibility);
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
        let path = unquote(self.text(spec));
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
        if let Some(body_node) = body {
            for_each_named_child(body_node, |member| {
                self.class_member(member, &ctx, &mut fields);
            });
        }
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

    /// Lowers one class body member (method, accessor, field, or abstract signature).
    fn class_member(&mut self, member: AstNode<'_>, ctx: &ClassCtx, fields: &mut Vec<Field>) {
        let ks = self.ks;
        let fs = self.fs;
        let mk = member.kind_id();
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
                span: member.span(),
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
                    span: member.span(),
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
            if let Some(init) = value {
                let scope = Scope {
                    callable: None,
                    class: Some(ctx),
                };
                self.walk(init, scope, self.file_span, false);
            }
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
            .with_visibility(decl.visibility),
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
            self.bind_params(&params, Some(callable_idx), scope_span, decl.span);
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
    /// exposing local nested functions, or records a single returned nested callable on
    /// [`Callable::returned_values`].
    fn prepare_callable_return_shape(
        &mut self,
        callable_idx: usize,
        decl: &Decl<'_>,
        class: Option<&ClassCtx>,
        body: AstNode<'_>,
        scope_span: Span,
        frame: &[(String, Option<String>)],
    ) -> Option<(String, String, BTreeSet<String>)> {
        if !self
            .hir
            .callables
            .get(callable_idx)
            .is_some_and(|entry| entry.return_types.is_empty())
        {
            return None;
        }
        let returned_methods = self.infer_returned_object_methods(body, frame);
        if returned_methods.is_empty() {
            if let Some((qualified, ret_span)) = self.infer_returned_nested_callable(body, frame)
                && let Some(entry) = self.hir.callables.get_mut(callable_idx)
            {
                entry
                    .returned_values
                    .push(ReturnedValue::new(Some(qualified), ret_span));
            }
            return None;
        }
        let synth_name = class.map_or_else(
            || format!("__ret_{}", decl.name),
            |ctx| format!("__ret_{}_{}", ctx.name, decl.name),
        );
        let self_binding = format!("__ret_self_{callable_idx}");
        self.hir.types.push(TypeDecl::new(
            synth_name.clone(),
            TypeKind::Struct,
            Vec::new(),
            Vec::new(),
            returned_methods.iter().cloned().collect(),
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
        Some((synth_name, self_binding, returned_methods))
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
                return_types.push(inferred);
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
            let is_optional = ck == ks.optional_parameter || val_opt.is_some();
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
    /// function of the same name.
    fn bind_params(
        &mut self,
        params: &Params,
        callable: Option<usize>,
        scope_span: Span,
        decl_span: Span,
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
        for param in &params.list {
            let Some(name) = param.name.as_deref() else {
                continue;
            };
            let source = if param.type_name.is_empty() {
                BindingSource::FunctionValue {
                    target: "<closure>".to_owned(),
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
        let decl = self.object_type(self.text(name_node).to_owned(), node, body, fields);
        self.hir.types.push(decl);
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

    /// For a pure index-signature object type (`{ [k: string]: V }` with no named members and
    /// no mapped-type clause), returns `Some(V)` when `V` is a concrete type.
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
            } else if ck == ks.index_signature && index_sig.is_none() {
                index_sig = Some(child);
            } else {
                invalid = true;
            }
        });
        if invalid {
            return None;
        }
        let sig = index_sig?;
        if any_named_child(sig, |child| child.kind_id() == ks.mapped_type_clause) {
            return None;
        }
        let val_ty = self.type_text(sig.child_by_field_id(self.fs.type_)?);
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
                format!("Array<{}>", self.type_text(elem))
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

    /// Normalizes `Readonly<T>` / `Partial<T>` to `T` and `ReadonlyArray<T>` to `Array<T>`.
    fn generic_type_text(&self, node: AstNode<'_>) -> String {
        let fs = self.fs;
        let (name_opt, list_opt) = two_fields(node, fs.name, fs.type_arguments);
        let name = name_opt.map_or("", |ident| self.text(ident));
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
            return match name {
                "Array" | "ReadonlyArray" => format!("Array<{}>", self.type_text(only)),
                _ => self.type_text(only),
            };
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
                |targs| format!("{base}{}", self.text(targs).trim()),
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

    /// Cursor-reusing worker for [`Self::walk`].
    #[expect(
        clippy::too_many_lines,
        reason = "single-pass AST dispatch for calls, assignments, declarations, and scopes"
    )]
    fn walk_cursor(
        &mut self,
        cursor: &mut TreeCursor<'_>,
        scope: Scope<'_>,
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
            let (func, args) = two_fields(node, fs.function, fs.arguments);
            if let Some(func_node) = func {
                self.call(node, func_node, args, scope);
                self.walk(func_node, scope, next_scope, true);
            }
            if let Some(args_node) = args {
                self.walk(args_node, scope, next_scope, false);
                if let Some(func_node) = func {
                    self.bind_collection_callback_param(func_node, args_node, scope);
                }
            }
            return;
        } else if kind == ks.new_expression {
            self.new_expr(node, scope);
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
                    self.nested_callable(qualified, func, decl.span(), scope, is_arrow);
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
        } else if ks.is_function_value(kind) {
            if let Some(body) = node.child_by_field_id(fs.body) {
                let params = self.params(node);
                self.bind_params(&params, scope.callable, body.span(), node.span());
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
    /// callable's synthesized object-literal return struct, returns `(self_binding_name, name)`.
    fn ret_obj_method_self(&self, name: &str) -> Option<String> {
        for (frame, ret_obj) in self.nested.iter().zip(self.ret_obj_methods.iter()).rev() {
            if let Some((_, qual)) = frame.iter().find(|(short, _)| short == name) {
                if qual.is_some()
                    && let Some((_, self_binding, methods)) = ret_obj
                    && methods.contains(name)
                {
                    return Some(self_binding.clone());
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
            .filter(|(_, _, methods)| methods.contains(&short_name))
            .map(|(synth_name, _, _)| synth_name.clone());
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
        if let Some(synth_owner) = ret_obj_owner
            && let Some(entry) = self.hir.callables.get_mut(callable_idx)
        {
            entry.owner_type = Some(synth_owner);
            entry.name = short_name;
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
            if let Some(self_binding) = self.ret_obj_method_self(name) {
                (Some(self_binding), name.to_owned())
            } else if let Some(nested) = self.nested_name(name) {
                (None, nested)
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
            (qual, target)
        } else if fk == ks.call_expression {
            let Some(inner_fn_raw) = func_node.child_by_field_id(self.fs.function) else {
                return;
            };
            let inner_fn = unwrap_expr(inner_fn_raw, ks);
            if inner_fn.kind_id() == ks.identifier {
                let inner_name = self.text(inner_fn);
                if !self.is_shadowed_locally(inner_name)
                    && let Some(target) = self.returned_callables.get(inner_name)
                {
                    (None, target.clone())
                } else {
                    return;
                }
            } else {
                return;
            }
        } else {
            return;
        };
        let mut type_args = Vec::new();
        if let Some(list) = node.child_by_field_id(self.fs.type_arguments) {
            for_each_named_child(list, |arg| type_args.push(self.type_text(arg)));
        }
        let site = CallSite::new(callee, qualifier, type_args, scope.callable, node.span());
        self.hir.calls.push(with_args(site, node, args, ks));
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
        if !matches!(
            self.text(prop),
            "map" | "forEach" | "filter" | "find" | "findLast" | "some" | "every" | "flatMap"
        ) {
            return;
        }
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
        let params = self.params(callback);
        let Some(first_param) = params.list.first() else {
            return;
        };
        if !first_param.type_name.is_empty() {
            return;
        }
        let Some(param_name) = first_param.name.as_deref() else {
            return;
        };
        let recv = unwrap_expr(recv_raw, ks);
        let base_coll = self.rewrite_object_qualifier(self.qualifier_text(recv));
        let last_seg = base_coll.rsplit('.').next().unwrap_or(&base_coll);
        let collection = if self.text(prop) == "forEach"
            && self.known_map_values.contains_key(last_seg)
            && !base_coll.ends_with(".values()")
        {
            format!("{base_coll}.values()")
        } else {
            base_coll
        };
        let body_span = body.span();
        let cb_span = callback.span();
        if let Some(binding) = self.hir.bindings.iter_mut().rev().find(|entry| {
            entry.name == param_name
                && entry.enclosing_callable == scope.callable
                && entry.scope_span == body_span
                && entry.span == cb_span
        }) {
            binding.source = BindingSource::CollectionElem { collection };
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
            if let (Some(obj), Some(idx_raw)) =
                (inner.child_by_field_id(fs.object), inner.named_child(1))
            {
                let idx = unwrap_expr(idx_raw, ks);
                if idx.kind_id() == ks.number {
                    return format!("{}.{}", self.qualifier_text(obj), self.text(idx));
                }
            }
            self.text(inner).to_owned()
        } else if ik == ks.call_expression {
            if let (Some(func_raw), Some(args)) = two_fields(inner, fs.function, fs.arguments) {
                let func = unwrap_expr(func_raw, ks);
                let fk = func.kind_id();
                if !self.member_aliases.is_empty() && fk == ks.identifier {
                    let fn_name = self.text(func);
                    if !self.is_shadowed_locally(fn_name)
                        && let Some(target) = self.member_aliases.get(fn_name)
                    {
                        return format!("{target}{}", self.text(args));
                    }
                } else if fk == ks.member_expression
                    && let (Some(obj), Some(prop)) = two_fields(func, fs.object, fs.property)
                {
                    let prop_name = self.text(prop);
                    if prop_name == "get"
                        && args.named_child_count() == 1
                        && !self.known_map_values.is_empty()
                    {
                        let recv_text = self.qualifier_text(obj);
                        let last_seg = recv_text.rsplit('.').next().unwrap_or(&recv_text);
                        if let Some(val_ty) = self.known_map_values.get(last_seg)
                            && is_concrete_type_name(val_ty)
                        {
                            return val_ty.clone();
                        }
                    }
                    let obj_unwrapped = unwrap_expr(obj, ks);
                    let ok = obj_unwrapped.kind_id();
                    if ok == ks.new_expression
                        || ok == ks.as_expression
                        || (ks.type_assertion != 0 && ok == ks.type_assertion)
                    {
                        return format!(
                            "{}.{}{}",
                            self.qualifier_text(obj_unwrapped),
                            prop_name,
                            self.text(args)
                        );
                    }
                } else {
                    // Other call target.
                }
            }
            self.text(inner).to_owned()
        } else {
            self.text(inner).to_owned()
        }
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
        let site = CallSite::new(callee, qualifier, Vec::new(), scope.callable, node.span());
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
            if value.kind_id() == ks.subscript_expression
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
            return;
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
            && right_unwrapped.kind_id() == ks.call_expression
            && let Some(func_raw) = right_unwrapped.child_by_field_id(fs.function)
            && let func = unwrap_expr(func_raw, ks)
            && func.kind_id() == ks.member_expression
            && let (Some(recv), Some(prop)) = two_fields(func, fs.object, fs.property)
            && self.text(prop) == "entries"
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

/// [`unwrap_expr`], also through a cast of a function value (`((x) => x) as Fn` or `<Fn>((x) => x)`).
fn unwrap_fn<'tree>(node: AstNode<'tree>, ks: &TsKindIds) -> AstNode<'tree> {
    let inner = unwrap_expr(node, ks);
    if inner.kind_id() == ks.as_expression
        && let Some(value) = inner.named_child(0).map(|child| unwrap_expr(child, ks))
        && ks.is_function_value(value.kind_id())
    {
        return value;
    }
    if ks.type_assertion != 0
        && inner.kind_id() == ks.type_assertion
        && let Some(value) = inner.named_child(1).map(|child| unwrap_expr(child, ks))
        && ks.is_function_value(value.kind_id())
    {
        return value;
    }
    inner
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

        assert_eq!(hir.callables.len(), 2);
        assert_eq!(hir.callables[0].kind, CallableKind::Constructor);
        assert_eq!(hir.callables[1].kind, CallableKind::Method);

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
                ("node:path", None, Some("path"), false),
            ]
        );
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
        let callables: Vec<&str> = hir
            .callables
            .iter()
            .map(|callable| callable.name.as_str())
            .collect();
        assert_eq!(
            callables,
            [
                "cookies.read",
                "cookies.write",
                "default.list",
                "default.nested.go",
                "validators.transitional",
                "each"
            ]
        );
        let callers: Vec<(&str, Option<usize>)> = hir
            .calls
            .iter()
            .map(|call| (call.callee.as_str(), call.enclosing_callable))
            .collect();
        assert!(callers.contains(&("decode", Some(0))), "{callers:?}");
        assert!(callers.contains(&("d", Some(5))), "{callers:?}");
        assert!(
            !callers.iter().any(|(callee, _)| *callee == "f"),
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
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "client"
                && binding.source
                    == BindingSource::CallReturn {
                        expr: "getClient()".to_owned(),
                        return_index: 0,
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
}
