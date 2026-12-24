//! Lowers Swift callable bodies: local bindings with types and call sites.

#![expect(
    clippy::return_and_then,
    reason = "`and_then` chains in match arms read better than early returns"
)]

use alloc::collections::{BTreeMap, BTreeSet};
use core::cell::RefCell;
use core::mem;

use uhdiff_hir::hir::{Binding, BindingSource, CallSite, CallableKind, ContextualArg};
use uhdiff_hir::parse::treesitter::Span;

use crate::ast::{
    AstNode, NodeId, TreeCursor, any_named_child, fields, find_last_named_child, find_named_child,
    first_named_child, for_each_fielded_child, for_each_named_child, for_each_named_child_cursor,
    kinds, last_named_child, span_between, two_fields,
};
use crate::extract::{
    Lowerer, Owner, constructed_type, generic_constraints, generic_constructor_comparison,
    generic_member_comparison, is_subscript, is_type_path, navigation_suffix_name,
    navigation_suffix_tuple_index, parameter, property_entries, substitute_in,
};
use crate::stdlib;
use crate::types::{
    canonical, element_type, is_optional_type, single_generic_arg, starts_uppercase,
    strip_generics, tuple_element_types, type_path,
};

/// Placeholder qualifier for receivers whose type cannot be expressed (always unresolved).
const UNKNOWN_RECEIVER: &str = "<expr>";

/// Returns the 0-based closure parameter indices that receive the collection's element type
/// for standard Swift collection methods (`reduce` passes the element as parameter 1;
/// comparators like `sorted` pass two elements).
fn elem_param_indices(method: &str) -> &'static [usize] {
    if method.starts_with("forEach") || method.starts_with("mutatingForEach") {
        return &[0];
    }
    match method {
        "reduce" => &[1],
        "sort" | "sorted" | "min" | "max" => &[0, 1],
        "map" | "compactMap" | "flatMap" | "filter" | "first" | "last" | "contains"
        | "allSatisfy" | "firstIndex" | "lastIndex" | "drop" | "prefix" | "partition"
        | "removeAll" => &[0],
        _ => &[],
    }
}

/// The element a collection method's closure receives.
#[derive(Debug)]
struct Elem {
    /// The element type, if the collection's type is known here.
    ty: Option<String>,
    /// The collection expression, for the core to type otherwise.
    collection: Option<String>,
    /// 0-based closure parameter positions that receive this element.
    indices: &'static [usize],
}

/// Call-site context for a closure argument, used to emit [`BindingSource::LambdaParam`].
#[derive(Debug, Clone, Copy)]
struct LambdaCtx {
    /// Span of the enclosing call site.
    call_span: Span,
    /// 0-based argument position of this closure in the call.
    arg_index: u32,
}

/// Types a binding to a collection element: by its known type, else by the collection.
fn element_source(ty: Option<String>, collection: Option<String>) -> Option<BindingSource> {
    ty.map(|type_name| BindingSource::ExplicitType { type_name })
        .or_else(|| collection.map(|expr| BindingSource::CollectionElem { collection: expr }))
}

/// Computes the fallback `(local_type, binding_source)` for closure parameter `idx`,
/// preferring a known collection element type or same-file function type over
/// [`BindingSource::LambdaParam`].
fn lambda_arg_source(
    idx: usize,
    elem: Option<&Elem>,
    declared_fn: Option<&str>,
    lambda_ctx: Option<LambdaCtx>,
) -> (Option<String>, Option<BindingSource>) {
    if let Some(known) = elem
        && known.indices.contains(&idx)
    {
        let src = element_source(known.ty.clone(), known.collection.clone());
        if src.is_some() {
            return (known.ty.clone(), src);
        }
    }
    if let Some(fn_ty) = declared_fn
        && let Ok(param_index) = u32::try_from(idx)
    {
        return (
            None,
            Some(BindingSource::LambdaParam {
                call: None,
                arg_index: 0,
                param_index,
                declared: Some(fn_ty.to_owned()),
            }),
        );
    }
    if let Some(ctx) = lambda_ctx
        && let Ok(param_index) = u32::try_from(idx)
    {
        return (
            None,
            Some(BindingSource::LambdaParam {
                call: Some(ctx.call_span),
                arg_index: ctx.arg_index,
                param_index,
                declared: None,
            }),
        );
    }
    (None, None)
}

/// Lowering state for one callable body.
#[derive(Debug)]
pub(crate) struct Body<'lw, 'src> {
    /// The file lowerer.
    lw: &'lw mut Lowerer<'src>,
    /// Index of the enclosing callable.
    callable: usize,
    /// The enclosing type, if any.
    owner: Option<Owner>,
    /// Local names (parameters, bindings, closure parameters) and their types, if known.
    locals: BTreeMap<String, Option<String>>,
    /// Local names currently bound with an optional type (`T?`, `Optional<T>`, or `nil`).
    optional_locals: BTreeSet<String>,
    /// Binding sources of the locals, handed to nested functions that capture them.
    sources: BTreeMap<String, BindingSource>,
    /// The declared result type of the callable, which `return .member(...)` is typed by.
    returns: Option<String>,
    /// Element types of a multi-element tuple return type, for `return (.init(...), other)`.
    return_tuple: Option<Vec<Option<String>>>,
    /// Contextual types of expressions, by node id, for implicit member calls (`.make()`).
    expected: BTreeMap<NodeId, String>,
    /// Contextual outer-call argument references, by node id, for implicit member expressions
    /// whose receiver type is resolved workspace-wide by `uhdiff-core`.
    expected_args: BTreeMap<NodeId, ContextualArg>,
    /// Nested local functions in scope: simple name to declared return type (if any).
    nested: BTreeMap<String, Option<String>>,
    /// Generic parameters in scope (the owner's and the callable's) to their constraint.
    generics: BTreeMap<String, String>,
    /// Whether the enclosing callable is a `static`/`class` method.
    in_static_method: bool,
    /// Rendered scrutinee expression of the innermost enclosing `switch`, for typing
    /// enum associated-value bindings (`case let .someCase(x)`).
    switch_scrutinee: Option<String>,
    /// Inferred type of the innermost enclosing `switch` scrutinee, if known locally.
    switch_scrutinee_type: Option<String>,
    /// Rendered tuple elements of the innermost `switch (a, b)` scrutinee.
    switch_scrutinee_tuple: Option<Vec<Option<String>>>,
    /// Function-local `typealias` declarations (`typealias VoidNode = _HashNode<Key, Void>`).
    local_aliases: BTreeMap<String, String>,
    /// Return types of function-typed parameters and locals (`callback: (E) -> Future<V>`).
    fn_returns: BTreeMap<String, String>,
    /// The expression types worked out by the inference in progress.
    inferred: RefCell<Inferred>,
}

/// See [`Body::infer_type`].
#[derive(Debug, Default)]
struct Inferred {
    /// How many inferences are running, one inside another.
    depth: usize,
    /// The types found so far, by node id.
    known: BTreeMap<NodeId, Option<String>>,
}

impl<'lw, 'src> Body<'lw, 'src> {
    /// Starts lowering the body of callable `callable`.
    pub(crate) fn new(lw: &'lw mut Lowerer<'src>, callable: usize, owner: Option<&Owner>) -> Self {
        let returns = lw
            .hir
            .callables
            .get(callable)
            .filter(|decl| decl.kind != CallableKind::Constructor)
            .and_then(|decl| decl.return_types.first().cloned());
        let in_static_method = lw
            .hir
            .callables
            .get(callable)
            .is_some_and(|decl| decl.is_static);
        let generics = owner.map_or_else(BTreeMap::new, |own| own.generics.clone());
        let body = Self {
            lw,
            callable,
            owner: owner.cloned(),
            locals: BTreeMap::new(),
            optional_locals: BTreeSet::new(),
            sources: BTreeMap::new(),
            returns,
            return_tuple: None,
            expected: BTreeMap::new(),
            expected_args: BTreeMap::new(),
            nested: BTreeMap::new(),
            generics,
            in_static_method,
            switch_scrutinee: None,
            switch_scrutinee_type: None,
            switch_scrutinee_tuple: None,
            local_aliases: BTreeMap::new(),
            fn_returns: BTreeMap::new(),
            inferred: RefCell::default(),
        };
        if !in_static_method
            && let Some(self_ty) = owner.and_then(|own| own.self_type.as_deref())
            && let Some(whole) = body.lw.hir.callables.get(callable).map(|decl| decl.span)
        {
            body.lw.hir.bindings.push(Binding::new(
                "self".to_owned(),
                BindingSource::ExplicitType {
                    type_name: self_ty.to_owned(),
                },
                Some(callable),
                whole,
                whole,
            ));
        }
        body
    }

    /// Sets the generic parameters in scope (the owner's merged with the callable's).
    pub(crate) fn set_generics(&mut self, generics: &BTreeMap<String, String>) {
        self.generics.clone_from(generics);
    }

    /// Sets the element types of a multi-element tuple return type.
    pub(crate) fn set_return_tuple(&mut self, tuple_tys: Vec<Option<String>>) {
        self.return_tuple = Some(tuple_tys);
    }

    /// Returns the source text of `node`.
    fn text(&self, node: AstNode<'_>) -> &'src str {
        node.text(self.lw.src)
    }

    /// Returns the enclosing type's simple name.
    fn owner_name(&self) -> Option<&str> {
        self.owner.as_ref().map(|own| own.name.as_str())
    }

    /// Returns the canonical type of `self`, preserving generic arguments on parameterized extensions.
    fn self_canonical_type(&self) -> Option<String> {
        let own = self.owner.as_ref()?;
        Some(own.self_type.clone().unwrap_or_else(|| own.name.clone()))
    }

    /// Binds a parameter of the callable (`scope` is the whole callable).
    pub(crate) fn bind_param(
        &mut self,
        name: &str,
        ty: &str,
        is_optional: bool,
        at: AstNode<'_>,
        scope: AstNode<'_>,
    ) {
        let source = if ty.starts_with("func(") {
            BindingSource::FunctionValue {
                target: "<closure>".to_owned(),
            }
        } else {
            BindingSource::ExplicitType {
                type_name: ty.to_owned(),
            }
        };
        let known = (!ty.starts_with('<')).then(|| ty.to_owned());
        self.bind(name, Some(source), known, at, scope);
        if is_optional {
            let _: bool = self.optional_locals.insert(name.to_owned());
        }
    }

    /// Records the return type of a function-typed parameter or local (`callback: (E) -> R`).
    pub(crate) fn bind_fn_return(&mut self, name: &str, ret_ty: String) {
        if !name.is_empty() && name != "_" {
            drop(self.fn_returns.insert(name.to_owned(), ret_ty));
        }
    }

    /// Records a local binding visible from `at` to the end of `scope`.
    fn bind(
        &mut self,
        name: &str,
        source: Option<BindingSource>,
        ty: Option<String>,
        at: AstNode<'_>,
        scope: AstNode<'_>,
    ) {
        if name == "_" || name.is_empty() {
            return;
        }
        drop(self.locals.insert(name.to_owned(), ty));
        let _: bool = self.optional_locals.remove(name);
        // An untyped binding still shadows outer bindings of the same name.
        let resolved = source.unwrap_or_else(|| BindingSource::Alias {
            target: UNKNOWN_RECEIVER.to_owned(),
        });
        drop(self.sources.insert(name.to_owned(), resolved.clone()));
        let scope_span = span_between(at, scope);
        self.lw.hir.bindings.push(Binding::new(
            name.to_owned(),
            resolved,
            Some(self.callable),
            scope_span,
            at.span(),
        ));
    }

    /// Lowers every statement and expression below `node`.
    pub(crate) fn walk(&mut self, node: AstNode<'_>) {
        if kinds().is_walk_leaf(node.kind_id()) {
            return;
        }
        let mut cursor = node.walk();
        self.walk_cursor(&mut cursor);
    }

    /// Cursor-reusing worker for [`Self::walk`].
    #[expect(
        clippy::too_many_lines,
        reason = "single-pass AST dispatch for Swift statements and expressions"
    )]
    fn walk_cursor(&mut self, cursor: &mut TreeCursor<'_>) {
        let ks = kinds();
        let node = AstNode::new(cursor.node());
        let nk = node.kind_id();
        if ks.is_walk_leaf(nk) {
            return;
        }
        if nk == ks.call_expression {
            self.call(node);
            return;
        }
        if nk == ks.constructor_expression {
            self.constructor(node);
            return;
        }
        if nk == ks.property_declaration {
            self.local_property(node);
            return;
        }
        if nk == ks.function_declaration {
            self.nested_function(node);
            return;
        }
        if nk == ks.for_statement {
            self.for_statement(node);
            return;
        }
        if nk == ks.if_statement || nk == ks.guard_statement || nk == ks.while_statement {
            self.conditional(node);
            return;
        }
        if nk == ks.lambda_literal {
            let expected_fn = self
                .expected
                .get(&node.id())
                .and_then(|raw| self.resolve_fn_type(raw, None));
            self.lambda(node, None, expected_fn.as_deref(), None);
            return;
        }
        if nk == ks.switch_statement || nk == ks.switch_expression {
            self.switch_stmt(node);
            return;
        }
        if nk == ks.switch_entry || nk == ks.catch_block {
            self.pattern_scope(node);
            return;
        }
        if nk == ks.typealias_declaration {
            self.local_typealias(node);
            return;
        }
        if nk == ks.navigation_expression {
            self.property_access(node);
            if let Some(target) = node.child_by_field_id(fields().target) {
                self.walk(target);
            }
            return;
        }
        if nk == ks.nil_coalescing_expression {
            let mut idx = 0_usize;
            let mut lhs_node = None;
            for_each_named_child(node, |part| {
                if idx == 0 {
                    lhs_node = Some(part);
                } else if idx == 1 {
                    if !self.expected.contains_key(&part.id())
                        && let Some(lhs) = lhs_node
                        && let Some(lhs_ty) = self.infer_type(lhs)
                    {
                        self.expect(part, &lhs_ty);
                    }
                } else {
                    // Remaining coalescing operands.
                }
                self.walk(part);
                idx = idx.saturating_add(1);
            });
            return;
        }
        if nk == ks.consume_expression {
            self.consume_expr(node);
            return;
        }
        if nk == ks.simple_identifier {
            self.implicit_self_access(node);
            return;
        }
        if nk == ks.prefix_expression && self.text(node).starts_with('.') {
            self.implicit_member(node);
            return;
        }
        if nk == ks.comparison_expression {
            if let Some((ctor_path, _full_ty, args_node)) =
                generic_constructor_comparison(node, self.lw.src)
            {
                self.emit_generic_comparison_ctor(node, ctor_path, args_node);
                return;
            }
            if let Some((base_path, member_name, call_node)) =
                generic_member_comparison(node, self.lw.src)
            {
                self.emit_generic_comparison_member(node, &base_path, &member_name, call_node);
                return;
            }
            self.binary_operator(node);
        } else if nk == ks.control_transfer_statement || nk == ks.statements || nk == ks.assignment
        {
            self.contextual(node);
        } else if nk == ks.array_literal {
            self.literal_init(node, "arrayLiteral", true);
        } else if nk == ks.line_string_literal || nk == ks.multi_line_string_literal {
            if !self.text(node).contains("\\(") {
                self.literal_init(node, "stringLiteral", false);
                return;
            }
            self.interpolated_string_literal(node);
        } else if nk == ks.dictionary_literal {
            self.literal_init(node, "dictionaryLiteral", false);
        } else if nk == ks.equality_expression
            || nk == ks.additive_expression
            || nk == ks.multiplicative_expression
            || nk == ks.infix_expression
        {
            self.binary_operator(node);
        } else {
            // Fall through to children.
        }
        for_each_named_child_cursor(cursor, |child_cursor| {
            if !ks.is_walk_leaf(child_cursor.node().kind_id()) {
                self.walk_cursor(child_cursor);
            }
        });
    }

    /// Emits `Ty.init(<label>:)` for an array, dictionary or string literal whose contextual type
    /// is a non-stdlib type (or a same-file `ExpressibleByArrayLiteral` type when `check_array_elem`).
    fn literal_init(&mut self, node: AstNode<'_>, label: &str, check_array_elem: bool) {
        let Some(ty) = self.expected.get(&node.id()).cloned() else {
            return;
        };
        let base = type_path(unwrap_optional_type(&ty));
        let key = self.lw.resolver.resolve(base, self.owner_name());
        let matches = (!base.is_empty() && !stdlib::is_type(base))
            || (check_array_elem && self.lw.members.array_literal_elem.contains_key(&key));
        if matches {
            let site = CallSite::new(
                "init".to_owned(),
                Some(key),
                Vec::new(),
                Some(self.callable),
                node.span(),
            )
            .with_arg_labels(vec![Some(label.to_owned())])
            .with_arg_count(1);
            self.lw.hir.calls.push(site);
        }
    }

    /// Emits `Ty.init(stringInterpolation:)` and `Ty.StringInterpolation.appendInterpolation(...)`
    /// for an interpolated string literal whose contextual type is a non-stdlib type (Swift
    /// `ExpressibleByStringInterpolation`).
    fn interpolated_string_literal(&mut self, node: AstNode<'_>) {
        let Some(ty) = self.expected.get(&node.id()).cloned() else {
            return;
        };
        let base = type_path(unwrap_optional_type(&ty));
        if base.is_empty() || stdlib::is_type(base) {
            return;
        }
        let key = self.lw.resolver.resolve(base, self.owner_name());
        let init_site = CallSite::new(
            "init".to_owned(),
            Some(key.clone()),
            Vec::new(),
            Some(self.callable),
            node.span(),
        )
        .with_arg_labels(vec![Some("stringInterpolation".to_owned())])
        .with_arg_count(1);
        self.lw.hir.calls.push(init_site);

        let ks = kinds();
        let fs = fields();
        let interp_receiver = format!("{key}.StringInterpolation");
        let mut cursor = node.walk();
        if cursor.goto_first_child() {
            let mut group_labels: Vec<Option<String>> = Vec::new();
            let mut group_span: Option<Span> = None;
            let flush = |labels: &mut Vec<Option<String>>,
                         span: &mut Option<Span>,
                         calls: &mut Vec<CallSite>| {
                if !labels.is_empty()
                    && let Some(sp) = span.take()
                {
                    let arg_count = u32::try_from(labels.len()).unwrap_or(u32::MAX);
                    let site = CallSite::new(
                        "appendInterpolation".to_owned(),
                        Some(interp_receiver.clone()),
                        Vec::new(),
                        Some(self.callable),
                        sp,
                    )
                    .with_arg_labels(mem::take(labels))
                    .with_arg_count(arg_count);
                    calls.push(site);
                }
            };
            loop {
                let child = AstNode::new(cursor.node());
                if child.kind_id() == ks.interpolated_expression {
                    if group_span.is_none() {
                        group_span = Some(child.span());
                    }
                    let mut pending_label: Option<String> = None;
                    for_each_fielded_child(child, |fid, part| {
                        if fid == fs.name
                            || fid == fs.reference_specifier
                            || part.kind_id() == ks.value_argument_label
                        {
                            let lbl = self.text(part).trim_matches('`');
                            pending_label = (!lbl.is_empty() && lbl != "_").then(|| lbl.to_owned());
                        } else if fid == fs.value {
                            group_labels.push(pending_label.take());
                        } else {
                            // Other syntax inside interpolation.
                        }
                    });
                } else if self.text(child) != "," {
                    flush(&mut group_labels, &mut group_span, &mut self.lw.hir.calls);
                } else {
                    // Comma separating arguments within the same `\(...)` interpolation.
                }
                if !cursor.goto_next_sibling() {
                    break;
                }
            }
            flush(&mut group_labels, &mut group_span, &mut self.lw.hir.calls);
        }
    }

    /// Records the contextual type of the value of a `return`, of a single-expression body
    /// and of an assignment to `self` or a typed local.
    fn contextual(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let nk = node.kind_id();
        let (value, ty) = if nk == ks.control_transfer_statement {
            (node.child_by_field_id(fs.result), self.returns.clone())
        } else if nk == ks.statements {
            let single = node.named_child_count() == 1
                && node.parent().is_some_and(|parent| {
                    let pk = parent.kind_id();
                    pk == ks.function_body
                        || pk == ks.computed_property
                        || pk == ks.computed_getter
                        || pk == ks.lambda_literal
                });
            (
                first_named_child(node).filter(|_| single),
                self.returns.clone(),
            )
        } else {
            let (target_opt, result_opt) = two_fields(node, fs.target, fs.result);
            let target = target_opt.and_then(first_named_child);
            let ty = target
                .and_then(|assigned| self.infer_type(assigned).or_else(|| self.render(assigned)))
                .filter(|rendered| rendered != "_");
            (result_opt, ty)
        };
        if let (Some(typed), Some(tuple_tys)) = (value, self.return_tuple.clone())
            && (nk == ks.control_transfer_statement || nk == ks.statements)
        {
            self.expect_tuple(typed, &tuple_tys);
        } else if let (Some(typed), Some(context)) = (value, ty) {
            self.expect(typed, &context);
        } else {
            // No contextual return type for this statement.
        }
    }

    /// Propagates tuple element types into a `tuple_expression` (`return (.init(...), x)`).
    fn expect_tuple(&mut self, node: AstNode<'_>, tuple_tys: &[Option<String>]) {
        let ks = kinds();
        let fs = fields();
        let nk = node.kind_id();
        if nk == ks.try_expression
            || nk == ks.await_expression
            || nk == ks.unsafe_expression
            || nk == ks.parenthesized_expression
        {
            if let Some(inner) = node
                .child_by_field_id(fs.expr)
                .or_else(|| last_named_child(node))
            {
                self.expect_tuple(inner, tuple_tys);
            }
        } else if nk == ks.tuple_expression {
            let mut idx = 0_usize;
            for_each_named_child(node, |elem| {
                if let Some(Some(ty)) = tuple_tys.get(idx) {
                    let val = elem.child_by_field_id(fs.value).unwrap_or(elem);
                    self.expect(val, ty);
                }
                idx = idx.saturating_add(1);
            });
        } else {
            // Other expression.
        }
    }

    /// Records `ty` as the contextual type of `node` and of the branches it evaluates to.
    pub(crate) fn expect(&mut self, node: AstNode<'_>, ty: &str) {
        let ks = kinds();
        let fs = fields();
        let nk = node.kind_id();
        if nk == ks.try_expression
            || nk == ks.await_expression
            || nk == ks.unsafe_expression
            || nk == ks.parenthesized_expression
        {
            if let Some(inner) = node
                .child_by_field_id(fs.expr)
                .or_else(|| last_named_child(node))
            {
                self.expect(inner, ty);
            }
        } else if nk == ks.ternary_expression {
            let (true_branch, false_branch) = two_fields(node, fs.if_true, fs.if_false);
            if let Some(branch) = true_branch {
                self.expect(branch, ty);
            }
            if let Some(branch) = false_branch {
                self.expect(branch, ty);
            }
        } else if nk == ks.nil_coalescing_expression {
            for_each_named_child(node, |branch| self.expect(branch, ty));
        } else if nk == ks.array_literal {
            drop(self.expected.insert(node.id(), ty.to_owned()));
            let elem = element_type(ty).or_else(|| {
                let key = self.lw.resolver.resolve(type_path(ty), self.owner_name());
                self.lw.members.array_literal_elem.get(&key).cloned()
            });
            if let Some(elem_ty) = elem {
                for_each_named_child(node, |value| self.expect(value, &elem_ty));
            }
        } else if nk == ks.switch_statement || nk == ks.switch_expression {
            for_each_named_child(node, |entry| {
                if entry.kind_id() != ks.switch_entry {
                    return;
                }
                if let Some(stmts) =
                    find_named_child(entry, |child| child.kind_id() == ks.statements)
                {
                    if stmts.named_child_count() == 1
                        && let Some(only) = first_named_child(stmts)
                    {
                        self.expect(only, ty);
                    }
                } else if let Some(expr) =
                    find_last_named_child(entry, |child| child.kind_id() != ks.switch_pattern)
                {
                    self.expect(expr, ty);
                } else {
                    // Empty switch case body.
                }
            });
        } else if nk == ks.dictionary_literal {
            drop(self.expected.insert(node.id(), ty.to_owned()));
            if let Some(inner) = ty
                .strip_prefix("Dictionary<")
                .and_then(|rest| rest.strip_suffix('>'))
                && let Some((key_ty, val_ty)) = split_top_level_comma(inner)
            {
                let key_trimmed = key_ty.trim();
                let val_trimmed = val_ty.trim();
                for_each_fielded_child(node, |fid, child| {
                    if fid == fs.key {
                        self.expect(child, key_trimmed);
                    } else if fid == fs.value {
                        self.expect(child, val_trimmed);
                    } else {
                        // Other child.
                    }
                });
            }
        } else if nk == ks.call_expression || nk == ks.navigation_expression {
            drop(self.expected.insert(node.id(), ty.to_owned()));
            if let Some(root) = leading_dot_chain_root(node, self.lw.src)
                && root.id() != node.id()
            {
                drop(self.expected.insert(root.id(), ty.to_owned()));
            }
        } else {
            drop(self.expected.insert(node.id(), ty.to_owned()));
        }
    }

    /// Propagates a workspace-wide contextual outer-call argument reference (`ctx`) into
    /// `node` (and through wrapper/array-literal expressions) for implicit member calls
    /// (`.foo(...)`, `[.bar(...)]`) whose expected type is not known in this file.
    fn expect_contextual_arg(&mut self, node: AstNode<'_>, ctx: ContextualArg) {
        let ks = kinds();
        let fs = fields();
        let nk = node.kind_id();
        if nk == ks.parenthesized_expression
            || nk == ks.try_expression
            || nk == ks.await_expression
            || nk == ks.unsafe_expression
        {
            if let Some(inner) = node
                .child_by_field_id(fs.expr)
                .or_else(|| last_named_child(node))
            {
                self.expect_contextual_arg(inner, ctx);
            }
        } else if nk == ks.ternary_expression {
            let (true_branch, false_branch) = two_fields(node, fs.if_true, fs.if_false);
            if let Some(branch) = true_branch {
                self.expect_contextual_arg(branch, ctx);
            }
            if let Some(branch) = false_branch {
                self.expect_contextual_arg(branch, ctx);
            }
        } else if nk == ks.nil_coalescing_expression {
            for_each_named_child(node, |branch| self.expect_contextual_arg(branch, ctx));
        } else if nk == ks.array_literal {
            if !ctx.unwrap_element {
                let elem_ctx = ContextualArg::new(ctx.call_span, ctx.arg_index, true);
                for_each_named_child(node, |value| self.expect_contextual_arg(value, elem_ctx));
            }
        } else if nk == ks.switch_statement || nk == ks.switch_expression {
            for_each_named_child(node, |entry| {
                if entry.kind_id() != ks.switch_entry {
                    return;
                }
                if let Some(stmts) =
                    find_named_child(entry, |child| child.kind_id() == ks.statements)
                {
                    if stmts.named_child_count() == 1
                        && let Some(only) = first_named_child(stmts)
                    {
                        self.expect_contextual_arg(only, ctx);
                    }
                } else if let Some(expr) =
                    find_last_named_child(entry, |child| child.kind_id() != ks.switch_pattern)
                {
                    self.expect_contextual_arg(expr, ctx);
                } else {
                    // Empty switch case body.
                }
            });
        } else {
            let _: Option<ContextualArg> = self.expected_args.insert(node.id(), ctx);
        }
    }

    /// Emits an operator call for a binary operator expression (`a == b`, `a < b`, `a - b`,
    /// `a |> b`): custom `infix_expression` operators emit a bare call, while standard
    /// overloadable binary operators emit a call on the LHS receiver when neither operand is
    /// a literal/`nil` and the LHS is not a known primitive scalar.
    /// Emits a binary operator call (`lhs op rhs`) when `lhs` is not a primitive scalar and
    /// propagates contextual types into implicit-member operands.
    #[expect(
        clippy::too_many_lines,
        reason = "handles custom infix operators, contextual dot operands, and scalar/optional filters"
    )]
    fn binary_operator(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let (Some(raw_lhs), Some(raw_rhs)) = two_fields(node, fs.lhs, fs.rhs) else {
            return;
        };
        let Some(op) = binary_operator_token(node, raw_lhs, raw_rhs, self.lw.src) else {
            return;
        };
        let is_standard = matches!(
            op,
            "==" | "!=" | "<" | "<=" | ">" | ">=" | "+" | "-" | "*" | "/"
        );
        if !is_standard {
            if node.kind_id() != ks.infix_expression || is_builtin_non_overload_op(op) {
                return;
            }
            let site = CallSite::new(
                op.to_owned(),
                None,
                Vec::new(),
                Some(self.callable),
                node.span(),
            )
            .with_arg_labels(vec![None, None])
            .with_arg_count(2);
            self.lw.hir.calls.push(site);
            return;
        }
        let lhs = unwrap_non_dot_prefix(raw_lhs, self.lw.src);
        let rhs = unwrap_non_dot_prefix(raw_rhs, self.lw.src);
        if matches!(op, "==" | "!=" | "<" | "<=" | ">" | ">=") {
            let lhs_is_dot = self.text(lhs).starts_with('.');
            let rhs_is_dot = self.text(rhs).starts_with('.');
            if rhs_is_dot
                && !lhs_is_dot
                && !self.expected.contains_key(&raw_rhs.id())
                && !self.expected.contains_key(&rhs.id())
            {
                let ctx_ty = self.infer_type(lhs).or_else(|| {
                    self.render(lhs)
                        .filter(|rendered| !rendered.is_empty() && rendered != UNKNOWN_RECEIVER)
                });
                if let Some(ty) = ctx_ty {
                    self.expect(raw_rhs, &ty);
                    self.expect(rhs, &ty);
                }
            } else if lhs_is_dot
                && !rhs_is_dot
                && !self.expected.contains_key(&raw_lhs.id())
                && !self.expected.contains_key(&lhs.id())
            {
                let ctx_ty = self.infer_type(rhs).or_else(|| {
                    self.render(rhs)
                        .filter(|rendered| !rendered.is_empty() && rendered != UNKNOWN_RECEIVER)
                });
                if let Some(ty) = ctx_ty {
                    self.expect(raw_lhs, &ty);
                    self.expect(lhs, &ty);
                }
            } else {
                // Neither side is an untyped leading-dot member expression.
            }
        }
        if ks.is_literal_or_nil(lhs.kind_id())
            || ks.is_literal_or_nil(rhs.kind_id())
            || self.text(lhs) == "nil"
            || self.text(rhs) == "nil"
        {
            return;
        }
        // Propagate contextual types to implicit-member operands (`.now() + amount`,
        // `.now() - self.lastReadTime`, `duration <= .nanoseconds(0)`).
        let lhs_is_dot = is_implicit_member_expr(lhs, self.lw.src);
        let rhs_is_dot = is_implicit_member_expr(rhs, self.lw.src);
        if lhs_is_dot && !self.expected.contains_key(&lhs.id()) {
            let ctx_ty = self.expected.get(&node.id()).cloned().or_else(|| {
                matches!(op, "-" | "==" | "!=" | "<" | "<=" | ">" | ">=")
                    .then(|| self.infer_type(rhs))
                    .flatten()
            });
            if let Some(ty) = ctx_ty {
                self.expect(lhs, &ty);
            } else if !self.expected_args.contains_key(&lhs.id())
                && let Some(ctx_arg) = self.expected_args.get(&node.id()).copied()
            {
                let _: Option<ContextualArg> = self.expected_args.insert(lhs.id(), ctx_arg);
            } else {
                // No contextual type or enclosing argument for LHS.
            }
        }
        if rhs_is_dot
            && rhs.kind_id() == ks.call_expression
            && !self.expected.contains_key(&rhs.id())
        {
            let ctx_ty = self
                .infer_type(lhs)
                .or_else(|| self.expected.get(&node.id()).cloned());
            if let Some(ty) = ctx_ty {
                self.expect(rhs, &ty);
            }
        }
        // Implicit member comparisons (`state == .finished`) compare enum cases, not custom ops.
        if rhs.kind_id() == ks.prefix_expression && self.text(rhs).starts_with('.') {
            return;
        }
        let lhs_ty = self.infer_type(lhs).or_else(|| {
            lhs_is_dot
                .then(|| self.expected.get(&lhs.id()).cloned())
                .flatten()
        });
        if lhs_ty.as_deref().is_some_and(|ty| {
            stdlib::is_primitive_scalar(type_path(ty))
                || (matches!(op, "==" | "!=") && ty.starts_with("Optional<"))
        }) {
            return;
        }
        if matches!(op, "==" | "!=") && (self.is_optional_expr(lhs) || self.is_optional_expr(rhs)) {
            return;
        }
        if lhs.kind_id() == ks.simple_identifier {
            let lhs_name = self.text(lhs);
            let is_ordering = matches!(op, "<" | "<=" | ">" | ">=");
            let cross_file_self_prop = is_ordering
                && self.owner_name().is_some()
                && !self.in_stdlib_extension()
                && !starts_uppercase(lhs_name)
                && !lhs_name.starts_with('$')
                && !self.lw.members.functions.contains(lhs_name)
                && !self.lw.members.globals.contains(lhs_name);
            if !self.locals.contains_key(lhs_name)
                && !self.is_member(lhs_name)
                && !cross_file_self_prop
            {
                return;
            }
            let has_lambda_param = matches!(
                self.sources.get(lhs_name),
                Some(BindingSource::LambdaParam {
                    call: _,
                    arg_index: _,
                    param_index: _,
                    declared: _,
                })
            );
            if lhs_name.starts_with('$') && lhs_ty.is_none() && !has_lambda_param {
                return;
            }
        }
        let Some(qualifier) = self
            .render(lhs)
            .or_else(|| lhs_is_dot.then(|| lhs_ty.clone()).flatten())
        else {
            return;
        };
        if qualifier == UNKNOWN_RECEIVER || stdlib::is_primitive_scalar(&qualifier) {
            return;
        }
        let site = CallSite::new(
            op.to_owned(),
            Some(qualifier),
            Vec::new(),
            Some(self.callable),
            node.span(),
        )
        .with_arg_labels(vec![None, None])
        .with_arg_count(2);
        self.lw.hir.calls.push(site);
    }

    /// Handles `consume_expression`: when `copy` or `consume` is used as a local variable or
    /// property receiver (`copy.merge(...)`, `copy.prop`), Tree-sitter Swift parses it as a
    /// `consume_expression` whose `expr` is `.merge(...)` / `.prop`. Recover the receiver call
    /// or property access; otherwise walk the operand of a genuine `copy x` / `consume x`.
    fn consume_expr(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let raw = self.text(node);
        let recv_name = if raw.starts_with("copy.") {
            Some("copy")
        } else if raw.starts_with("consume.") {
            Some("consume")
        } else {
            None
        };
        if let Some(recv) = recv_name
            && let Some(expr) = node
                .child_by_field_id(fs.expr)
                .or_else(|| last_named_child(node))
        {
            let ek = expr.kind_id();
            if ek == ks.call_expression
                && let Some(callee) = first_named_child(expr)
                && callee.kind_id() == ks.prefix_expression
                && self.text(callee).starts_with('.')
                && let Some(target) = callee.child_by_field_id(fs.target)
            {
                let name = self.text(target).trim_matches('`').to_owned();
                let suffix = find_named_child(expr, |child| child.kind_id() == ks.call_suffix);
                let callbacks = suffix.map_or_else(Vec::new, |sfx| self.callback_args(sfx));
                let site_span = call_site_span(callee, expr, self.lw.src);
                let qual = self.render_name(recv);
                self.emit_at(&name, Some(qual), expr, site_span, callbacks);
                if let Some(sfx) = suffix {
                    self.walk_call_suffix(sfx, site_span, None, None, None);
                }
                return;
            }
            if ek == ks.prefix_expression
                && self.text(expr).starts_with('.')
                && let Some(target) = expr.child_by_field_id(fs.target)
            {
                let name = self.text(target).trim_matches('`');
                let qual = self.render_name(recv);
                let site = CallSite::new(
                    name.to_owned(),
                    Some(qual),
                    Vec::new(),
                    Some(self.callable),
                    target.span(),
                )
                .with_arg_labels(vec![Some("<property>".to_owned())])
                .with_arg_count(0);
                self.lw.hir.calls.push(site);
                return;
            }
        }
        for_each_named_child(node, |child| self.walk(child));
    }

    /// Emits a read of an implicit member (`.name`) of the contextual type, where known: it
    /// runs the getter when `name` is a static computed property.
    fn implicit_member(&mut self, node: AstNode<'_>) {
        let Some(raw_target) = node.child_by_field_id(fields().target) else {
            return;
        };
        let target = unwrap_non_dot_prefix(raw_target, self.lw.src);
        if target.kind_id() != kinds().simple_identifier {
            self.walk(target);
            return;
        }
        if let Some(ty) = self.expected.get(&node.id()).cloned() {
            let name = self.text(target).trim_matches('`').to_owned();
            let key = self.lw.resolver.resolve(type_path(&ty), self.owner_name());
            if self.lw.members.has_prop(&key, &name) && !self.lw.members.is_computed(&key, &name) {
                return;
            }
            self.emit(&name, Some(ty), node, Vec::new());
        } else if let Some(ctx) = self.expected_args.get(&node.id()).copied() {
            let name = self.text(target).trim_matches('`').to_owned();
            self.emit_contextual_at(&name, ctx, node, node.span(), Vec::new());
        } else {
            // No contextual type or enclosing call argument for this implicit member read.
        }
    }

    /// Emits a property-access call for `receiver.prop` so the resolver links reads of
    /// workspace computed properties (same-file and cross-file) to their getters, while
    /// skipping known same-file stored properties, tuple indices (`.0`), and metatype keywords.
    fn property_access(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let Some(name) = navigation_suffix_name(node, self.lw.src).map(|raw| raw.trim_matches('`'))
        else {
            return;
        };
        if matches!(name, "self" | "Type" | "Protocol")
            || name
                .bytes()
                .next()
                .is_some_and(|byte| byte.is_ascii_digit())
        {
            return;
        }
        let (Some(raw_target), suffix_opt) = two_fields(node, fs.target, fs.suffix) else {
            return;
        };
        let target = unwrap_non_dot_prefix(raw_target, self.lw.src);
        let static_type = (target.kind_id() == ks.simple_identifier
            && starts_uppercase(self.text(target))
            && !self.locals.contains_key(self.text(target)))
        .then(|| self.text(target).to_owned());
        if let Some(ty) = static_type.or_else(|| self.infer_type(target)) {
            let path = ty.split('<').next().unwrap_or(&ty).trim();
            let key = self.lw.resolver.resolve(path, self.owner_name());
            if self.lw.members.has_prop(&key, name) && !self.lw.members.is_computed(&key, name) {
                return;
            }
            if stdlib::is_primitive_scalar(path) {
                return;
            }
        }
        if let Some(qualifier) = self.render(target)
            && qualifier != UNKNOWN_RECEIVER
            && !stdlib::is_primitive_scalar(&qualifier)
        {
            let site_span = suffix_opt.map_or_else(|| node.span(), |sfx| span_between(sfx, node));
            self.emit_at(name, Some(qualifier), node, site_span, Vec::new());
        }
    }

    /// Emits a call for a bare read of a computed property of the enclosing type.
    fn implicit_self_access(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let name = self.text(node).trim_matches('`');
        let is_value = node.parent().is_none_or(|parent| {
            let pk = parent.kind_id();
            pk != ks.value_argument_label
                && pk != ks.navigation_suffix
                && pk != ks.pattern
                && pk != ks.value_binding_pattern
                && pk != ks.parameter
                && pk != ks.lambda_parameter
                && pk != ks.enum_entry
                && pk != ks.capture_list_item
                && pk != ks.key_path_expression
        });
        if is_value
            && !self.locals.contains_key(name)
            && !self.nested.contains_key(name)
            && !starts_uppercase(name)
            && let Some(owner) = self.owner_name()
        {
            let known_computed = self.lw.members.is_computed(owner, name);
            let cross_file_prop = !known_computed
                && !self.in_static_method
                && !self.in_stdlib_extension()
                && !self.lw.members.has_prop(owner, name)
                && !self.lw.members.has_method(owner, name)
                && !self.lw.members.functions.contains(name)
                && !self.lw.members.globals.contains(name)
                && !stdlib::is_builtin_function(name)
                && !matches!(
                    name,
                    "self" | "Self" | "super" | "nil" | "true" | "false" | "_"
                );
            if known_computed || cross_file_prop {
                self.emit(name, Some("self".to_owned()), node, Vec::new());
            }
        }
    }

    /// Expands a leading function-local `typealias` segment (`VoidNode.Builder` ->
    /// `_HashNode<Key, Void>.Builder`).
    fn expand_local_alias(&self, ty: &str) -> String {
        if self.local_aliases.is_empty() {
            return ty.to_owned();
        }
        let head_end = ty.find(['.', '<']).unwrap_or(ty.len());
        let (head, rest) = ty.split_at(head_end);
        self.local_aliases
            .get(head)
            .map_or_else(|| ty.to_owned(), |target| format!("{target}{rest}"))
    }

    /// Records a function-local `typealias Name = Target` in `self.local_aliases`.
    fn local_typealias(&mut self, node: AstNode<'_>) {
        let fs = fields();
        let mut alias_opt = None;
        let mut target_opt = None;
        for_each_fielded_child(node, |fid, child| {
            if fid == fs.name {
                if alias_opt.is_none() {
                    alias_opt = Some(child);
                } else if target_opt.is_none() {
                    target_opt = Some(child);
                } else {
                    // Additional name field.
                }
            }
        });
        let (Some(alias_node), Some(target_node)) = (alias_opt, target_opt) else {
            return;
        };
        let alias_name = self.text(alias_node).trim_matches('`').to_owned();
        if let Some(target_ty) = canonical(target_node, self.lw.src, self.owner_name()) {
            let substituted = substitute_in(&target_ty, &self.generics);
            if !alias_name.is_empty() && !substituted.is_empty() {
                drop(self.local_aliases.insert(alias_name, substituted));
            }
        }
    }

    /// When `self.init(label: ...)` does not match any `init` declared on `owner` in this file
    /// (and `owner` declares at least one explicit `init`), returns `owner`'s unique non-stdlib
    /// inherited protocol/base so delegating to a protocol-extension initializer resolves.
    fn delegated_protocol_init_base(&self, owner: &str, call: AstNode<'_>) -> Option<String> {
        let key = self.lw.resolver.resolve(owner, self.owner_name());
        let overloads = self
            .lw
            .members
            .callable_params
            .get(&(key.clone(), "init".to_owned()))?;
        let (call_labels, arg_count) = self.arg_labels(call, "init")?;
        let count = usize::try_from(arg_count).ok()?;
        let matched_here = overloads.iter().any(|params| {
            let required = params
                .iter()
                .filter(|(_, _, has_default)| !*has_default)
                .count();
            if count < required || count > params.len() {
                return false;
            }
            let mut p_idx: usize = 0;
            for want in &call_labels {
                let mut found = false;
                while let Some((have, _, has_default)) = params.get(p_idx) {
                    p_idx = p_idx.saturating_add(1);
                    if want == have {
                        found = true;
                        break;
                    }
                    if !*has_default {
                        return false;
                    }
                }
                if !found {
                    return false;
                }
            }
            params
                .get(p_idx..)
                .is_none_or(|rest| rest.iter().all(|(_, _, has_default)| *has_default))
        });
        if matched_here {
            return None;
        }
        let bases: Vec<&String> = self
            .lw
            .resolver
            .primary_inherits
            .get(&key)?
            .iter()
            .filter(|base| !stdlib::is_type(base))
            .collect();
        match bases.as_slice() {
            [only] => Some((*only).clone()),
            _ => None,
        }
    }

    /// Lowers a local `let` / `var` declaration.
    #[expect(
        clippy::too_many_lines,
        reason = "handles typed/untyped locals, closures, shadowing, and tuple destructuring"
    )]
    fn local_property(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let self_type = self.owner.as_ref().map(|own| own.name.clone());
        let scope = node.parent().unwrap_or(node);
        for entry in property_entries(node, self.lw.src, self_type.as_deref()) {
            let entry_type = entry
                .type_name
                .as_deref()
                .map(|ty| self.expand_local_alias(ty));
            if let Some(value) = entry.value {
                if value.kind_id() == ks.lambda_literal
                    && let Some(fn_ty) = entry_type
                        .as_deref()
                        .and_then(|raw| self.resolve_fn_type(raw, None))
                {
                    self.lambda(value, None, Some(&fn_ty), None);
                } else {
                    if let Some(ty) = entry_type.as_deref() {
                        self.expect(value, ty);
                    }
                    self.walk(value);
                }
            }
            if let Some(computed) = entry.computed {
                self.walk(computed);
            }
            if let Some(name) = entry.name {
                let resolved_entry_type = match entry_type {
                    Some(ty) if ty == "Optional" => entry
                        .value
                        .and_then(|val| self.infer_type(val))
                        .map_or(Some(ty), |val_ty| Some(format!("Optional<{val_ty}>"))),
                    other => other,
                };
                let has_explicit_ty = resolved_entry_type.is_some();
                let (source, ty) = match resolved_entry_type {
                    Some(ty) => (
                        Some(BindingSource::ExplicitType {
                            type_name: ty.clone(),
                        }),
                        Some(ty),
                    ),
                    None => entry.value.map_or((None, None), |value| {
                        let mut src = self.value_source(value);
                        if let (Some(bound), Some(prev_ty)) = (
                            src.as_mut(),
                            self.locals.get(&name).and_then(Option::as_deref),
                        ) {
                            rewrite_shadowed_source(bound, &name, prev_ty);
                        }
                        (src, self.infer_type(value))
                    }),
                };
                if !has_explicit_ty
                    && self.locals.contains_key(&name)
                    && entry.value.is_some_and(|val| {
                        val.kind_id() == ks.simple_identifier && self.text(val) == name
                    })
                {
                    continue;
                }
                let is_opt = entry.is_optional
                    || (!has_explicit_ty
                        && entry.value.is_some_and(|val| self.is_optional_expr(val)));
                self.bind(&name, source, ty, entry.name_node, scope);
                if is_opt {
                    let _: bool = self.optional_locals.insert(name);
                }
            } else {
                let tuple_tys =
                    find_named_child(node, |child| child.kind_id() == ks.type_annotation)
                        .or_else(|| {
                            find_named_child(node, |child| child.kind_id() == ks.pattern).and_then(
                                |pat| {
                                    find_named_child(pat, |child| {
                                        child.kind_id() == ks.type_annotation
                                    })
                                },
                            )
                        })
                        .and_then(|annot| {
                            find_named_child(annot, |child| ks.is_type_kind(child.kind_id()))
                        })
                        .and_then(|ty_node| {
                            tuple_element_types(ty_node, self.lw.src, self_type.as_deref())
                        });
                if let Some(tys) = tuple_tys {
                    let mut names = Vec::new();
                    collect_pattern_names(entry.name_node, self.lw.src, &mut names);
                    for (idx, (name, at)) in names.into_iter().enumerate() {
                        let elem_ty = tys
                            .get(idx)
                            .and_then(Option::as_deref)
                            .map(|ty| self.expand_local_alias(ty));
                        let source = elem_ty.as_ref().map(|ty| BindingSource::ExplicitType {
                            type_name: ty.clone(),
                        });
                        self.bind(name, source, elem_ty, at, scope);
                    }
                } else {
                    self.bind_pattern_names(entry.name_node, scope);
                }
            }
        }
    }

    /// Folds a nested local `func` into the enclosing callable so calls inside it are
    /// attributed to the enclosing callable, while binding its parameters in its own scope.
    fn nested_function(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let Some(name_node) = node.child_by_field_id(fs.name) else {
            return;
        };
        let name = self.text(name_node).trim_matches('`').to_owned();
        let self_type = self.owner_name().map(str::to_owned);
        let saved_generics = self.generics.clone();
        for (param, bound) in generic_constraints(node, self.lw.src) {
            drop(self.generics.insert(param, bound));
        }
        let mut last_ret = None;
        for_each_fielded_child(node, |fid, child| {
            if fid == fs.name && ks.is_type_kind(child.kind_id()) {
                last_ret = Some(child);
            }
        });
        let ret_ty = last_ret
            .and_then(|ty| canonical(ty, self.lw.src, self_type.as_deref()))
            .map(|ty| substitute_in(&ty, &self.generics));
        drop(self.nested.insert(name, ret_ty.clone()));
        let saved_locals = self.locals.clone();
        let saved_sources = self.sources.clone();
        let saved_optional = self.optional_locals.clone();
        let saved_returns = mem::replace(&mut self.returns, ret_ty);
        let saved_nested = self.nested.clone();
        let mut last_param_ty: Option<String> = None;
        for_each_fielded_child(node, |fid, child| {
            if child.kind_id() == ks.parameter {
                if let Some((_, param_name, ty)) =
                    parameter(child, self.lw.src, self_type.as_deref(), &self.generics)
                {
                    let is_opt =
                        find_last_named_child(child, |part| ks.is_type_kind(part.kind_id()))
                            .is_some_and(|ty_node| is_optional_type(ty_node, self.lw.src));
                    last_param_ty = Some(ty.clone());
                    self.bind_param(&param_name, &ty, is_opt, child, node);
                } else {
                    last_param_ty = None;
                }
            } else if fid == fs.default_value {
                if let Some(ty) = last_param_ty
                    .as_deref()
                    .filter(|ty| !ty.is_empty() && !ty.starts_with('<'))
                {
                    self.expect(child, ty);
                }
                self.walk(child);
            } else {
                // Other children are handled below as the function body.
            }
        });
        if let Some(body) = node.child_by_field_id(fs.body) {
            self.walk(body);
        }
        self.locals = saved_locals;
        self.sources = saved_sources;
        self.optional_locals = saved_optional;
        self.generics = saved_generics;
        self.returns = saved_returns;
        self.nested = saved_nested;
    }

    /// Lowers `for item in collection { ... }`.
    fn for_statement(&mut self, node: AstNode<'_>) {
        let fs = fields();
        let (collection_opt, item_opt) = two_fields(node, fs.collection, fs.item);
        if let Some(collection) = collection_opt {
            self.walk(collection);
        }
        if let Some(item) = item_opt {
            let elem = collection_opt
                .and_then(|collection| self.infer_type(collection))
                .and_then(|ty| element_type(&ty));
            let collection = collection_opt.and_then(|collection| self.render(collection));
            match item.child_by_field_id(fs.bound_identifier) {
                Some(ident) => {
                    let source = element_source(elem.clone(), collection);
                    let name = self.text(ident);
                    self.bind(name, source, elem, ident, node);
                }
                None => {
                    if let Some((base_elem, base_rendered)) =
                        collection_opt.and_then(|col| self.enumerated_collection(col))
                    {
                        let mut names = Vec::new();
                        collect_pattern_names(item, self.lw.src, &mut names);
                        match names.as_slice() {
                            [(idx_name, idx_at), (val_name, val_at)] => {
                                self.bind(
                                    idx_name,
                                    Some(BindingSource::ExplicitType {
                                        type_name: "Int".to_owned(),
                                    }),
                                    Some("Int".to_owned()),
                                    *idx_at,
                                    node,
                                );
                                let val_src = element_source(base_elem.clone(), base_rendered);
                                self.bind(val_name, val_src, base_elem, *val_at, node);
                            }
                            [(val_name, val_at)] => {
                                // `for (_, item) in seq.enumerated()` where `_` was skipped.
                                let val_src = element_source(base_elem.clone(), base_rendered);
                                self.bind(val_name, val_src, base_elem, *val_at, node);
                            }
                            _ => self.bind_pattern_names(item, node),
                        }
                    } else {
                        self.bind_pattern_names(item, node);
                    }
                }
            }
        }
        for_each_fielded_child(node, |fid, child| {
            if child.is_named() && fid != fs.collection && fid != fs.item {
                self.walk(child);
            }
        });
    }

    /// If `collection` is `seq.enumerated()`, returns `(element_type(seq), render(seq))` so
    /// `for (index, item) in seq.enumerated()` binds `index: Int` and `item: Element`.
    fn enumerated_collection(
        &self,
        collection: AstNode<'_>,
    ) -> Option<(Option<String>, Option<String>)> {
        let ks = kinds();
        let fs = fields();
        let inner = unwrap_non_dot_prefix(collection, self.lw.src);
        if inner.kind_id() != ks.call_expression {
            return None;
        }
        let callee = first_named_child(inner)?;
        if callee.kind_id() != ks.navigation_expression
            || navigation_suffix_name(callee, self.lw.src)? != "enumerated"
        {
            return None;
        }
        let target = callee.child_by_field_id(fs.target)?;
        let elem = self.infer_type(target).and_then(|ty| element_type(&ty));
        let rendered = self.render(target);
        Some((elem, rendered))
    }

    /// Binds every name a (tuple / enum case) pattern introduces as untyped.
    fn bind_pattern_names(&mut self, pattern: AstNode<'_>, scope: AstNode<'_>) {
        let mut names = Vec::new();
        collect_pattern_names(pattern, self.lw.src, &mut names);
        if let [(name, at)] = names.as_slice()
            && let Some(ty_node) = find_cast_pattern_type(pattern)
            && let Some(raw_ty) = canonical(ty_node, self.lw.src, self.owner_name())
            && !raw_ty.is_empty()
            && !raw_ty.starts_with('<')
        {
            let resolved = self.lw.resolver.resolve(&raw_ty, self.owner_name());
            self.bind(
                name,
                Some(BindingSource::ExplicitType {
                    type_name: resolved.clone(),
                }),
                Some(resolved),
                *at,
                scope,
            );
            return;
        }
        for (name, at) in names {
            self.bind(name, None, None, at, scope);
        }
    }

    /// Binds every name a (tuple / enum case) pattern introduces, typing `.failure(err)` as
    /// `Error` and other enum associated-value patterns from the enclosing `switch` scrutinee.
    fn bind_case_pattern(&mut self, pattern: AstNode<'_>, scope: AstNode<'_>) {
        let ks = kinds();
        if let Some((name, at)) = failure_case_binding(pattern, self.lw.src) {
            self.bind(
                name,
                Some(BindingSource::ExplicitType {
                    type_name: "Error".to_owned(),
                }),
                Some("Error".to_owned()),
                at,
                scope,
            );
            return;
        }
        if let Some(scrutinee) = self.switch_scrutinee.clone()
            && let Some((case_name, bindings)) = enum_case_bindings(pattern, self.lw.src)
        {
            if case_name == "some" && bindings.len() == 1 {
                if let Some(&(name, at)) = bindings.first() {
                    if name == scrutinee && self.locals.contains_key(name) {
                        let _: bool = self.optional_locals.remove(name);
                    } else if scrutinee == "self"
                        && let Some(wrapped) = self
                            .generics
                            .get("Wrapped")
                            .filter(|bound| !bound.is_empty())
                            .cloned()
                    {
                        self.bind(
                            name,
                            Some(BindingSource::ExplicitType {
                                type_name: wrapped.clone(),
                            }),
                            Some(wrapped),
                            at,
                            scope,
                        );
                    } else {
                        self.bind(
                            name,
                            Some(BindingSource::Alias { target: scrutinee }),
                            None,
                            at,
                            scope,
                        );
                    }
                }
                return;
            }
            let scrutinee_enum = self
                .switch_scrutinee_type
                .as_deref()
                .map(|ty| self.lw.resolver.resolve(type_path(ty), self.owner_name()));
            for (idx, (name, at)) in bindings.into_iter().enumerate() {
                let payload_key = format!("{case_name}~payload{idx}");
                let expr = format!("{scrutinee}.{payload_key}");
                self.bind(
                    name,
                    Some(BindingSource::FieldAccess { expr }),
                    None,
                    at,
                    scope,
                );
                if let Some(enum_key) = scrutinee_enum.as_deref()
                    && let Some(ret_ty) = self.lw.members.prop_fn_return(enum_key, &payload_key)
                {
                    let resolved = self.lw.resolver.resolve(ret_ty, Some(enum_key));
                    self.bind_fn_return(name, resolved);
                }
            }
            return;
        }
        if let Some(scrutinees) = self.switch_scrutinee_tuple.clone() {
            let inner = if pattern.kind_id() == ks.switch_pattern {
                first_named_child(pattern).unwrap_or(pattern)
            } else {
                pattern
            };
            let mut elems = Vec::new();
            for_each_named_child(inner, |child| {
                if child.kind_id() == ks.pattern {
                    elems.push(child);
                }
            });
            if elems.len() == scrutinees.len() {
                for (elem_pat, scrutinee) in elems.into_iter().zip(scrutinees) {
                    let prev = mem::replace(&mut self.switch_scrutinee, scrutinee);
                    let prev_tuple = self.switch_scrutinee_tuple.take();
                    self.bind_case_pattern(elem_pat, scope);
                    self.switch_scrutinee = prev;
                    self.switch_scrutinee_tuple = prev_tuple;
                }
                return;
            }
        }
        self.bind_pattern_names(pattern, scope);
    }

    /// Lowers a `switch` statement or expression, tracking its rendered scrutinee for
    /// associated-value case bindings (`case let .someCase(x)`).
    fn switch_stmt(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let expr = node.child_by_field_id(fs.expr);
        let rendered = expr.and_then(|subject| self.render(subject));
        let scrutinee_ty = expr.and_then(|subject| self.infer_type(subject));
        let rendered_tuple = expr
            .filter(|subject| subject.kind_id() == ks.tuple_expression)
            .and_then(|subject| {
                let mut elems = Vec::new();
                for_each_named_child(subject, |elem| {
                    let val = elem.child_by_field_id(fs.value).unwrap_or(elem);
                    elems.push(self.render(val));
                });
                (elems.len() >= 2).then_some(elems)
            });
        if let Some(subject) = expr {
            self.walk(subject);
        }
        let prev = mem::replace(&mut self.switch_scrutinee, rendered);
        let prev_ty = mem::replace(&mut self.switch_scrutinee_type, scrutinee_ty);
        let prev_tuple = mem::replace(&mut self.switch_scrutinee_tuple, rendered_tuple);
        let expr_id = expr.map(AstNode::id);
        for_each_named_child(node, |child| {
            if Some(child.id()) != expr_id {
                self.walk(child);
            }
        });
        self.switch_scrutinee = prev;
        self.switch_scrutinee_type = prev_ty;
        self.switch_scrutinee_tuple = prev_tuple;
    }

    /// Lowers a `case` / `catch` body: names bound by its patterns shadow outer names.
    fn pattern_scope(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let scrutinee_ctx = self
            .switch_scrutinee_type
            .clone()
            .or_else(|| self.switch_scrutinee.clone());
        for_each_named_child(node, |child| {
            let ck = child.kind_id();
            if ck == ks.switch_pattern || ck == ks.catch_keyword || ck == ks.pattern {
                self.bind_case_pattern(child, node);
                if ck == ks.switch_pattern
                    && let Some(ty) = scrutinee_ctx.as_deref()
                {
                    self.expect_switch_pattern_dots(child, ty);
                }
            }
        });
        if node.kind_id() == ks.catch_block && node.child_by_field_id(fields().error).is_none() {
            // `catch` without an explicit pattern binds an implicit `error: Error`.
            self.bind(
                "error",
                Some(BindingSource::ExplicitType {
                    type_name: "Error".to_owned(),
                }),
                Some("Error".to_owned()),
                node,
                node,
            );
        }
        for_each_named_child(node, |child| self.walk(child));
    }

    /// Propagates the switch scrutinee's type onto leading-dot pattern expressions (`case .inet:`,
    /// `case .some(.inet):`) so static computed property patterns resolve to their getters.
    fn expect_switch_pattern_dots(&mut self, pattern: AstNode<'_>, ty: &str) {
        let ks = kinds();
        let pk = pattern.kind_id();
        if pk == ks.prefix_expression && self.text(pattern).starts_with('.') {
            self.expect(pattern, ty);
            return;
        }
        if pk == ks.pattern
            && self.text(pattern).trim_start().starts_with('.')
            && let Some(ident) =
                find_named_child(pattern, |child| child.kind_id() == ks.simple_identifier)
            && !any_named_child(pattern, |child| {
                let ck = child.kind_id();
                ck == ks.pattern || ck == ks.value_binding_pattern || ck == ks.call_suffix
            })
        {
            let name = self.text(ident).trim_matches('`');
            if !name.is_empty() && !matches!(name, "some" | "none") {
                let clean_ty = unwrap_optional_type(ty).to_owned();
                let key = self
                    .lw
                    .resolver
                    .resolve(type_path(&clean_ty), self.owner_name());
                if !self.lw.members.has_prop(&key, name) || self.lw.members.is_computed(&key, name)
                {
                    self.emit(name, Some(clean_ty), pattern, Vec::new());
                }
                return;
            }
        }
        for_each_named_child(pattern, |child| {
            self.expect_switch_pattern_dots(child, ty);
        });
    }

    /// Lowers `if` / `guard` / `while` statements, binding optional-binding conditions and
    /// `case` pattern bindings.
    #[expect(
        clippy::too_many_lines,
        reason = "handles if/guard/while optional bindings, enum case patterns, and shorthand rebinds"
    )]
    fn conditional(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let scope = if node.kind_id() == ks.guard_statement {
            node.parent().unwrap_or(node)
        } else {
            node
        };
        let mut pending: Option<AstNode<'_>> = None;
        let mut pending_case: Option<AstNode<'_>> = None;
        let mut pending_case_name: Option<String> = None;
        let mut saw_equals = false;
        let mut saw_failure_case = false;
        for_each_fielded_child(node, |fid, child| {
            let ck = child.kind_id();
            if fid == fs.bound_identifier {
                self.finish_shorthand(pending.take(), scope);
                pending = Some(child);
                pending_case = None;
                pending_case_name = None;
                saw_equals = false;
                saw_failure_case = false;
            } else if fid == fs.condition {
                if ck == ks.tok_eq {
                    saw_equals = true;
                    saw_failure_case = false;
                } else if ck == ks.value_binding_pattern {
                    if failure_case_binding(child, self.lw.src).is_some() {
                        self.bind_case_pattern(child, scope);
                    } else if enum_case_bindings(child, self.lw.src).is_some() {
                        pending_case = Some(child);
                    } else {
                        self.bind_case_pattern(child, scope);
                    }
                } else {
                    self.walk(child);
                    if saw_equals && let Some(ident) = pending.take() {
                        let name = self.text(ident);
                        if ck == ks.simple_identifier
                            && self.text(child) == name
                            && self.locals.contains_key(name)
                        {
                            // `guard let x = x` / `if let x = x` unwraps the existing local `x`;
                            // re-binding `x` to `FieldAccess("x")` would create a self-loop.
                        } else {
                            let source = self.value_source(child);
                            let ty = self.infer_type(child);
                            self.bind(name, source, ty, ident, scope);
                        }
                        let _: bool = self.optional_locals.remove(name);
                    } else if saw_equals && let Some(case_pat) = pending_case.take() {
                        let rendered = self.render(child);
                        if let Some(case_name) = pending_case_name.take()
                            && let Some(scrutinee) = rendered
                        {
                            let mut names = Vec::new();
                            collect_pattern_names(case_pat, self.lw.src, &mut names);
                            for (idx, (name, at)) in names.into_iter().enumerate() {
                                let expr = format!("{scrutinee}.{case_name}~payload{idx}");
                                self.bind(
                                    name,
                                    Some(BindingSource::FieldAccess { expr }),
                                    None,
                                    at,
                                    scope,
                                );
                            }
                        } else {
                            let prev = mem::replace(&mut self.switch_scrutinee, rendered);
                            self.bind_case_pattern(case_pat, scope);
                            self.switch_scrutinee = prev;
                        }
                    } else if ck == ks.simple_identifier && !saw_equals {
                        if self.text(child) == "failure" {
                            saw_failure_case = true;
                        } else if child
                            .prev_sibling()
                            .is_some_and(|sib| sib.kind_id() == ks.tok_dot)
                        {
                            pending_case_name = Some(self.text(child).trim_matches('`').to_owned());
                        } else {
                            // Plain identifier inside a condition expression.
                        }
                    } else if ck == ks.pattern || ck == ks.switch_pattern {
                        if saw_failure_case {
                            let mut names = Vec::new();
                            collect_pattern_names(child, self.lw.src, &mut names);
                            if let [(name, at)] = names.as_slice() {
                                self.bind(
                                    name,
                                    Some(BindingSource::ExplicitType {
                                        type_name: "Error".to_owned(),
                                    }),
                                    Some("Error".to_owned()),
                                    *at,
                                    scope,
                                );
                            } else {
                                self.bind_case_pattern(child, scope);
                            }
                            saw_failure_case = false;
                        } else if !saw_equals
                            && (pending_case_name.is_some()
                                || enum_case_bindings(child, self.lw.src).is_some())
                        {
                            pending_case = Some(child);
                        } else {
                            self.bind_case_pattern(child, scope);
                        }
                    } else if child.is_named() {
                        saw_failure_case = false;
                        pending_case_name = None;
                    } else {
                        // Punctuation tokens like `(` between `.failure` and `(error)`.
                    }
                    saw_equals = false;
                }
            } else {
                // Other child.
            }
        });
        if let Some(case_pat) = pending_case.take() {
            self.bind_case_pattern(case_pat, scope);
        }
        self.finish_shorthand(pending, scope);
        for_each_named_child(node, |child| {
            // `else if` nests the next `if_statement`.
            let ck = child.kind_id();
            if ck == ks.statements || ck == ks.else_branch || ck == ks.if_statement {
                self.walk(child);
            }
        });
    }

    /// Handles the `if let x {` shorthand, which rebinds `x` unwrapped.
    fn finish_shorthand(&mut self, ident: Option<AstNode<'_>>, scope: AstNode<'_>) {
        let Some(at) = ident else {
            return;
        };
        let name = self.text(at);
        if self.locals.contains_key(name) {
            let _: bool = self.optional_locals.remove(name);
            return;
        }
        let ty = self.infer_type(at);
        let source = self.value_source(at);
        self.bind(name, source, ty, at, scope);
        let _: bool = self.optional_locals.remove(name);
    }

    /// Lowers a closure, binding its parameters (`$0` / `$1` / named) from `elem`,
    /// `declared_fn` or `lambda_ctx`.
    #[expect(
        clippy::too_many_lines,
        reason = "lowers capture list, closure parameters, return type, and body"
    )]
    fn lambda(
        &mut self,
        node: AstNode<'_>,
        elem: Option<&Elem>,
        declared_fn: Option<&str>,
        lambda_ctx: Option<LambdaCtx>,
    ) {
        let ks = kinds();
        let fs = fields();
        let mut capture_lists = Vec::new();
        let mut fn_type_opt = None;
        for_each_named_child(node, |child| {
            let ck = child.kind_id();
            if ck == ks.capture_list {
                capture_lists.push(child);
            } else if ck == ks.lambda_function_type {
                if fn_type_opt.is_none() {
                    fn_type_opt = Some(child);
                }
                for_each_named_child(child, |inner| {
                    if inner.kind_id() == ks.capture_list {
                        capture_lists.push(inner);
                    }
                });
            } else {
                // Other child.
            }
        });
        for capture_list in capture_lists {
            for_each_named_child(capture_list, |item| {
                if item.kind_id() != ks.capture_list_item {
                    return;
                }
                let (name_field, val_field) = two_fields(item, fs.name, fs.value);
                let pair = name_field.zip(val_field).or_else(|| {
                    if !self.text(item).contains('=') {
                        return None;
                    }
                    let mut first = None;
                    let mut last = None;
                    for_each_named_child(item, |part| {
                        if part.kind_id() != ks.ownership_modifier {
                            if first.is_none() {
                                first = Some(part);
                            }
                            last = Some(part);
                        }
                    });
                    let (first_node, last_node) = (first?, last?);
                    (first_node.kind_id() == ks.simple_identifier)
                        .then_some((first_node, last_node))
                });
                if let Some((name_node, val_node)) = pair {
                    self.walk(val_node);
                    let alias = self.text(name_node).trim_matches('`');
                    let src = self.value_source(val_node);
                    let ty = self.infer_type(val_node);
                    self.bind(alias, src, ty, name_node, node);
                }
            });
        }
        let mut params = Vec::new();
        for_each_named_child(node, |child| {
            if child.kind_id() == ks.lambda_function_type {
                for_each_named_child(child, |inner| {
                    if inner.kind_id() == ks.lambda_function_type_parameters {
                        for_each_named_child(inner, |param| {
                            if param.kind_id() == ks.lambda_parameter {
                                params.push(param);
                            }
                        });
                    }
                });
            }
        });
        if params.is_empty() {
            let (ty0, src0) = lambda_arg_source(0, elem, declared_fn, lambda_ctx);
            self.bind("$0", src0, ty0, node, node);
            let need_second = elem.is_some_and(|known| known.indices.contains(&1))
                || ((declared_fn.is_some() || lambda_ctx.is_some())
                    && self.text(node).contains("$1"));
            if need_second {
                let (ty1, src1) = lambda_arg_source(1, elem, declared_fn, lambda_ctx);
                self.bind("$1", src1, ty1, node, node);
            }
            let need_third =
                (declared_fn.is_some() || lambda_ctx.is_some()) && self.text(node).contains("$2");
            if need_third {
                let (ty2, src2) = lambda_arg_source(2, elem, declared_fn, lambda_ctx);
                self.bind("$2", src2, ty2, node, node);
            }
        } else {
            for (idx, param) in params.into_iter().enumerate() {
                let fallback = lambda_arg_source(idx, elem, declared_fn, lambda_ctx);
                self.lambda_param(param, fallback, node);
            }
        }
        let saved_returns = self.returns.clone();
        let saved_return_tuple = self.return_tuple.clone();
        let lambda_ret_node = fn_type_opt.and_then(|ft| {
            let (ret_opt, params_opt) = two_fields(ft, fs.return_type, fs.params);
            ret_opt.or_else(|| {
                let params_id = params_opt
                    .or_else(|| {
                        find_named_child(ft, |child| {
                            child.kind_id() == ks.lambda_function_type_parameters
                        })
                    })
                    .map(AstNode::id);
                find_last_named_child(ft, |child| {
                    ks.is_type_kind(child.kind_id()) && Some(child.id()) != params_id
                })
            })
        });
        if let Some(ret_node) = lambda_ret_node {
            let self_ty = self.owner_name();
            if let Some(tuple_tys) = tuple_element_types(ret_node, self.lw.src, self_ty) {
                self.returns = None;
                self.return_tuple = Some(tuple_tys);
            } else {
                self.returns = canonical(ret_node, self.lw.src, self_ty).filter(|ty| ty != "Void");
                self.return_tuple = None;
            }
        }
        for_each_named_child(node, |child| {
            if child.kind_id() == ks.statements || child.is_error() {
                self.walk(child);
            }
        });
        self.returns = saved_returns;
        self.return_tuple = saved_return_tuple;
    }

    /// Binds one named closure parameter.
    fn lambda_param(
        &mut self,
        param: AstNode<'_>,
        (fallback_ty, fallback_src): (Option<String>, Option<BindingSource>),
        scope: AstNode<'_>,
    ) {
        let ks = kinds();
        let fs = fields();
        let mut name = None;
        let mut declared = None;
        for_each_fielded_child(param, |fid, child| {
            if fid != fs.name {
                return;
            }
            if child.kind_id() == ks.simple_identifier {
                name = Some(child);
            } else if let Some(ty) = canonical(child, self.lw.src, self.owner_name()) {
                declared = Some(ty);
            } else {
                // Unrecognized parameter type annotation.
            }
        });
        if let Some(ident) = name {
            let (ty, source) = declared.map_or_else(
                || (fallback_ty, fallback_src),
                |type_name| {
                    (
                        Some(type_name.clone()),
                        Some(BindingSource::ExplicitType { type_name }),
                    )
                },
            );
            let param_name = self.text(ident);
            self.bind(param_name, source, ty, ident, scope);
        }
    }

    /// Emits a constructor call for a generic nested type misparsed as a chained comparison
    /// (`(Outer.Inner < Arg) > (label: value)`), preserving argument labels and walking values.
    fn emit_generic_comparison_ctor(
        &mut self,
        node: AstNode<'_>,
        ctor_path: String,
        args_node: AstNode<'_>,
    ) {
        let fs = fields();
        let mut labels = Vec::new();
        let mut pending_label: Option<String> = None;
        let mut values = Vec::new();
        for_each_fielded_child(args_node, |fid, child| {
            if fid == fs.name {
                pending_label = Some(self.text(child).trim_matches('`').to_owned());
            } else if fid == fs.value {
                labels.push(pending_label.take());
                values.push(child);
            } else {
                // Other child.
            }
        });
        let call_span = node.span();
        let mut site = CallSite::new(
            "init".to_owned(),
            Some(ctor_path),
            Vec::new(),
            Some(self.callable),
            call_span,
        );
        if let Ok(count) = u32::try_from(labels.len()) {
            site = site.with_arg_labels(labels).with_arg_count(count);
        }
        self.lw.hir.calls.push(site);
        for (idx, value) in values.into_iter().enumerate() {
            if let Ok(arg_index) = u32::try_from(idx) {
                self.expect_contextual_arg(value, ContextualArg::new(call_span, arg_index, false));
            }
            self.walk(value);
        }
    }

    /// Emits a static member or nested constructor call for a generic type misparsed as a
    /// chained comparison (`(Base < Arg) > (.member(args))`).
    fn emit_generic_comparison_member(
        &mut self,
        node: AstNode<'_>,
        base_path: &str,
        member_name: &str,
        call_node: AstNode<'_>,
    ) {
        let ks = kinds();
        let suffix = find_named_child(call_node, |child| child.kind_id() == ks.call_suffix);
        let callbacks = suffix.map_or_else(Vec::new, |sfx| self.callback_args(sfx));
        let site_span = node.span();
        let callee_sig = if starts_uppercase(member_name) {
            let full_path = format!("{base_path}.{member_name}");
            if !self.synthesized_init(&full_path)
                && !self.matches_memberwise_init(&full_path, call_node)
            {
                self.emit_at(
                    "init",
                    Some(full_path.clone()),
                    call_node,
                    site_span,
                    callbacks,
                );
            }
            let key = self.lw.resolver.resolve(&full_path, self.owner_name());
            Some((key, "init".to_owned()))
        } else {
            self.emit_at(
                member_name,
                Some(base_path.to_owned()),
                call_node,
                site_span,
                callbacks,
            );
            let key = self.lw.resolver.resolve(base_path, self.owner_name());
            Some((key, member_name.to_owned()))
        };
        if let Some(sfx) = suffix {
            self.walk_call_suffix(sfx, site_span, None, callee_sig.as_ref(), None);
        }
    }

    /// Lowers `Foo<Int>(...)`.
    fn constructor(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let callee_sig = node
            .child_by_field_id(fields().constructed_type)
            .and_then(|ty| canonical(ty, self.lw.src, self.owner_name()))
            .map(|ty| {
                let path = type_path(&ty).to_owned();
                self.emit("init", Some(path.clone()), node, Vec::new());
                let key = self.lw.resolver.resolve(&path, self.owner_name());
                (key, "init".to_owned())
            });
        let node_span = node.span();
        for_each_named_child(node, |child| {
            if child.kind_id() == ks.constructor_suffix {
                self.walk_call_suffix(child, node_span, None, callee_sig.as_ref(), None);
            }
        });
    }

    /// Lowers a call expression (or a subscript, which parses the same way).
    fn call(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let Some(callee) = first_named_child(node) else {
            return;
        };
        let suffix = find_named_child(node, |child| child.kind_id() == ks.call_suffix);
        if is_subscript(node) {
            let base_ty = self.infer_type(callee);
            let skip_stdlib = base_ty.as_deref().is_some_and(|ty| {
                let head = type_path(unwrap_optional_type(ty));
                stdlib::is_type(head) || stdlib::is_primitive_scalar(head)
            });
            if !skip_stdlib
                && let Some(recv) = self.render(callee)
                && recv != UNKNOWN_RECEIVER
                && !stdlib::is_primitive_scalar(&recv)
            {
                let mut site = CallSite::new(
                    "subscript".to_owned(),
                    Some(recv),
                    Vec::new(),
                    Some(self.callable),
                    node.span(),
                );
                if let Some((labels, count)) = self.arg_labels(node, "subscript") {
                    site = site.with_arg_labels(labels).with_arg_count(count);
                }
                self.lw.hir.calls.push(site);
            }
            for_each_named_child(node, |child| self.walk(child));
            return;
        }
        let optional_call = callee
            .next_sibling()
            .is_some_and(|sib| !sib.is_named() && sib.kind_id() == ks.tok_question);
        let callbacks = suffix.map_or_else(Vec::new, |sfx| self.callback_args(sfx));
        let has_closure =
            suffix.is_some_and(|sfx| suffix_has_unannotated_lambda_param(sfx, self.lw.src));
        let site_span = call_site_span(callee, node, self.lw.src);
        let fn_ty = self.callee_fn_type(callee);
        let (elem, callee_sig) = if optional_call {
            // `name?(...)` invokes an optional closure property or variable, never a `func`.
            self.walk(callee);
            (None, None)
        } else {
            self.dispatch_callee(callee, node, site_span, callbacks, has_closure)
        };
        if let Some(sfx) = suffix {
            // When Tree-sitter splits `unsafe f(x) { ... }` or `let r = f(x) { ... }` into an
            // outer `call_expression` whose suffix holds only trailing closures, attach those
            // closures to the inner call's span and argument offset.
            let (suffix_span, arg_offset) =
                trailing_wrapper_call_context(callee, sfx, self.lw.src).unwrap_or((site_span, 0));
            self.walk_call_suffix_from(
                sfx,
                suffix_span,
                arg_offset,
                elem.as_ref(),
                callee_sig.as_ref(),
                fn_ty.as_deref(),
            );
        }
    }

    /// Dispatches the callee expression of `call`, unwrapping prefix (`!foo()`) and binary
    /// (`a + foo()`) wrappers produced by Tree-sitter Swift's operator precedence.
    fn dispatch_callee(
        &mut self,
        callee: AstNode<'_>,
        call: AstNode<'_>,
        site_span: Span,
        callbacks: Vec<String>,
        has_closure: bool,
    ) -> (Option<Elem>, Option<(String, String)>) {
        let ks = kinds();
        let fs = fields();
        let ck = callee.kind_id();
        if ck == ks.simple_identifier {
            self.bare_call(callee, call, site_span, callbacks, has_closure);
            let elem = self.bare_call_lambda_elem(callee, call);
            (elem, self.bare_callee_sig(callee))
        } else if ck == ks.navigation_expression {
            if let Some(target) = callee.child_by_field_id(fs.target) {
                self.walk(target);
            }
            let elem = self.member_call(callee, call, site_span, callbacks);
            let sig = self.member_callee_sig(callee);
            (elem, sig)
        } else if ck == ks.prefix_expression {
            if self.text(callee).starts_with('.') {
                let sig = self.implicit_member_call(callee, call, site_span, callbacks);
                (None, sig)
            } else if let Some(target) = callee.child_by_field_id(fs.target) {
                self.dispatch_callee(target, call, site_span, callbacks, has_closure)
            } else {
                self.walk(callee);
                (None, None)
            }
        } else if ck == ks.unsafe_expression
            || ck == ks.try_expression
            || ck == ks.await_expression
            || ck == ks.consume_expression
        {
            callee
                .child_by_field_id(fs.expr)
                .or_else(|| last_named_child(callee))
                .map_or((None, None), |inner| {
                    self.dispatch_callee(inner, call, site_span, callbacks, has_closure)
                })
        } else if ck == ks.additive_expression
            || ck == ks.multiplicative_expression
            || ck == ks.conjunction_expression
            || ck == ks.disjunction_expression
            || ck == ks.comparison_expression
            || ck == ks.equality_expression
            || ck == ks.nil_coalescing_expression
            || ck == ks.bitwise_operation
            || ck == ks.infix_expression
        {
            if ck == ks.comparison_expression
                || ck == ks.equality_expression
                || ck == ks.additive_expression
                || ck == ks.multiplicative_expression
                || ck == ks.infix_expression
            {
                self.binary_operator(callee);
            }
            let (lhs_field, rhs_field) = two_fields(callee, fs.lhs, fs.rhs);
            let lhs = lhs_field.or_else(|| first_named_child(callee));
            let rhs = rhs_field.or_else(|| {
                let lhs_id = lhs.map(AstNode::id);
                find_last_named_child(callee, |child| Some(child.id()) != lhs_id)
            });
            if let Some(left) = lhs {
                self.walk(left);
            }
            rhs.map_or((None, None), |right| {
                self.dispatch_callee(right, call, site_span, callbacks, has_closure)
            })
        } else if ck == ks.call_expression {
            self.walk(callee);
            if let Some(recv) = self.render(callee) {
                self.emit_at("callAsFunction", Some(recv), call, site_span, callbacks);
            }
            (None, None)
        } else {
            self.walk(callee);
            (None, None)
        }
    }

    /// Lowers a leading-dot implicit member call (`.init(...)`, `.flag(...)`), preferring the
    /// contextual type, then a unique same-file `static` owner, then [`ContextualArg`].
    fn implicit_member_call(
        &mut self,
        callee: AstNode<'_>,
        call: AstNode<'_>,
        site_span: Span,
        callbacks: Vec<String>,
    ) -> Option<(String, String)> {
        let target = callee.child_by_field_id(fields().target)?;
        let name = self.text(target).trim_matches('`').to_owned();
        if let Some(raw_ty) = self.expected.get(&call.id()).cloned() {
            let ty = if matches!(name.as_str(), "some" | "none") {
                raw_ty
            } else {
                unwrap_optional_type(&raw_ty).to_owned()
            };
            let expanded = self.expand_local_alias(&ty);
            let clean_ty = strip_generics(&expanded);
            let key = self.lw.resolver.resolve(&clean_ty, self.owner_name());
            if name != "init"
                || (!self.synthesized_init(&clean_ty)
                    && !self.matches_memberwise_init(&clean_ty, call))
            {
                self.emit_at(&name, Some(clean_ty), call, site_span, callbacks);
            }
            return Some((key, name));
        }
        if name != "init"
            && let Some((call_labels, arg_count)) = self.arg_labels(call, &name)
            && let Ok(count) = usize::try_from(arg_count)
            && let Some(owner) = self
                .lw
                .members
                .unique_static_owner(&name, &call_labels, count)
                .map(str::to_owned)
        {
            self.emit_at(&name, Some(owner.clone()), call, site_span, callbacks);
            return Some((owner, name));
        }
        if let Some(ctx) = self.expected_args.get(&call.id()).copied() {
            self.emit_contextual_at(&name, ctx, call, site_span, callbacks);
        }
        None
    }

    /// Walks a `call_suffix` / `constructor_suffix`, propagating same-file parameter types
    /// into value arguments and call-site [`LambdaCtx`] into closure arguments.
    fn walk_call_suffix(
        &mut self,
        suffix: AstNode<'_>,
        call_span: Span,
        elem: Option<&Elem>,
        callee_sig: Option<&(String, String)>,
        fn_ty: Option<&str>,
    ) {
        self.walk_call_suffix_from(suffix, call_span, 0, elem, callee_sig, fn_ty);
    }

    /// [`Self::walk_call_suffix`] starting at argument index `start_arg_index`.
    #[expect(
        clippy::too_many_lines,
        reason = "propagates parameter types and LambdaCtx across value args and trailing closures"
    )]
    fn walk_call_suffix_from(
        &mut self,
        suffix: AstNode<'_>,
        call_span: Span,
        start_arg_index: u32,
        elem: Option<&Elem>,
        callee_sig: Option<&(String, String)>,
        fn_ty: Option<&str>,
    ) {
        let ks = kinds();
        let fs = fields();
        let mut arg_index: u32 = start_arg_index;
        for_each_named_child(suffix, |child| {
            let ck = child.kind_id();
            if ck == ks.value_arguments {
                let mut value_args = Vec::new();
                for_each_named_child(child, |item| {
                    if item.kind_id() == ks.value_argument {
                        value_args.push(item);
                    }
                });
                let call_labels: Vec<Option<String>> = value_args
                    .iter()
                    .map(|arg| {
                        arg.child_by_field_id(fs.name)
                            .and_then(first_named_child)
                            .map(|ident| self.text(ident).trim_matches('`').to_owned())
                    })
                    .collect();
                let mut trailing_closures = 0_usize;
                for_each_named_child(suffix, |part| {
                    if part.kind_id() == ks.lambda_literal {
                        trailing_closures = trailing_closures.saturating_add(1);
                    }
                });
                let total_args = value_args.len().saturating_add(trailing_closures);
                for arg in value_args {
                    let current = arg_index;
                    arg_index = arg_index.saturating_add(1);
                    let (name_field, value_opt) = two_fields(arg, fs.name, fs.value);
                    let label = name_field
                        .and_then(first_named_child)
                        .map(|ident| self.text(ident).trim_matches('`'));
                    let Some(value) = value_opt else {
                        self.walk(arg);
                        continue;
                    };
                    let expected_ty = callee_sig
                        .and_then(|(owner_key, method_name)| {
                            let pos = usize::try_from(current).ok()?;
                            self.lw
                                .members
                                .param_type(
                                    owner_key,
                                    method_name,
                                    label,
                                    pos,
                                    (&call_labels, total_args),
                                )
                                .or_else(|| {
                                    self.lw
                                        .members
                                        .enum_cases
                                        .get(&(owner_key.clone(), method_name.clone()))
                                        .and_then(|payloads| payloads.get(pos))
                                        .map(String::as_str)
                                })
                        })
                        .map(str::to_owned)
                        .or_else(|| fn_ty.and_then(|ft| crate::fn_type_param(ft, current)))
                        .or_else(|| {
                            (current == 0 && label.is_none())
                                .then(|| {
                                    callee_sig
                                        .filter(|(_, method)| {
                                            matches!(method.as_str(), "append" | "insert")
                                        })
                                        .and_then(|_| elem.and_then(|el| el.ty.clone()))
                                })
                                .flatten()
                        });
                    if let Some(param_ty) = expected_ty
                        .as_deref()
                        .filter(|ty| !ty.is_empty() && !ty.starts_with('<'))
                    {
                        self.expect(value, param_ty);
                    } else {
                        self.expect_contextual_arg(
                            value,
                            ContextualArg::new(call_span, current, false),
                        );
                    }
                    if value.kind_id() == ks.lambda_literal {
                        let declared_fn = expected_ty
                            .as_deref()
                            .and_then(|raw| self.resolve_fn_type(raw, callee_sig));
                        self.lambda(
                            value,
                            elem,
                            declared_fn.as_deref(),
                            Some(LambdaCtx {
                                call_span,
                                arg_index: current,
                            }),
                        );
                    } else {
                        self.walk(value);
                    }
                }
            } else if ck == ks.lambda_literal {
                let current = arg_index;
                arg_index = arg_index.saturating_add(1);
                let declared_fn = callee_sig
                    .and_then(|(owner_key, method_name)| {
                        let pos = usize::try_from(current).ok()?;
                        let mut call_labels = Vec::new();
                        let mut trailing_closures = 0_usize;
                        for_each_named_child(suffix, |part| {
                            let pk = part.kind_id();
                            if pk == ks.value_arguments {
                                for_each_named_child(part, |item| {
                                    if item.kind_id() == ks.value_argument {
                                        call_labels.push(
                                            item.child_by_field_id(fs.name)
                                                .and_then(first_named_child)
                                                .map(|ident| {
                                                    self.text(ident).trim_matches('`').to_owned()
                                                }),
                                        );
                                    }
                                });
                            } else if pk == ks.lambda_literal {
                                trailing_closures = trailing_closures.saturating_add(1);
                            } else {
                                // Other child.
                            }
                        });
                        let total_args = call_labels.len().saturating_add(trailing_closures);
                        self.lw
                            .members
                            .trailing_closure_param_type(
                                owner_key,
                                method_name,
                                pos,
                                (&call_labels, total_args),
                            )
                            .map(str::to_owned)
                    })
                    .or_else(|| fn_ty.and_then(|ft| crate::fn_type_param(ft, current)))
                    .and_then(|raw| self.resolve_fn_type(&raw, callee_sig))
                    .filter(|resolved| !self.has_uninstantiated_fn_param(resolved, callee_sig));
                self.lambda(
                    child,
                    elem,
                    declared_fn.as_deref(),
                    Some(LambdaCtx {
                        call_span,
                        arg_index: current,
                    }),
                );
            } else {
                self.walk(child);
            }
        });
    }

    /// Returns the closure parameter [`Elem`] for standard library initializers like
    /// `Array(unsafeUninitializedCapacity: ...)` / `ContiguousArray(unsafeUninitializedCapacity: ...)`.
    fn bare_call_lambda_elem(&self, callee: AstNode<'_>, call: AstNode<'_>) -> Option<Elem> {
        let name = self.text(callee);
        if matches!(name, "Array" | "ContiguousArray")
            && self.arg_labels(call, "init").is_some_and(|(labels, _)| {
                labels.first().and_then(Option::as_deref) == Some("unsafeUninitializedCapacity")
            })
        {
            return Some(Elem {
                ty: Some("UnsafeMutableBufferPointer".to_owned()),
                collection: None,
                indices: &[0],
            });
        }
        stdlib_buffer_closure_param(name).map(|buf_ty| Elem {
            ty: Some(buf_ty.to_owned()),
            collection: None,
            indices: &[0],
        })
    }

    /// Returns `(owner_key, callee_name)` for a bare call when known in this file.
    fn bare_callee_sig(&self, callee: AstNode<'_>) -> Option<(String, String)> {
        let name = self.text(callee).trim_matches('`');
        if self.locals.contains_key(name) || self.nested.contains_key(name) {
            return None;
        }
        if starts_uppercase(name) {
            let raw = if name == "Self" {
                self.owner_name().unwrap_or(name)
            } else {
                self.generic_bound(name).unwrap_or(name)
            };
            let key = self.lw.resolver.resolve(raw, self.owner_name());
            return Some((key, "init".to_owned()));
        }
        if let Some(owner) = self.owner_name()
            && self.lw.members.has_method(owner, name)
        {
            return Some((owner.to_owned(), name.to_owned()));
        }
        if self.lw.members.functions.contains(name) {
            return Some((String::new(), name.to_owned()));
        }
        None
    }

    /// Returns `(owner_key, callee_name)` for a member call when the receiver type is locally known.
    fn member_callee_sig(&self, callee: AstNode<'_>) -> Option<(String, String)> {
        let name = navigation_suffix_name(callee, self.lw.src)?.trim_matches('`');
        let target = unwrap_non_dot_prefix(callee.child_by_field_id(fields().target)?, self.lw.src);
        let qualifier = self.render(target)?;
        if name == "init" {
            let owner = if qualifier == "self" {
                self.owner_name()?.to_owned()
            } else {
                self.lw.resolver.resolve(&qualifier, self.owner_name())
            };
            return Some((owner, "init".to_owned()));
        }
        if starts_uppercase(name) && is_type_path(&qualifier) {
            let path = format!("{qualifier}.{name}");
            let key = self.lw.resolver.resolve(&path, self.owner_name());
            return Some((key, "init".to_owned()));
        }
        let recv_ty = if is_type_path(&qualifier) {
            qualifier
        } else {
            self.infer_type(target)?
        };
        let key = self
            .lw
            .resolver
            .resolve(type_path(&recv_ty), self.owner_name());
        Some((key, name.to_owned()))
    }

    /// Emits a call to a bare name: a constructor, a closure property, or a function.
    fn bare_call(
        &mut self,
        callee: AstNode<'_>,
        node: AstNode<'_>,
        site_span: Span,
        callbacks: Vec<String>,
        has_closure: bool,
    ) {
        let name = self.text(callee);
        if self.nested.contains_key(name) {
            // Nested local functions are folded into the enclosing callable.
        } else if self.locals.contains_key(name) {
            self.emit_at(name, None, node, site_span, callbacks);
            let callable_value_local = self
                .locals
                .get(name)
                .and_then(Option::as_deref)
                .is_some_and(|ty| {
                    !ty.starts_with("func(")
                        && !stdlib::is_primitive_scalar(type_path(ty))
                        && self.callee_fn_type(callee).is_none()
                });
            if callable_value_local {
                self.emit_at(
                    "callAsFunction",
                    Some(name.to_owned()),
                    node,
                    site_span,
                    Vec::new(),
                );
            }
        } else if starts_uppercase(name)
            && !self
                .owner_name()
                .is_some_and(|owner| self.lw.members.has_method(owner, name))
            && !self.lw.members.functions.contains(name)
        {
            let ty = if name == "Self" {
                self.owner_name().unwrap_or(name).to_owned()
            } else {
                self.generic_bound(name).unwrap_or(name).to_owned()
            };
            if !self.synthesized_init(&ty) && !self.matches_memberwise_init(&ty, node) {
                self.emit_at("init", Some(ty), node, site_span, callbacks);
            }
        } else if !starts_uppercase(name)
            && !self.lw.members.functions.contains(name)
            && !self
                .owner_name()
                .is_some_and(|owner| self.lw.members.has_method(owner, name))
            && (self
                .returns
                .iter()
                .any(|ret| type_path(unwrap_optional_type(ret)) == name)
                || self
                    .expected
                    .get(&node.id())
                    .is_some_and(|ty| type_path(unwrap_optional_type(ty)) == name))
        {
            // Lowercase C-struct constructor (`timespec(timeAmount: ...)`, `sockaddr_in(...)`).
            self.emit_at("init", Some(name.to_owned()), node, site_span, callbacks);
        } else if let Some(owner) = self.owner_name()
            && self.lw.members.has_prop(owner, name)
            && !self.lw.members.has_method(owner, name)
        {
            if self.callee_fn_type(callee).is_none() {
                self.emit_at(
                    "callAsFunction",
                    Some(format!("self.{name}")),
                    node,
                    site_span,
                    callbacks,
                );
            } else {
                self.emit_at(name, Some("self".to_owned()), node, site_span, callbacks);
            }
        } else if has_closure
            && let Some(owner) = self.owner_name()
            && (self.lw.members.has_method(owner, name)
                || (!self.in_stdlib_extension()
                    && !self.in_static_method
                    && !self.lw.members.functions.contains(name)
                    && !stdlib::is_builtin_function(name)))
        {
            // Explicit `self` lets the core resolve `BindingSource::LambdaParam` from the method,
            // including cross-file extension methods (`_update { handle in ... }`).
            self.emit_at(name, Some("self".to_owned()), node, site_span, callbacks);
        } else if self.in_stdlib_extension()
            && !self.lw.members.functions.contains(name)
            && !stdlib::is_builtin_function(name)
            && (!name.starts_with('_')
                || self
                    .owner_name()
                    .is_some_and(|owner| self.lw.members.has_method(owner, name)))
        {
            // Inside `extension Collection { ... }` a bare `first { ... }` is a member of the
            // extended standard library type, not a workspace function of the same name.
            self.emit_at(name, Some("self".to_owned()), node, site_span, callbacks);
        } else if let Some(self_bound) = self
            .generics
            .get("Self")
            .filter(|bound| !bound.is_empty())
            .cloned()
            && self.lw.members.has_method(&self_bound, name)
        {
            self.emit_at(name, Some(self_bound), node, site_span, callbacks);
        } else if let Some(outer_owner) = self.enclosing_method_owner(name) {
            self.emit_at(name, Some(outer_owner), node, site_span, callbacks);
        } else {
            self.emit_at(name, None, node, site_span, callbacks);
        }
    }

    /// Returns `true` if `ty` resolves to a value type of this file that only has synthesized
    /// initializers: the core would otherwise match a conformed protocol's `init` instead.
    fn synthesized_init(&self, ty: &str) -> bool {
        let key = self.lw.resolver.resolve(ty, self.owner_name());
        self.lw.members.only_synthesized_init(&key)
    }

    /// Returns `true` if the body belongs to an extension of a standard library type.
    fn in_stdlib_extension(&self) -> bool {
        self.owner
            .as_ref()
            .is_some_and(|own| own.type_idx.is_none() && stdlib::is_type(&own.name))
    }

    /// Emits a `receiver.method(...)` call and returns the element type its trailing
    /// closure receives, if the receiver is a known collection or `Result`.
    #[expect(
        clippy::too_many_lines,
        reason = "handles init delegation, optional/callable receivers, and stdlib closure elem types"
    )]
    fn member_call(
        &mut self,
        callee: AstNode<'_>,
        node: AstNode<'_>,
        site_span: Span,
        callbacks: Vec<String>,
    ) -> Option<Elem> {
        let name = navigation_suffix_name(callee, self.lw.src)?;
        let target = unwrap_non_dot_prefix(callee.child_by_field_id(fields().target)?, self.lw.src);
        let qualifier = self
            .render(target)
            .unwrap_or_else(|| UNKNOWN_RECEIVER.to_owned());
        if name == "init" {
            let is_self_init = qualifier == "self";
            let mut init_owner = if is_self_init {
                self.owner_name().map_or(qualifier, str::to_owned)
            } else {
                qualifier
            };
            if is_self_init
                && let Some(proto_base) = self.delegated_protocol_init_base(&init_owner, node)
            {
                init_owner = proto_base;
            }
            // Inside an extension of an external/SDK type (e.g. `extension OperationQueue`),
            // a 0-arg `self.init()` delegates to the SDK's designated `init()`, never recursively
            // to a same-file `convenience init` whose parameters all have defaults.
            let sdk_zero_arg_delegation = is_self_init
                && self.in_stdlib_extension()
                && !self.lw.members.zero_arg_inits.contains(&init_owner)
                && self
                    .arg_labels(node, "init")
                    .is_some_and(|(labels, count)| labels.is_empty() && count == 0);
            if !sdk_zero_arg_delegation
                && !self.synthesized_init(&init_owner)
                && !self.matches_memberwise_init(&init_owner, node)
            {
                self.emit_at("init", Some(init_owner), node, site_span, callbacks);
            }
            return None;
        }
        if starts_uppercase(name) && is_type_path(&qualifier) {
            let path = format!("{qualifier}.{name}");
            if !self.synthesized_init(&path) && !self.matches_memberwise_init(&path, node) {
                self.emit_at("init", Some(path), node, site_span, callbacks);
            }
            return None;
        }
        let is_type_qual = is_type_path(&qualifier);
        if !starts_uppercase(name)
            && !is_type_qual
            && self.callee_fn_type(callee).is_none()
            && self.is_known_member_prop(target, name)
            && let Some(full_recv) = self.render(callee)
        {
            self.emit_at(
                "callAsFunction",
                Some(full_recv),
                node,
                site_span,
                callbacks,
            );
            return None;
        }
        if !starts_uppercase(name)
            && !is_type_qual
            && !matches!(name, "map" | "flatMap" | "unsafelyUnwrapped")
            && !self.text(callee).contains("?.")
            && !self.text(target).trim_end().ends_with('!')
            && !self.text(target).contains("??")
            && self.is_optional_expr(target)
        {
            self.emit_at(
                name,
                Some("Optional".to_owned()),
                node,
                site_span,
                callbacks,
            );
            return None;
        }
        self.emit_at(name, Some(qualifier), node, site_span, callbacks);
        if matches!(name, "mapError" | "flatMapError")
            && let Some(err_ty) = self.result_failure_type(target)
        {
            return Some(Elem {
                ty: Some(err_ty),
                collection: None,
                indices: &[0],
            });
        }
        if let Some(base_ty) = self.infer_type(target)
            && let Some(lib_ty) = crate::library_call_lambda_param(&base_ty, name)
        {
            return Some(Elem {
                ty: Some(lib_ty),
                collection: None,
                indices: &[0],
            });
        }
        if let Some(buf_ty) = stdlib_buffer_closure_param(name) {
            return Some(Elem {
                ty: Some(buf_ty.to_owned()),
                collection: None,
                indices: &[0],
            });
        }
        let indices = elem_param_indices(name);
        if !indices.is_empty() {
            let is_foreach = name.starts_with("forEach") || name.starts_with("mutatingForEach");
            let ty = self.infer_type(target).and_then(|base_ty| {
                element_type(&base_ty)
                    .or_else(|| is_foreach.then(|| single_generic_arg(&base_ty)).flatten())
            });
            return Some(Elem {
                ty,
                collection: self.render(target),
                indices,
            });
        }
        if matches!(name, "append" | "insert") {
            let ty = self.infer_type(target).and_then(|base_ty| {
                element_type(&base_ty).or_else(|| single_generic_arg(&base_ty))
            });
            if ty.is_some() {
                return Some(Elem {
                    ty,
                    collection: self.render(target),
                    indices: &[],
                });
            }
        }
        None
    }

    /// Returns bare function names passed as arguments (`map(transform)`) and emits
    /// qualified callable references (`map(Foo.init)`, `map(Foo.parse)`, `map(self.handle)`).
    fn callback_args(&mut self, suffix: AstNode<'_>) -> Vec<String> {
        let ks = kinds();
        let fs = fields();
        let mut out = Vec::new();
        for_each_named_child(suffix, |args| {
            if args.kind_id() != ks.value_arguments {
                return;
            }
            for_each_named_child(args, |arg| {
                let Some(value) = arg.child_by_field_id(fs.value) else {
                    return;
                };
                let vk = value.kind_id();
                if vk == ks.simple_identifier {
                    let name = self.text(value);
                    if self.nested.contains_key(name) {
                        // Nested local functions are folded into the enclosing callable.
                    } else if !self.locals.contains_key(name)
                        && !starts_uppercase(name)
                        && let Some(owner) = self.owner_name()
                        && self.lw.members.has_method(owner, name)
                        && !self.lw.members.has_prop(owner, name)
                    {
                        self.emit_ref(name, Some("self".to_owned()), value);
                    } else if !self.locals.contains_key(name)
                        && !starts_uppercase(name)
                        && !self.is_member(name)
                    {
                        out.push(name.to_owned());
                    } else {
                        // Local variable, type name or property: not a callable reference.
                    }
                } else if vk == ks.navigation_expression {
                    self.qualified_callback_ref(value);
                } else {
                    // Other value argument.
                }
            });
        });
        out
    }

    /// Emits a callable reference for a qualified value argument (`Foo.init`, `Foo.parse`,
    /// `self.handle`).
    fn qualified_callback_ref(&mut self, value: AstNode<'_>) {
        let Some(name) = navigation_suffix_name(value, self.lw.src) else {
            return;
        };
        let Some(target) = value.child_by_field_id(fields().target) else {
            return;
        };
        let Some(qualifier) = self.render(target) else {
            return;
        };
        if name == "init" && is_type_path(&qualifier) {
            let base = type_path(&qualifier);
            let root = base.split('.').next().unwrap_or(base);
            if !stdlib::is_type(base)
                && !stdlib::is_module(root)
                && !self.synthesized_init(&qualifier)
            {
                self.emit_ref("init", Some(qualifier), value);
            }
            return;
        }
        if is_type_path(&qualifier) && !starts_uppercase(name) {
            let key = self.lw.resolver.resolve(&qualifier, self.owner_name());
            if !self.lw.members.has_prop(&key, name) {
                self.emit_ref(name, Some(qualifier), value);
            }
            return;
        }
        if target.kind_id() == kinds().self_expression
            && let Some(owner) = self.owner_name()
            && self.lw.members.has_method(owner, name)
            && !self.lw.members.has_prop(owner, name)
        {
            self.emit_ref(name, Some("self".to_owned()), value);
        }
    }

    /// Pushes a callable value reference (not a property read and without call argument shapes).
    fn emit_ref(&mut self, callee: &str, qualifier: Option<String>, at: AstNode<'_>) {
        let name = callee.trim_matches('`');
        if name.is_empty() {
            return;
        }
        self.lw.hir.calls.push(CallSite::new(
            name.to_owned(),
            qualifier,
            Vec::new(),
            Some(self.callable),
            at.span(),
        ));
    }

    /// Returns the innermost enclosing outer type key (`Outer` when inside `Outer~Inner`) that
    /// declares a method named `name` in this file, when the current owner itself does not.
    fn enclosing_method_owner(&self, name: &str) -> Option<String> {
        let mut current = self.owner_name()?;
        if self.lw.members.has_method(current, name) || self.lw.members.has_prop(current, name) {
            return None;
        }
        while let Some((outer, _)) = current.rsplit_once('~') {
            if self.lw.members.has_method(outer, name) {
                return Some(outer.to_owned());
            }
            current = outer;
        }
        None
    }

    /// Returns `true` if `name` is a property or method of the enclosing type.
    fn is_member(&self, name: &str) -> bool {
        self.owner_name().is_some_and(|owner| {
            self.lw.members.has_prop(owner, name) || self.lw.members.has_method(owner, name)
        })
    }

    /// Returns the constraint of a generic parameter visible in this callable.
    fn generic_bound(&self, name: &str) -> Option<&str> {
        // An unconstrained parameter names no type; the marker keeps it from matching one.
        let bound = self.generics.get(name)?;
        Some(if bound.is_empty() {
            "<generic>"
        } else {
            bound.as_str()
        })
    }

    /// Pushes a call site using `at.span()`.
    fn emit(
        &mut self,
        callee: &str,
        qualifier: Option<String>,
        at: AstNode<'_>,
        callbacks: Vec<String>,
    ) {
        self.emit_at(callee, qualifier, at, at.span(), callbacks);
    }

    /// Pushes a call site with an explicit `site_span` (e.g. starting at `.method` on a
    /// multiline chained call so the call lands on the continuation line).
    fn emit_at(
        &mut self,
        callee: &str,
        qualifier: Option<String>,
        at: AstNode<'_>,
        site_span: Span,
        callbacks: Vec<String>,
    ) {
        let ks = kinds();
        // Backticks escape keywords used as names (`` `private` ``); they are not part of it.
        let name = callee.trim_matches('`');
        if name.is_empty() {
            return;
        }
        let plain = CallSite::new(
            name.to_owned(),
            qualifier,
            Vec::new(),
            Some(self.callable),
            site_span,
        );
        let ak = at.kind_id();
        let site = if ak == ks.call_expression || ak == ks.constructor_expression {
            match self.arg_labels(at, name) {
                Some((mut labels, count)) => {
                    if !is_awaited_call(at) && labels.len() == usize::try_from(count).unwrap_or(0) {
                        labels.push(Some("<sync>".to_owned()));
                    }
                    plain.with_arg_labels(labels).with_arg_count(count)
                }
                None => plain,
            }
        } else {
            // A read of a computed property runs its getter, and nothing else of that name.
            plain.with_property_access(true)
        };
        let call = if callbacks.is_empty() {
            site
        } else {
            site.with_callback_args(callbacks)
        };
        self.lw.hir.calls.push(call);
    }

    /// Pushes a contextual implicit-member call site (`.foo(...)` or `.prop`) whose receiver
    /// type is resolved workspace-wide from an enclosing call's parameter type.
    fn emit_contextual_at(
        &mut self,
        callee: &str,
        ctx: ContextualArg,
        at: AstNode<'_>,
        site_span: Span,
        callbacks: Vec<String>,
    ) {
        let ks = kinds();
        let name = callee.trim_matches('`');
        if name.is_empty() {
            return;
        }
        let plain = CallSite::new(
            name.to_owned(),
            None,
            Vec::new(),
            Some(self.callable),
            site_span,
        )
        .with_contextual_arg(ctx);
        let ak = at.kind_id();
        let site = if ak == ks.call_expression || ak == ks.constructor_expression {
            match self.arg_labels(at, name) {
                Some((mut labels, count)) => {
                    if !is_awaited_call(at) && labels.len() == usize::try_from(count).unwrap_or(0) {
                        labels.push(Some("<sync>".to_owned()));
                    }
                    plain.with_arg_labels(labels).with_arg_count(count)
                }
                None => plain,
            }
        } else {
            plain.with_property_access(true)
        };
        let call = if callbacks.is_empty() {
            site
        } else {
            site.with_callback_args(callbacks)
        };
        self.lw.hir.calls.push(call);
    }

    /// Returns the argument labels of a call (`None` entries for unlabelled arguments) and
    /// its argument count. The first trailing closure may bind a labelled parameter, so it
    /// is left out of the labels (the core takes skipped parameters as satisfied), except for
    /// standard collection methods whose sole trailing-closure label is canonical (`first { }`
    /// binds `where:`, never a non-closure overload like `first(matching:)`).
    fn arg_labels(&self, call: AstNode<'_>, callee: &str) -> Option<(Vec<Option<String>>, u32)> {
        let ks = kinds();
        let fs = fields();
        let suffix = find_named_child(call, |child| {
            let ck = child.kind_id();
            ck == ks.call_suffix || ck == ks.constructor_suffix
        })?;
        // In some positions (`let r = f(x) { ... }`, `unsafe f(x) { ... }`) the grammar wraps
        // the call, possibly under an expression marker, in a second `call_expression` whose
        // suffix holds only the trailing closures.
        let mut inner = call;
        while let Some(marker) = inner.parent().filter(|parent| {
            let pk = parent.kind_id();
            pk == ks.unsafe_expression || pk == ks.try_expression || pk == ks.await_expression
        }) {
            inner = marker;
        }
        let trailing = inner
            .parent()
            .filter(|parent| {
                parent.kind_id() == ks.call_expression
                    && first_named_child(*parent).is_some_and(|first| first.id() == inner.id())
            })
            .and_then(|parent| find_named_child(parent, |child| child.kind_id() == ks.call_suffix))
            .filter(|outer| !any_named_child(*outer, |part| part.kind_id() == ks.value_arguments));
        let mut labels = Vec::new();
        let mut closures = 0_usize;
        let mut closure_label = None;
        let mut collect_suffix = |sfx: AstNode<'_>| {
            for_each_named_child(sfx, |part| {
                let pk = part.kind_id();
                if pk == ks.value_arguments {
                    for_each_named_child(part, |arg| {
                        if arg.kind_id() != ks.value_argument {
                            return;
                        }
                        let mut saw_ref_specifier = false;
                        for_each_fielded_child(arg, |fid, spec| {
                            if fid != fs.reference_specifier {
                                return;
                            }
                            saw_ref_specifier = true;
                            let raw_label = first_named_child(spec)
                                .map_or_else(|| self.text(spec), |ident| self.text(ident))
                                .trim_matches('`');
                            let ref_label = (raw_label != "_").then(|| raw_label.to_owned());
                            labels.push(ref_label);
                        });
                        if !saw_ref_specifier {
                            let label = arg
                                .child_by_field_id(fs.name)
                                .and_then(first_named_child)
                                .map(|ident| self.text(ident).trim_matches('`').to_owned());
                            labels.push(label);
                        }
                    });
                } else if pk == ks.simple_identifier {
                    closure_label = Some(self.text(part).to_owned());
                } else if pk == ks.lambda_literal {
                    if closures > 0 {
                        labels.push(closure_label.take());
                    }
                    closures = closures.saturating_add(1);
                } else {
                    // Other suffix child.
                }
            });
        };
        collect_suffix(suffix);
        if let Some(extra) = trailing {
            collect_suffix(extra);
        }
        let inferred_trailing = labels
            .is_empty()
            .then(|| (closures == 1).then(|| stdlib_trailing_closure_label(callee)))
            .flatten()
            .flatten();
        if let Some(trailing_label) = inferred_trailing {
            labels.push(Some(trailing_label.to_owned()));
        }
        let unlabelled_first_closure = closures > 0 && inferred_trailing.is_none();
        let count = labels
            .len()
            .saturating_add(usize::from(unlabelled_first_closure));
        Some((labels, u32::try_from(count).ok()?))
    }

    /// Renders an expression as a receiver string the core can type (`self.store`,
    /// `client.send()`, `Foo`), or `None` if it has no such form.
    fn render(&self, node: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let nk = node.kind_id();
        if nk == ks.simple_identifier {
            Some(self.render_name(self.text(node)))
        } else if nk == ks.self_expression {
            if let Some(own) = self.owner.as_ref()
                && matches!(own.name.as_str(), "Optional" | "Swift.Optional")
                && let Some(wrapped) = own.self_type.as_deref()
            {
                return Some(wrapped.to_owned());
            }
            Some("self".to_owned())
        } else if nk == ks.super_expression {
            Some(
                self.owner
                    .as_ref()
                    .and_then(|own| own.superclass.clone())
                    .unwrap_or_else(|| "<super>".to_owned()),
            )
        } else if nk == ks.navigation_expression {
            self.render_navigation(node)
        } else if nk == ks.call_expression {
            self.render_call(node)
        } else if nk == ks.try_expression
            || nk == ks.await_expression
            || nk == ks.unsafe_expression
            || nk == ks.consume_expression
        {
            node.child_by_field_id(fs.expr)
                .or_else(|| last_named_child(node))
                .and_then(|inner| self.render(inner))
        } else if nk == ks.prefix_expression {
            if self.text(node).starts_with('.') {
                let ty = self.expected.get(&node.id())?;
                let target = node.child_by_field_id(fs.target)?;
                let name = self.text(target).trim_matches('`');
                let base = type_path(unwrap_optional_type(ty));
                (!base.is_empty() && !name.is_empty()).then(|| format!("{base}.{name}"))
            } else {
                node.child_by_field_id(fs.target)
                    .and_then(|inner| self.render(inner))
            }
        } else if nk == ks.postfix_expression {
            node.child_by_field_id(fs.target)
                .and_then(|inner| self.render(inner))
        } else if nk == ks.tuple_expression || nk == ks.parenthesized_expression {
            single_parenthesized(node).and_then(|inner| self.render(inner))
        } else if nk == ks.user_type {
            canonical(node, self.lw.src, self.owner_name()).map(|ty| type_path(&ty).to_owned())
        } else if nk == ks.infix_expression {
            custom_infix_op(node, self.lw.src).map(|op| format!("{op}()"))
        } else if nk == ks.comparison_expression {
            if let Some((base_path, member_name, _)) = generic_member_comparison(node, self.lw.src)
            {
                if starts_uppercase(&member_name) {
                    Some(format!("{base_path}.{member_name}"))
                } else {
                    Some(format!("{base_path}.{member_name}()"))
                }
            } else {
                self.infer_type(node).map(|ty| type_path(&ty).to_owned())
            }
        } else {
            self.infer_type(node).map(|ty| type_path(&ty).to_owned())
        }
    }

    /// Renders a bare identifier, making implicit `self` members explicit.
    fn render_name(&self, name: &str) -> String {
        if !self.locals.contains_key(name)
            && let Some(owner) = self.owner_name()
        {
            // Inside a constrained extension (`extension Protected where Value == Request.MutableState`),
            // render a generic-typed property directly as its constrained type so chains through it
            // (`value.state.canTransitionTo(...)`) resolve even though `Protected.value` is `Value`.
            if let Some(raw_prop_ty) = self.lw.members.prop_type(owner, name)
                && let Some(bound) = self.generics.get(raw_prop_ty)
                && !bound.is_empty()
            {
                return strip_generics(bound);
            }
            if self.lw.members.has_prop(owner, name)
                || (!starts_uppercase(name)
                    && !name.starts_with('$')
                    && !matches!(name, "self" | "super" | "Self")
                    && !self.nested.contains_key(name)
                    && !self.lw.members.functions.contains(name)
                    && !self.lw.members.globals.contains(name)
                    && !stdlib::is_module(name)
                    && !self.in_stdlib_extension())
            {
                return format!("self.{name}");
            }
        }
        if name == "Self" {
            return self.owner_name().unwrap_or(name).to_owned();
        }
        if let Some(target) = self.local_aliases.get(name) {
            return strip_generics(target);
        }
        self.generic_bound(name).unwrap_or(name).to_owned()
    }

    /// Renders `target.member`.
    fn render_navigation(&self, node: AstNode<'_>) -> Option<String> {
        let Some(member) = navigation_suffix_name(node, self.lw.src) else {
            let idx = navigation_suffix_tuple_index(node, self.lw.src)?;
            let target_node =
                unwrap_non_dot_prefix(node.child_by_field_id(fields().target)?, self.lw.src);
            let target = self.render(target_node)?;
            return Some(format!("{target}.{idx}"));
        };
        let target_node =
            unwrap_non_dot_prefix(node.child_by_field_id(fields().target)?, self.lw.src);
        if matches!(member, "first" | "last" | "pointee") {
            let eff_target = unwrap_array_init_arg(target_node, self.lw.src).unwrap_or(target_node);
            if let Some(elem) = self.infer_type(eff_target).and_then(|ty| element_type(&ty)) {
                return Some(strip_generics(&elem));
            }
            if eff_target.id() != target_node.id()
                && let Some(rendered) = self.render(eff_target)
            {
                return Some(format!("{rendered}[0]"));
            }
        }
        if matches!(member, "lowerBound" | "upperBound")
            && let Some(bound) = self
                .infer_type(target_node)
                .and_then(|ty| range_bound_type(&ty))
        {
            return Some(strip_generics(&bound));
        }
        if let Some(base_ty) = self.infer_type(target_node)
            && let Some(sdk_ty) = stdlib::sdk_property_type(type_path(&base_ty), member)
        {
            return Some(sdk_ty.to_owned());
        }
        if member == "lazy" {
            return self.render(target_node);
        }
        let target = self.render(target_node)?;
        if target.contains('<') && starts_uppercase(member) {
            let cleaned = strip_generics(&target);
            if is_type_path(&cleaned) {
                return Some(format!("{cleaned}.{member}"));
            }
        }
        if is_type_path(&target) {
            if stdlib::is_sdk_singleton(&target, member)
                && !self.lw.members.is_computed(&target, member)
            {
                return Some(target);
            }
            let key = self.lw.resolver.resolve(&target, self.owner_name());
            if !self.lw.resolver.defined.contains(&key)
                && let Some(prop_ty) = self.lw.members.prop_type(&key, member)
            {
                return Some(strip_generics(prop_ty));
            }
        }
        // `Outer.Inner` stays a path; the resolver turns it into the nested key.
        Some(format!("{target}.{member}"))
    }

    /// Renders a call used as a receiver (`a.b()`), or the constructed type (`Foo(...)`).
    #[expect(
        clippy::too_many_lines,
        reason = "handles subscripts, collection transforms, unwrapped prefixes, and member chains"
    )]
    fn render_call(&self, node: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        if is_subscript(node) {
            if let Some(ty) = self.infer_type(node) {
                return Some(strip_generics(&ty));
            }
            let base = first_named_child(node)?;
            if is_range_subscript(node) {
                return self.render(base);
            }
            return self.render(base).map(|rendered| format!("{rendered}[0]"));
        }
        if let Some(ty) = constructed_type(node, self.lw.src, self.owner_name())
            .or_else(|| self.call_fn_return_type(node))
            .or_else(|| self.keypath_call_type(node))
            .or_else(|| self.string_returning_call_type(node))
        {
            return Some(strip_generics(&ty));
        }
        if let Some(recv) = self.collection_preserving_call_receiver(node) {
            return self.render(recv);
        }
        if let Some(slice_ty) = self
            .collection_preserving_call_type(node)
            .filter(|ty| ty.starts_with("Slice<"))
        {
            return Some(strip_generics(&slice_ty));
        }
        if let Some(projected) = self.render_flatmap_projection(node) {
            return Some(projected);
        }
        if let Some(callee_nav) =
            first_named_child(node).filter(|child| child.kind_id() == ks.navigation_expression)
            && let Some(method) = navigation_suffix_name(callee_nav, self.lw.src)
            && let Some(target) = callee_nav.child_by_field_id(fs.target)
        {
            let eff_target = unwrap_non_dot_prefix(target, self.lw.src);
            if method == "joined"
                && let Some(base_ty) = self.infer_type(eff_target)
                && let Some(elem) = element_type(&base_ty)
                && !matches!(type_path(&elem), "String" | "Substring")
                && let Some(rendered) = self.render(eff_target)
            {
                return Some(format!("{rendered}[0]"));
            }
            if matches!(method, "map" | "compactMap" | "flatMap")
                && !self.is_optional_expr(eff_target)
                && let Some(base_ty) = self.infer_type(eff_target)
                && {
                    let base = type_path(&base_ty);
                    stdlib::is_collection_type(base)
                        || stdlib::supertypes(base).contains(&"Sequence")
                }
            {
                return Some("Array".to_owned());
            }
        }
        let mut callee = first_named_child(node)?;
        while {
            let ck = callee.kind_id();
            ck == ks.unsafe_expression
                || ck == ks.try_expression
                || ck == ks.await_expression
                || ck == ks.consume_expression
        } {
            let Some(inner) = callee
                .child_by_field_id(fs.expr)
                .or_else(|| last_named_child(callee))
            else {
                break;
            };
            callee = inner;
        }
        let ck = callee.kind_id();
        if ck == ks.call_expression {
            return self.render_call(callee);
        }
        if ck == ks.simple_identifier {
            let name = self.text(callee);
            if self.locals.contains_key(name) || self.nested.contains_key(name) {
                return None;
            }
            if self.owner_name().is_some()
                && !self.in_stdlib_extension()
                && !self.lw.members.functions.contains(name)
                && !stdlib::is_builtin_function(name)
            {
                Some(format!("self.{name}()"))
            } else {
                Some(format!("{name}()"))
            }
        } else if ck == ks.navigation_expression {
            self.render_navigation(callee)
                .map(|path| format!("{path}()"))
        } else if ck == ks.prefix_expression && self.text(callee).starts_with('.') {
            let ty = self.expected.get(&node.id())?;
            let target = callee.child_by_field_id(fs.target)?;
            let name = self.text(target).trim_matches('`');
            let base = type_path(unwrap_optional_type(ty));
            (!base.is_empty() && !name.is_empty()).then(|| format!("{base}.{name}()"))
        } else {
            None
        }
    }

    /// Infers the canonical type of an expression from local knowledge only.
    ///
    /// Each rule for a call asks for its receiver's type again, so within one inference every
    /// answer is kept: a chain of `n` calls (`Text("x").font(..).padding()..`) would otherwise
    /// take `3^n` steps.
    fn infer_type(&self, node: AstNode<'_>) -> Option<String> {
        let id = node.id();
        if let Some(known) = self.inferred.borrow().known.get(&id) {
            return known.clone();
        }
        let depth = self.inferred.borrow().depth;
        self.inferred.borrow_mut().depth = depth.saturating_add(1);
        let found = self.infer_type_anew(node);
        let mut inferred = self.inferred.borrow_mut();
        inferred.depth = depth;
        if depth == 0 {
            // What a name stands for may change before the next one.
            inferred.known.clear();
        } else {
            let _known: Option<Option<String>> = inferred.known.insert(id, found.clone());
        }
        drop(inferred);
        found
    }

    /// [`Self::infer_type`], worked out.
    fn infer_type_anew(&self, node: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let nk = node.kind_id();
        if nk == ks.simple_identifier {
            let name = self.text(node);
            self.locals
                .get(name)
                .map_or_else(|| self.owner_prop_type(name), Clone::clone)
        } else if nk == ks.self_expression {
            self.self_canonical_type()
        } else if nk == ks.navigation_expression {
            self.infer_navigation_type(node)
        } else if nk == ks.call_expression {
            if is_subscript(node) {
                let base = self.infer_type(first_named_child(node)?)?;
                if is_range_subscript(node) {
                    let base_name = type_path(&base);
                    if matches!(base_name, "String" | "Substring") {
                        return Some("Substring".to_owned());
                    }
                    if matches!(
                        base_name,
                        "UnsafeMutableBufferPointer" | "UnsafeBufferPointer"
                    ) {
                        return Some(format!("Slice<{base}>"));
                    }
                    return Some(base);
                }
                return subscript_type(&base).or_else(|| {
                    let owner = self
                        .lw
                        .resolver
                        .resolve(type_path(&base), self.owner_name());
                    self.lw
                        .members
                        .method_returns
                        .get(&(owner, "subscript".to_owned()))
                        .and_then(Clone::clone)
                });
            }
            constructed_type(node, self.lw.src, self.owner_name())
                .or_else(|| self.call_fn_return_type(node))
                .or_else(|| self.collection_elem_call_type(node))
                .or_else(|| self.collection_preserving_call_type(node))
                .or_else(|| self.keypath_call_type(node))
                .or_else(|| self.string_returning_call_type(node))
                .or_else(|| self.optional_map_call_type(node))
                .or_else(|| self.optional_self_call_type(node))
        } else if nk == ks.array_literal {
            let mut elem_ty = None;
            for_each_named_child(node, |elem| {
                if elem_ty.is_none() {
                    elem_ty = self.infer_type(elem);
                }
            });
            elem_ty.map(|ty| format!("Array<{ty}>"))
        } else if nk == ks.constructor_expression {
            constructed_type(node, self.lw.src, self.owner_name())
        } else if nk == ks.comparison_expression {
            constructed_type(node, self.lw.src, self.owner_name()).or_else(|| {
                let (base_path, member_name, _) = generic_member_comparison(node, self.lw.src)?;
                starts_uppercase(&member_name).then(|| format!("{base_path}.{member_name}"))
            })
        } else if nk == ks.try_expression
            || nk == ks.await_expression
            || nk == ks.unsafe_expression
            || nk == ks.consume_expression
            || nk == ks.as_expression
        {
            self.infer_wrapped(node)
        } else if nk == ks.postfix_expression
            || (nk == ks.prefix_expression && !self.text(node).starts_with('.'))
        {
            self.infer_type(node.child_by_field_id(fs.target)?)
        } else if nk == ks.tuple_expression || nk == ks.parenthesized_expression {
            single_parenthesized(node).and_then(|inner| self.infer_type(inner))
        } else if nk == ks.nil_coalescing_expression {
            let mut found = None;
            for_each_named_child(node, |branch| {
                if found.is_none()
                    && let Some(ty) = self.infer_type(branch)
                {
                    let unwrapped = unwrap_optional_type(&ty);
                    if unwrapped != "Optional" && !unwrapped.is_empty() {
                        found = Some(unwrapped.to_owned());
                    }
                }
            });
            found
        } else if nk == ks.ternary_expression {
            let (true_branch, false_branch) = two_fields(node, fs.if_true, fs.if_false);
            true_branch
                .and_then(|branch| self.infer_type(branch))
                .or_else(|| false_branch.and_then(|branch| self.infer_type(branch)))
        } else if nk == ks.additive_expression || nk == ks.multiplicative_expression {
            self.infer_arithmetic_type(node)
        } else {
            ks.literal_type(nk).map(str::to_owned)
        }
    }

    /// Infers the numeric type of an additive or multiplicative binary expression.
    fn infer_arithmetic_type(&self, node: AstNode<'_>) -> Option<String> {
        let fs = fields();
        let (lhs_field, rhs_field) = two_fields(node, fs.lhs, fs.rhs);
        let lhs = lhs_field.or_else(|| first_named_child(node));
        let rhs = rhs_field.or_else(|| {
            let lhs_id = lhs.map(AstNode::id);
            find_last_named_child(node, |child| Some(child.id()) != lhs_id)
        });
        let lt = lhs.and_then(|expr| self.infer_type(expr));
        let rt = rhs.and_then(|expr| self.infer_type(expr));
        match (lt.as_deref(), rt.as_deref()) {
            (Some(left), Some(right)) if left == right => Some(left.to_owned()),
            (Some(left), None | Some("Int")) if is_int_type(left) => Some(left.to_owned()),
            (None | Some("Int"), Some(right)) if is_int_type(right) => Some(right.to_owned()),
            _ => None,
        }
    }

    /// Infers the type of a `navigation_expression` (`target.member`).
    fn infer_navigation_type(&self, node: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let member = navigation_suffix_name(node, self.lw.src)?;
        let target_node = node.child_by_field_id(fs.target)?;
        if matches!(
            member,
            "count" | "stride" | "size" | "alignment" | "capacity"
        ) {
            return Some("Int".to_owned());
        }
        if target_node.kind_id() == ks.simple_identifier {
            let ty_name = self.text(target_node);
            if !self.locals.contains_key(ty_name) && starts_uppercase(ty_name) {
                if stdlib::is_sdk_singleton(ty_name, member) {
                    return Some(ty_name.to_owned());
                }
                let key = self.lw.resolver.resolve(ty_name, self.owner_name());
                if let Some(prop_ty) = self.lw.members.prop_type(&key, member) {
                    return Some(prop_ty.to_owned());
                }
            }
        }
        let base = self.infer_type(target_node)?;
        if matches!(member, "first" | "last" | "pointee")
            && let Some(elem) = element_type(&base)
        {
            return Some(elem);
        }
        if matches!(member, "lowerBound" | "upperBound")
            && let Some(bound) = range_bound_type(&base)
        {
            return Some(bound);
        }
        if matches!(member, "values" | "keys")
            && let Some(inner) = base
                .strip_prefix("Dictionary<")
                .and_then(|rest| rest.strip_suffix('>'))
            && let Some((key_ty, val_ty)) = split_top_level_comma(inner)
        {
            return if member == "values" {
                Some(format!("DictionaryValues<{}>", val_ty.trim()))
            } else {
                Some(format!("DictionaryKeys<{}>", key_ty.trim()))
            };
        }
        if let Some(sdk_ty) = stdlib::sdk_property_type(type_path(&base), member) {
            return Some(sdk_ty.to_owned());
        }
        let path = base.split('<').next().unwrap_or(&base).trim();
        let key = self.lw.resolver.resolve(path, self.owner_name());
        self.lw
            .members
            .prop_type(&key, member)
            .map(|ty| self.lw.resolver.resolve(ty, Some(&key)))
    }

    /// Infers the type of `try x`, `await x`, `unsafe x` and `x as T`.
    fn infer_wrapped(&self, node: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        if node.kind_id() == ks.as_expression {
            let (name_field, type_field) = two_fields(node, fs.name, fs.type_);
            let ty = name_field.or(type_field).or_else(|| {
                find_last_named_child(node, |child| ks.is_type_kind(child.kind_id()))
            })?;
            return canonical(ty, self.lw.src, self.owner_name());
        }
        let inner = node
            .child_by_field_id(fs.expr)
            .or_else(|| last_named_child(node))?;
        self.infer_type(inner)
    }

    /// Returns the return type of a call through a function-typed property or same-file
    /// function `typealias` (e.g. `responseHandler { ... }` where `responseHandler: Handler`
    /// and `typealias Handler = (...) -> DataRequest`).
    fn call_fn_return_type(&self, call: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let callee = first_named_child(call)?;
        let ck = callee.kind_id();
        if ck == ks.simple_identifier {
            let name = self.text(callee).trim_matches('`');
            if let Some(Some(ret_ty)) = self.nested.get(name) {
                return Some(ret_ty.clone());
            }
            if let Some(ret_ty) = self.fn_returns.get(name) {
                return Some(ret_ty.clone());
            }
            if !self.locals.contains_key(name) && self.lw.extended_types.contains_key(name) {
                return Some(name.to_owned());
            }
            if matches!(name, "min" | "max" | "abs") {
                return self.first_arg_inferred_type(call);
            }
            if let Some(Some(local_ty)) = self.locals.get(name) {
                return self
                    .lw
                    .members
                    .fn_alias_return(local_ty, self.owner_name())
                    .map(str::to_owned);
            }
            let owner = self.owner_name()?;
            self.lw
                .members
                .prop_fn_return(owner, name)
                .map(str::to_owned)
        } else if ck == ks.navigation_expression {
            let prop = navigation_suffix_name(callee, self.lw.src)?.trim_matches('`');
            let target = callee.child_by_field_id(fields().target)?;
            if target.kind_id() == ks.simple_identifier
                && self.text(target) == "Swift"
                && matches!(prop, "min" | "max" | "abs")
            {
                return self.first_arg_inferred_type(call);
            }
            if (matches!(
                prop,
                "decode" | "decodeIfPresent" | "load" | "loadUnaligned"
            ) || prop.starts_with("unwrap")
                || prop.starts_with("tryUnwrap"))
                && let Some(meta_ty) = self.metatype_arg_type(call)
            {
                return Some(meta_ty);
            }
            let recv_ty = self.infer_type(target)?;
            let owner = self
                .lw
                .resolver
                .resolve(type_path(&recv_ty), self.owner_name());
            self.lw
                .members
                .prop_fn_return(&owner, prop)
                .map(str::to_owned)
                .or_else(|| {
                    self.lw
                        .members
                        .method_return(&owner, prop)
                        .map(|ret| self.lw.resolver.resolve(ret, Some(&owner)))
                })
                .or_else(|| {
                    (prop.starts_with("with") || prop == "sync")
                        .then(|| self.with_closure_return_type(call, &recv_ty))
                        .flatten()
                })
                .or_else(|| {
                    if prop == "makeIterator"
                        && (owner == "Sequence" || stdlib::supertypes(&owner).contains(&"Sequence"))
                    {
                        return Some("IteratorProtocol".to_owned());
                    }
                    if target.kind_id() == ks.simple_identifier && stdlib::is_type(&owner) {
                        return stdlib::supertypes(&owner)
                            .iter()
                            .find_map(|super_ty| {
                                self.lw.members.stdlib_proto_return(super_ty, prop)
                            })
                            .map(str::to_owned);
                    }
                    None
                })
        } else {
            None
        }
    }

    /// Infers the return type of `min(a, b)` / `max(a, b)` / `abs(a)` from the first
    /// value argument whose type is known locally.
    fn first_arg_inferred_type(&self, call: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let suffix = find_named_child(call, |child| child.kind_id() == ks.call_suffix)?;
        let args = find_named_child(suffix, |child| child.kind_id() == ks.value_arguments)?;
        let mut found = None;
        for_each_named_child(args, |arg| {
            if found.is_some() || arg.kind_id() != ks.value_argument {
                return;
            }
            if let Some(val) = arg.child_by_field_id(fs.value) {
                found = self.infer_type(val);
            }
        });
        found
    }

    /// Extracts `T` from a metatype argument `T.self` in `decode(T.self, ...)`, `load(as: T.self)`,
    /// or `unwrapData(x, as: T.self)`.
    fn metatype_arg_type(&self, call: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let suffix = find_named_child(call, |child| child.kind_id() == ks.call_suffix)?;
        let args = find_named_child(suffix, |child| child.kind_id() == ks.value_arguments)?;
        let mut first_meta: Option<String> = None;
        let mut as_meta: Option<String> = None;
        for_each_named_child(args, |arg| {
            if arg.kind_id() != ks.value_argument {
                return;
            }
            let Some(val) = arg.child_by_field_id(fs.value) else {
                return;
            };
            if val.kind_id() == ks.navigation_expression
                && navigation_suffix_name(val, self.lw.src) == Some("self")
                && let Some(ty_node) = val.child_by_field_id(fs.target)
            {
                let raw = self.text(ty_node).trim();
                if !raw.is_empty() {
                    let resolved = self.lw.resolver.resolve(raw, self.owner_name());
                    let is_as = arg
                        .child_by_field_id(fs.name)
                        .is_some_and(|lbl| self.text(lbl).trim_matches('`') == "as");
                    if is_as {
                        as_meta = Some(resolved);
                    } else if first_meta.is_none() {
                        first_meta = Some(resolved);
                    } else {
                        // Already captured an earlier metatype argument.
                    }
                }
            }
        });
        as_meta.or(first_meta)
    }

    /// Infers the return type of a `with*` / `sync` call (`self._state.withLockedValue {
    /// $0.stateMachine.finish() }`) from its trailing closure's single return expression when
    /// the receiver's generic argument supplies `$0`'s type.
    fn with_closure_return_type(&self, call: AstNode<'_>, recv_ty: &str) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let suffix = find_named_child(call, |child| child.kind_id() == ks.call_suffix)?;
        let lambda = find_named_child(suffix, |child| child.kind_id() == ks.lambda_literal)
            .or_else(|| {
                find_named_child(suffix, |child| child.kind_id() == ks.value_arguments)
                    .and_then(|args| {
                        find_named_child(args, |child| child.kind_id() == ks.value_argument)
                    })
                    .and_then(|arg| arg.child_by_field_id(fs.value))
                    .filter(|val| val.kind_id() == ks.lambda_literal)
            })?;
        let stmts = find_named_child(lambda, |child| child.kind_id() == ks.statements)?;
        if stmts.named_child_count() != 1 {
            return None;
        }
        let only = first_named_child(stmts)?;
        let expr = if only.kind_id() == ks.control_transfer_statement {
            only.child_by_field_id(fs.result)?
        } else {
            only
        };
        let inner = unwrap_non_dot_prefix(expr, self.lw.src);
        let arg_ty = single_generic_arg(recv_ty)
            .map(|ty| self.lw.resolver.resolve(&ty, self.owner_name()))?;
        let param_name =
            find_named_child(lambda, |child| child.kind_id() == ks.lambda_function_type)
                .and_then(|ft| {
                    find_named_child(ft, |child| {
                        child.kind_id() == ks.lambda_function_type_parameters
                    })
                })
                .and_then(|ps| find_named_child(ps, |child| child.kind_id() == ks.lambda_parameter))
                .and_then(|param| param.child_by_field_id(fs.name))
                .map_or("$0", |id| self.text(id).trim_matches('`'));
        self.infer_chain_with_root(inner, param_name, &arg_ty)
    }

    /// Infers the type of a navigation/call chain rooted at `root_name` of type `root_ty`
    /// using same-file property and method return types.
    fn infer_chain_with_root(
        &self,
        node: AstNode<'_>,
        root_name: &str,
        root_ty: &str,
    ) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let inner = unwrap_non_dot_prefix(node, self.lw.src);
        let nk = inner.kind_id();
        if self.text(inner).trim_matches('`') == root_name {
            return Some(root_ty.to_owned());
        }
        if nk == ks.navigation_expression {
            let member = navigation_suffix_name(inner, self.lw.src)?.trim_matches('`');
            let target = inner.child_by_field_id(fs.target)?;
            let base = self.infer_chain_with_root(target, root_name, root_ty)?;
            let owner = self
                .lw
                .resolver
                .resolve(type_path(&base), self.owner_name());
            return self
                .lw
                .members
                .prop_type(&owner, member)
                .map(|ty| self.lw.resolver.resolve(ty, Some(&owner)));
        }
        if nk == ks.call_expression {
            let callee = first_named_child(inner)?;
            if callee.kind_id() == ks.navigation_expression {
                let method = navigation_suffix_name(callee, self.lw.src)?.trim_matches('`');
                let target = callee.child_by_field_id(fs.target)?;
                let base = self.infer_chain_with_root(target, root_name, root_ty)?;
                let owner = self
                    .lw
                    .resolver
                    .resolve(type_path(&base), self.owner_name());
                return self
                    .lw
                    .members
                    .method_return(&owner, method)
                    .map(|ty| self.lw.resolver.resolve(ty, Some(&owner)));
            }
        }
        None
    }

    /// Returns the declared type of an implicit `self` property, substituting any generic
    /// equality/conformance constraint in scope (e.g. `where Value == Request.MutableState`).
    fn owner_prop_type(&self, name: &str) -> Option<String> {
        let owner = self.owner_name()?;
        if let Some(raw) = self.lw.members.prop_type(owner, name) {
            let sub = substitute_in(raw, &self.generics);
            if !sub.starts_with('<') {
                return Some(sub);
            }
            return Some(raw.to_owned());
        }
        let superclass = self.owner.as_ref()?.superclass.as_deref()?;
        stdlib::sdk_property_type(superclass, name).map(str::to_owned)
    }

    /// Types a binding initializer for the core.
    fn value_source(&self, value: AstNode<'_>) -> Option<BindingSource> {
        if let Some(ty) = self.infer_type(value) {
            return Some(BindingSource::ExplicitType { type_name: ty });
        }
        let ks = kinds();
        let fs = fields();
        let vk = value.kind_id();
        if vk == ks.lambda_literal {
            Some(BindingSource::FunctionValue {
                target: "<closure>".to_owned(),
            })
        } else if vk == ks.call_expression {
            if let Some(collection) = self.collection_elem_call_receiver(value) {
                return Some(BindingSource::CollectionElem { collection });
            }
            if let Some(recv) = self.collection_preserving_call_receiver(value) {
                return self.value_source(recv);
            }
            let rendered = self.render(value)?;
            if rendered.ends_with(')') {
                Some(BindingSource::CallReturn {
                    expr: rendered,
                    return_index: 0,
                })
            } else if rendered.ends_with(']') {
                Some(BindingSource::FieldAccess { expr: rendered })
            } else {
                None
            }
        } else if vk == ks.try_expression
            || vk == ks.await_expression
            || vk == ks.unsafe_expression
            || vk == ks.consume_expression
            || vk == ks.postfix_expression
        {
            let (expr_field, target_field) = two_fields(value, fs.expr, fs.target);
            let inner = expr_field
                .or(target_field)
                .or_else(|| last_named_child(value))?;
            self.value_source(inner)
        } else if vk == ks.navigation_expression
            || vk == ks.simple_identifier
            || vk == ks.self_expression
        {
            self.render(value)
                .map(|expr| BindingSource::FieldAccess { expr })
        } else if vk == ks.tuple_expression || vk == ks.parenthesized_expression {
            single_parenthesized(value).and_then(|inner| self.value_source(inner))
        } else if vk == ks.nil_coalescing_expression {
            let mut found = None;
            for_each_named_child(value, |branch| {
                if found.is_none() {
                    found = self.value_source(branch);
                }
            });
            found
        } else if vk == ks.ternary_expression {
            let (true_branch, false_branch) = two_fields(value, fs.if_true, fs.if_false);
            true_branch
                .and_then(|branch| self.value_source(branch))
                .or_else(|| false_branch.and_then(|branch| self.value_source(branch)))
        } else if vk == ks.infix_expression {
            custom_infix_op(value, self.lw.src).map(|op| BindingSource::CallReturn {
                expr: format!("{op}()"),
                return_index: 0,
            })
        } else if vk == ks.comparison_expression {
            let (base_path, member_name, _) = generic_member_comparison(value, self.lw.src)?;
            if starts_uppercase(&member_name) {
                Some(BindingSource::ExplicitType {
                    type_name: format!("{base_path}.{member_name}"),
                })
            } else {
                Some(BindingSource::CallReturn {
                    expr: format!("{base_path}.{member_name}()"),
                    return_index: 0,
                })
            }
        } else {
            None
        }
    }

    /// Returns `true` if `target`'s locally known type declares a same-file property (and not
    /// a method) named `name`.
    fn is_known_member_prop(&self, target: AstNode<'_>, name: &str) -> bool {
        let Some(ty) = self.infer_type(target) else {
            return false;
        };
        let key = self.lw.resolver.resolve(type_path(&ty), self.owner_name());
        self.lw.members.has_prop(&key, name) && !self.lw.members.has_method(&key, name)
    }

    /// Resolves `raw` to a canonical `"func(...)"` type when it is a function type or a
    /// same-file function `typealias` (searching the callee's owner scope then `self`).
    fn resolve_fn_type(&self, raw: &str, callee_sig: Option<&(String, String)>) -> Option<String> {
        if raw.starts_with("func(") {
            return Some(raw.to_owned());
        }
        let callee_owner = callee_sig
            .map(|(owner_key, _)| owner_key.as_str())
            .filter(|owner_key| !owner_key.is_empty());
        self.lw
            .members
            .fn_alias_type(raw, callee_owner)
            .or_else(|| self.lw.members.fn_alias_type(raw, self.owner_name()))
            .map(str::to_owned)
    }

    /// Returns `true` when `fn_ty` (`"func(A, B)"`) mentions a parameter type that is neither a
    /// known same-file type nor a stdlib type when called across a different generic owner, so
    /// the core's `LambdaCtx` should substitute `owner_type_args` instead of using `declared`.
    fn has_uninstantiated_fn_param(
        &self,
        fn_ty: &str,
        callee_sig: Option<&(String, String)>,
    ) -> bool {
        let Some((callee_owner, _)) = callee_sig else {
            return false;
        };
        if callee_owner.is_empty() || Some(callee_owner.as_str()) == self.owner_name() {
            return false;
        }
        if !fn_ty.starts_with("func(") || !fn_ty.ends_with(')') {
            return false;
        }
        let mut idx = 0_u32;
        while let Some(param) = crate::fn_type_param(fn_ty, idx) {
            idx = idx.saturating_add(1);
            let base = type_path(&param);
            if !base.is_empty()
                && !base.contains('~')
                && !stdlib::is_type(base)
                && !self.lw.resolver.declared.contains(base)
                && !self.lw.resolver.aliases.contains_key(base)
                && !self.lw.resolver.generic_aliases.contains_key(base)
                && !self.generics.contains_key(base)
            {
                return true;
            }
        }
        false
    }

    /// Returns the canonical `"func(...)"` type of a function-typed callee expression (such as
    /// a closure parameter `stream(.init(...))` or property `self.handler(.init(...))`).
    fn callee_fn_type(&self, callee: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let inner = unwrap_non_dot_prefix(callee, self.lw.src);
        let ik = inner.kind_id();
        let raw_ty = if ik == ks.simple_identifier {
            let name = self.text(inner).trim_matches('`');
            self.locals
                .get(name)
                .and_then(Clone::clone)
                .or_else(|| self.owner_prop_type(name))?
        } else if ik == ks.navigation_expression {
            self.infer_type(inner)?
        } else {
            return None;
        };
        self.resolve_fn_type(&raw_ty, None)
    }

    /// Returns the failure type of a `Result` receiver expression (the second generic argument
    /// when known, else `"Error"` for `Result { ... }`).
    fn result_failure_type(&self, target: AstNode<'_>) -> Option<String> {
        if let Some(ty) = self.infer_type(target) {
            let trimmed = ty.trim().trim_start_matches("Swift.");
            if let Some(inner) = trimmed
                .strip_prefix("Result<")
                .and_then(|rest| rest.strip_suffix('>'))
                && let Some((_, failure)) = split_top_level_comma(inner)
            {
                let clean = failure.trim();
                if !clean.is_empty() {
                    return Some(clean.to_owned());
                }
            }
            if trimmed == "Result" {
                return Some("Error".to_owned());
            }
        }
        None
    }

    /// Returns `true` if `node` is locally known to evaluate to an `Optional` value (`T?`,
    /// `Optional<T>`, optional chaining `a?.b`, `try?`, `as?`, `nil`, or `.first`/`.last` on a
    /// collection), so `==` / `!=` dispatches to `Swift.Optional.==` rather than `T.==`.
    fn is_optional_expr(&self, node: AstNode<'_>) -> bool {
        let ks = kinds();
        let fs = fields();
        let nk = node.kind_id();
        if nk == ks.nil_kw {
            true
        } else if nk == ks.simple_identifier {
            let name = self.text(node);
            if self.locals.contains_key(name) {
                self.optional_locals.contains(name)
            } else {
                self.owner_name()
                    .is_some_and(|owner| self.lw.members.is_optional_prop(owner, name))
            }
        } else if nk == ks.navigation_expression {
            if self.text(node).contains("?.") {
                return true;
            }
            let Some(member) = navigation_suffix_name(node, self.lw.src) else {
                return false;
            };
            let Some(target) = node.child_by_field_id(fs.target) else {
                return false;
            };
            let Some(base) = self.infer_type(target) else {
                return false;
            };
            if matches!(member, "first" | "last") && element_type(&base).is_some() {
                return true;
            }
            let path = strip_generics(&base);
            let key = self.lw.resolver.resolve(&path, self.owner_name());
            self.lw.members.is_optional_prop(&key, member)
        } else if nk == ks.postfix_expression {
            if self.text(node).trim_end().ends_with('!') {
                return false;
            }
            node.child_by_field_id(fs.target)
                .is_some_and(|inner| self.is_optional_expr(inner))
        } else if nk == ks.try_expression {
            if self.text(node).trim_start().starts_with("try?") {
                return true;
            }
            node.child_by_field_id(fs.expr)
                .or_else(|| last_named_child(node))
                .is_some_and(|inner| self.is_optional_expr(inner))
        } else if nk == ks.as_expression {
            self.text(node).contains("as?")
        } else if nk == ks.await_expression || nk == ks.unsafe_expression {
            node.child_by_field_id(fs.expr)
                .or_else(|| last_named_child(node))
                .is_some_and(|inner| self.is_optional_expr(inner))
        } else if nk == ks.nil_coalescing_expression {
            last_named_child(node).is_some_and(|rhs| self.is_optional_expr(rhs))
        } else if nk == ks.tuple_expression || nk == ks.parenthesized_expression {
            single_parenthesized(node).is_some_and(|inner| self.is_optional_expr(inner))
        } else {
            self.infer_type(node)
                .is_some_and(|ty| ty.starts_with("Optional<"))
        }
    }

    /// Returns the receiver node when `call` invokes a standard collection-preserving method
    /// (`filter`, `sorted`, `reversed`, `dropFirst`, `dropLast`, `prefix`, `suffix`, `shuffled`)
    /// whose result has the same element type as its receiver.
    fn collection_preserving_call_receiver<'tree>(
        &self,
        call: AstNode<'tree>,
    ) -> Option<AstNode<'tree>> {
        let callee = first_named_child(call)?;
        if callee.kind_id() != kinds().navigation_expression {
            return None;
        }
        let method = navigation_suffix_name(callee, self.lw.src)?;
        if !matches!(
            method,
            "filter"
                | "sorted"
                | "reversed"
                | "dropFirst"
                | "dropLast"
                | "prefix"
                | "suffix"
                | "shuffled"
                | "extracting"
        ) {
            return None;
        }
        if method == "filter"
            && self
                .arg_labels(call, method)
                .is_none_or(|(_, count)| count != 1)
        {
            return None;
        }
        let target = callee
            .child_by_field_id(fields().target)
            .map(|inner| unwrap_non_dot_prefix(inner, self.lw.src))?;
        if let Some(ty) = self.infer_type(target) {
            let base = type_path(&ty);
            if method == "extracting" {
                if !matches!(
                    base,
                    "UnsafeMutableBufferPointer"
                        | "UnsafeBufferPointer"
                        | "UnsafeMutableRawBufferPointer"
                        | "UnsafeRawBufferPointer"
                        | "Span"
                        | "MutableSpan"
                ) {
                    return None;
                }
            } else if !stdlib::is_collection_type(base) {
                return None;
            } else {
                // Known stdlib collection receiver preserves its element type.
            }
        }
        Some(target)
    }

    /// Renders `collection.flatMap(\.prop)` or `collection.flatMap { $0.prop }` as
    /// `<collection>[0].<prop>` so downstream collection methods infer the flattened element type.
    fn render_flatmap_projection(&self, call: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let callee = first_named_child(call)?;
        if callee.kind_id() != ks.navigation_expression {
            return None;
        }
        if navigation_suffix_name(callee, self.lw.src)? != "flatMap" {
            return None;
        }
        let suffix = find_named_child(call, |child| child.kind_id() == ks.call_suffix)?;
        let prop = self.projection_property(suffix)?;
        let target = unwrap_non_dot_prefix(callee.child_by_field_id(fields().target)?, self.lw.src);
        let rendered_target = self.render(target)?;
        Some(format!("{rendered_target}[0].{prop}"))
    }

    /// Extracts a simple property name from a key-path (`\.prop`) or single-expression
    /// shorthand closure (`{ $0.prop }`) argument in `suffix`.
    fn projection_property(&self, suffix: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let arg_expr = find_named_child(suffix, |child| child.kind_id() == ks.value_arguments)
            .and_then(|val_args| {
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
                val_opt
            })
            .or_else(|| find_named_child(suffix, |child| child.kind_id() == ks.lambda_literal))?;
        if arg_expr.kind_id() == ks.lambda_literal {
            let stmts = find_named_child(arg_expr, |child| child.kind_id() == ks.statements)?;
            if stmts.named_child_count() != 1 {
                return None;
            }
            let only = first_named_child(stmts)?;
            let inner = if only.kind_id() == ks.control_transfer_statement {
                only.child_by_field_id(fs.result)?
            } else {
                only
            };
            if inner.kind_id() != ks.navigation_expression {
                return None;
            }
            let target = inner.child_by_field_id(fs.target)?;
            if self.text(target).trim() != "$0" {
                return None;
            }
            let prop = navigation_suffix_name(inner, self.lw.src)?.trim_matches('`');
            return (!prop.is_empty()).then(|| prop.to_owned());
        }
        let prop = self.text(arg_expr).trim().strip_prefix("\\.")?.trim();
        if prop.is_empty()
            || !prop
                .chars()
                .all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
        {
            return None;
        }
        Some(prop.to_owned())
    }

    /// Returns the collection type when `call` invokes a standard collection-preserving method
    /// (`filter`, `sorted`, `reversed`, `dropFirst`, `dropLast`, `prefix`, `suffix`, `shuffled`,
    /// `extracting`), `joined()` on a nested collection, or `compactMap`/`map` (returning `Array`).
    fn collection_preserving_call_type(&self, call: AstNode<'_>) -> Option<String> {
        if let Some(target) = self.collection_preserving_call_receiver(call) {
            let base = self.infer_type(target)?;
            if !stdlib::is_collection_type(type_path(&base)) {
                return Some(base);
            }
            let elem = element_type(&base)?;
            return Some(format!("Array<{elem}>"));
        }
        let callee = first_named_child(call)?;
        if callee.kind_id() != kinds().navigation_expression {
            return None;
        }
        let method = navigation_suffix_name(callee, self.lw.src)?;
        let target = callee
            .child_by_field_id(fields().target)
            .map(|inner| unwrap_non_dot_prefix(inner, self.lw.src))?;
        if method == "joined" {
            let base_ty = self.infer_type(target)?;
            let inner = element_type(&base_ty)?;
            return stdlib::is_collection_type(type_path(&inner)).then_some(inner);
        }
        if matches!(method, "prefix" | "suffix" | "dropFirst" | "dropLast") {
            let base_ty = self.infer_type(target)?;
            if matches!(
                type_path(&base_ty),
                "UnsafeMutableBufferPointer" | "UnsafeBufferPointer"
            ) {
                return Some(format!("Slice<{base_ty}>"));
            }
        }
        None
    }

    /// Returns the element type when `call` invokes a standard collection element-returning
    /// method (`removeFirst`, `removeLast`, `popFirst`, `popLast`, `first`, `last`,
    /// `randomElement`) on a receiver with a known collection type.
    fn collection_elem_call_type(&self, call: AstNode<'_>) -> Option<String> {
        let callee = first_named_child(call)?;
        if callee.kind_id() != kinds().navigation_expression {
            return None;
        }
        let method = navigation_suffix_name(callee, self.lw.src)?;
        let target = unwrap_non_dot_prefix(callee.child_by_field_id(fields().target)?, self.lw.src);
        let base = self.infer_type(target)?;
        if method == "object"
            && let Some(inner) = base
                .strip_prefix("NSCache<")
                .and_then(|rest| rest.strip_suffix('>'))
            && let Some((_, val_ty)) = split_top_level_comma(inner)
        {
            return Some(val_ty.trim().to_owned());
        }
        if !is_collection_elem_method(method) {
            return None;
        }
        element_type(&base).or_else(|| single_generic_arg(&base))
    }

    /// Returns the inferred type of a key-path read (`wrapper.read(\.prop)`,
    /// `items.map(\.prop)`) when the receiver is a generic type whose first type argument
    /// declares `prop` in this file.
    fn keypath_call_type(&self, call: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let callee = first_named_child(call)?;
        if callee.kind_id() != ks.navigation_expression {
            return None;
        }
        let method = navigation_suffix_name(callee, self.lw.src)?;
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
        let (name_opt, kp_opt) = two_fields(arg, fs.name, fs.value);
        if name_opt.is_some() {
            return None;
        }
        let kp = kp_opt?;
        let prop = self.text(kp).trim().strip_prefix("\\.")?.trim();
        if prop.is_empty()
            || !prop
                .chars()
                .all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
        {
            return None;
        }
        let target = unwrap_non_dot_prefix(callee.child_by_field_id(fs.target)?, self.lw.src);
        let recv_ty = self.infer_type(target)?;
        let inner = first_generic_type_arg(&recv_ty)?;
        let prop_ty = if prop == "self" {
            inner.to_owned()
        } else {
            let inner_key = self
                .lw
                .resolver
                .resolve(type_path(inner), self.owner_name());
            self.lw.members.prop_type(&inner_key, prop)?.to_owned()
        };
        if matches!(method, "map" | "compactMap") {
            Some(format!("Array<{prop_ty}>"))
        } else if !stdlib::is_collection_type(type_path(&recv_ty)) {
            Some(prop_ty)
        } else {
            None
        }
    }

    /// Returns the canonical type when `call` invokes a standard Swift/Foundation
    /// `String`-returning or `String`-splitting method (`lowercased`, `split`, `components`,
    /// `joined`).
    fn string_returning_call_type(&self, call: AstNode<'_>) -> Option<String> {
        let callee = first_named_child(call)?;
        if callee.kind_id() != kinds().navigation_expression {
            return None;
        }
        let method = navigation_suffix_name(callee, self.lw.src)?;
        if method == "joined" {
            let has_separator = self.arg_labels(call, method).is_some_and(|(labels, _)| {
                labels.iter().any(|lbl| lbl.as_deref() == Some("separator"))
            });
            if has_separator {
                return Some("String".to_owned());
            }
            let target =
                unwrap_non_dot_prefix(callee.child_by_field_id(fields().target)?, self.lw.src);
            if let Some(base) = self.infer_type(target)
                && let Some(elem) = element_type(&base)
                && matches!(type_path(&elem), "String" | "Substring" | "StringProtocol")
            {
                return Some("String".to_owned());
            }
            return None;
        }
        let target = unwrap_non_dot_prefix(callee.child_by_field_id(fields().target)?, self.lw.src);
        let base = self.infer_type(target)?;
        if !matches!(type_path(&base), "String" | "Substring" | "StringProtocol") {
            return None;
        }
        match method {
            "trimmingCharacters"
            | "lowercased"
            | "uppercased"
            | "replacingOccurrences"
            | "capitalized"
            | "appending" => Some("String".to_owned()),
            "split" => Some("Array<Substring>".to_owned()),
            "components" => Some("Array<String>".to_owned()),
            _ => None,
        }
    }

    /// Returns the inferred result type of `optional.map { Expr(...) }` or
    /// `collection.map { Expr(...) }` / `collection.compactMap { Expr(...) }` when the closure
    /// body is a single expression of known type.
    fn optional_map_call_type(&self, call: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let callee = first_named_child(call)?;
        if callee.kind_id() != ks.navigation_expression {
            return None;
        }
        let method = navigation_suffix_name(callee, self.lw.src)?;
        if !matches!(method, "map" | "flatMap" | "compactMap") {
            return None;
        }
        let target = unwrap_non_dot_prefix(callee.child_by_field_id(fs.target)?, self.lw.src);
        let is_opt = method != "compactMap"
            && ((target.kind_id() == ks.navigation_expression
                && matches!(
                    navigation_suffix_name(target, self.lw.src),
                    Some("first" | "last")
                ))
                || self
                    .infer_type(target)
                    .is_some_and(|ty| ty.starts_with("Optional<")));
        let suffix = find_named_child(call, |child| child.kind_id() == ks.call_suffix)?;
        let lambda = find_named_child(suffix, |child| child.kind_id() == ks.lambda_literal)
            .or_else(|| {
                let val_args =
                    find_named_child(suffix, |child| child.kind_id() == ks.value_arguments)?;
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
                only?
                    .child_by_field_id(fs.value)
                    .filter(|val| val.kind_id() == ks.lambda_literal)
            })?;
        let explicit_ret =
            find_named_child(lambda, |child| child.kind_id() == ks.lambda_function_type)
                .and_then(|ft| {
                    let (ret_opt, params_opt) = two_fields(ft, fs.return_type, fs.params);
                    ret_opt.or_else(|| {
                        let params_id = params_opt
                            .or_else(|| {
                                find_named_child(ft, |child| {
                                    child.kind_id() == ks.lambda_function_type_parameters
                                })
                            })
                            .map(AstNode::id);
                        find_last_named_child(ft, |child| {
                            ks.is_type_kind(child.kind_id()) && Some(child.id()) != params_id
                        })
                    })
                })
                .and_then(|ret| canonical(ret, self.lw.src, self.owner_name()))
                .filter(|ty| ty != "Void");
        let body_ty = explicit_ret.or_else(|| {
            let stmts = find_named_child(lambda, |child| child.kind_id() == ks.statements)?;
            if stmts.named_child_count() != 1 {
                return None;
            }
            let only = first_named_child(stmts)?;
            let expr = if only.kind_id() == ks.control_transfer_statement {
                only.child_by_field_id(fs.result)?
            } else {
                only
            };
            constructed_type(expr, self.lw.src, self.owner_name()).or_else(|| self.infer_type(expr))
        })?;
        if is_opt {
            Some(body_ty)
        } else if matches!(method, "map" | "compactMap") {
            Some(format!("Array<{body_ty}>"))
        } else {
            None
        }
    }

    /// Preserves the wrapped type when a non-chained 0-arg `Optional` extension method (such as
    /// `self._prefix._take()`) is called on an optional expression with a known wrapped type.
    fn optional_self_call_type(&self, call: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        let callee = first_named_child(call)?;
        if callee.kind_id() != ks.navigation_expression || self.text(callee).contains("?.") {
            return None;
        }
        let method = navigation_suffix_name(callee, self.lw.src)?;
        if matches!(method, "map" | "flatMap" | "unsafelyUnwrapped") {
            return None;
        }
        let (_, arg_count) = self.arg_labels(call, method)?;
        if arg_count != 0 {
            return None;
        }
        let target = unwrap_non_dot_prefix(callee.child_by_field_id(fields().target)?, self.lw.src);
        if target.kind_id() == ks.call_expression
            || self.text(target).trim_end().ends_with('!')
            || !self.is_optional_expr(target)
        {
            return None;
        }
        self.infer_type(target).filter(|ty| ty != "Optional")
    }

    /// Returns the rendered collection receiver when `call` invokes a standard collection
    /// element-returning method whose receiver's type is not locally known.
    fn collection_elem_call_receiver(&self, call: AstNode<'_>) -> Option<String> {
        let callee = first_named_child(call)?;
        if callee.kind_id() != kinds().navigation_expression {
            return None;
        }
        let method = navigation_suffix_name(callee, self.lw.src)?;
        if !is_collection_elem_method(method) {
            return None;
        }
        let target = unwrap_non_dot_prefix(callee.child_by_field_id(fields().target)?, self.lw.src);
        self.render(target)
    }

    /// Returns `true` if `call` invokes the compiler-synthesized memberwise initializer of
    /// `owner` (a struct declared without an `init` in its primary body) rather than an
    /// explicit `init` in an extension that happens to share the same argument labels with
    /// different parameter types (e.g. `UsageGenerator(toolName:definition:)`).
    fn matches_memberwise_init(&self, owner: &str, call: AstNode<'_>) -> bool {
        let ks = kinds();
        let fs = fields();
        let key = self.lw.resolver.resolve(owner, self.owner_name());
        let Some(stored) = self.lw.members.stored_props.get(&key) else {
            return false;
        };
        let Some(suffix) = find_named_child(call, |child| {
            let ck = child.kind_id();
            ck == ks.call_suffix || ck == ks.constructor_suffix
        }) else {
            return false;
        };
        let Some(val_args) =
            find_named_child(suffix, |child| child.kind_id() == ks.value_arguments)
        else {
            return false;
        };
        let mut args = Vec::new();
        for_each_named_child(val_args, |arg| {
            if arg.kind_id() != ks.value_argument {
                return;
            }
            let (name_field, val_opt) = two_fields(arg, fs.name, fs.value);
            if let Some(value) = val_opt {
                let label = name_field
                    .and_then(first_named_child)
                    .map(|ident| self.text(ident).trim_matches('`').to_owned());
                args.push((label, value));
            }
        });
        if args.is_empty() {
            return false;
        }
        let Some(matched_stored) = match_stored_props(stored, &args) else {
            return false;
        };
        let explicit_inits = self
            .lw
            .members
            .callable_params
            .get(&(key, "init".to_owned()));
        let call_labels: Vec<Option<String>> = args.iter().map(|(lbl, _)| lbl.clone()).collect();
        matched_stored
            .into_iter()
            .enumerate()
            .any(|(pos, (prop_ty, val_node))| {
                let Some(arg_ty) = self.infer_type(val_node) else {
                    return false;
                };
                let resolved_arg = self.lw.resolver.resolve(&arg_ty, self.owner_name());
                let resolved_prop = self.lw.resolver.resolve(prop_ty, self.owner_name());
                if resolved_arg != resolved_prop {
                    return false;
                }
                explicit_inits.is_none_or(|overloads| {
                    overloads.iter().all(|params| {
                        let labels_match = params.len() == call_labels.len()
                            && params
                                .iter()
                                .zip(&call_labels)
                                .all(|((have, _, _), want)| have == want);
                        if !labels_match {
                            return true;
                        }
                        params.get(pos).is_none_or(|(_, param_ty, _)| {
                            self.lw.resolver.resolve(param_ty, self.owner_name()) != resolved_arg
                        })
                    })
                })
            })
    }
}

/// Extracts the first top-level generic type argument of `ty` (`"Protected<MutableState>"` ->
/// `Some("MutableState")`).
fn first_generic_type_arg(ty: &str) -> Option<&str> {
    let (_, rest) = ty.split_once('<')?;
    let inner = rest.strip_suffix('>')?;
    let mut depth: u32 = 0;
    for (idx, ch) in inner.char_indices() {
        match ch {
            '<' => depth = depth.saturating_add(1),
            '>' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                let first = inner.get(..idx)?.trim();
                return (!first.is_empty()).then_some(first);
            }
            _ => {}
        }
    }
    let trimmed = inner.trim();
    (!trimmed.is_empty()).then_some(trimmed)
}

/// When a local binding shadows a previous binding of the same name (`var req = req.asURLRequest()`),
/// replaces the leading `name.` receiver in `source` with the previous binding's type path so the
/// core does not hit a self-referential binding cycle.
fn rewrite_shadowed_source(source: &mut BindingSource, name: &str, prev_ty: &str) {
    let replacement = type_path(prev_ty);
    if replacement.is_empty() || replacement.starts_with('<') {
        return;
    }
    let expr = match source {
        BindingSource::CallReturn {
            expr,
            return_index: _,
        }
        | BindingSource::FieldAccess { expr }
        | BindingSource::CollectionElem { collection: expr } => expr,
        BindingSource::ExplicitType { type_name: _ }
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
        } => return,
    };
    if let Some(tail) = expr.strip_prefix(name)
        && tail.starts_with('.')
    {
        *expr = format!("{replacement}{tail}");
    }
}

/// If `pattern` is an enum case pattern with associated-value bindings
/// (`case let .doNotRetryWithError(retryError)` or `case .pair(let a, let b)`),
/// returns `(case_name, [(bound_name, bound_node), ...])`.
fn enum_case_bindings<'tree, 'src>(
    pattern: AstNode<'tree>,
    src: &'src str,
) -> Option<(&'src str, Vec<(&'src str, AstNode<'tree>)>)> {
    let raw = pattern.text(src);
    let dot_idx = raw.find('.')?;
    let after_dot = raw.get(dot_idx.saturating_add(1)..)?;
    let open_idx = after_dot.find('(')?;
    let open_byte = pattern
        .start_byte()
        .saturating_add(dot_idx)
        .saturating_add(1)
        .saturating_add(open_idx);
    let case_name = after_dot.get(..open_idx)?.trim().trim_matches('`');
    if case_name.is_empty()
        || !case_name
            .chars()
            .all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
        || starts_uppercase(case_name)
    {
        return None;
    }
    let mut names = Vec::new();
    collect_pattern_names(pattern, src, &mut names);
    let bound: Vec<(&str, AstNode<'_>)> = names
        .into_iter()
        .filter(|(_, at)| at.start_byte() > open_byte)
        .collect();
    (!bound.is_empty()).then_some((case_name, bound))
}

/// Returns `true` if `method` is a standard Swift collection method that returns one element.
fn is_collection_elem_method(method: &str) -> bool {
    matches!(
        method,
        "removeFirst" | "removeLast" | "popFirst" | "popLast" | "randomElement"
    )
}

/// Matches call arguments `(label, value_node)` against a struct's ordered stored properties
/// `(prop_name, prop_type, has_default)`, skipping only defaulted properties.
fn match_stored_props<'props, 'tree>(
    stored: &'props [(String, String, bool)],
    args: &[(Option<String>, AstNode<'tree>)],
) -> Option<Vec<(&'props str, AstNode<'tree>)>> {
    let mut prop_iter = stored.iter();
    let mut matched = Vec::with_capacity(args.len());
    for (label, value) in args {
        let want = label.as_deref()?;
        let mut found = None;
        for (prop_name, prop_ty, has_default) in prop_iter.by_ref() {
            if prop_name == want {
                found = Some(prop_ty.as_str());
                break;
            }
            if !*has_default {
                return None;
            }
        }
        matched.push((found?, *value));
    }
    if prop_iter.any(|(_, _, has_default)| !*has_default) {
        return None;
    }
    Some(matched)
}

/// When Tree-sitter wraps a call with trailing closure(s) in an outer `call_expression`
/// (`unsafe f(x) { ... }`), returns `(inner_call_span, inner_arg_count)` so the trailing
/// closure's [`LambdaCtx`] attaches to the emitted inner call site.
fn trailing_wrapper_call_context(
    callee: AstNode<'_>,
    outer_suffix: AstNode<'_>,
    src: &str,
) -> Option<(Span, u32)> {
    let ks = kinds();
    if any_named_child(outer_suffix, |part| part.kind_id() == ks.value_arguments) {
        return None;
    }
    let inner = unwrap_non_dot_prefix(callee, src);
    if inner.kind_id() != ks.call_expression {
        return None;
    }
    let inner_callee = first_named_child(inner)?;
    let inner_suffix = find_named_child(inner, |child| child.kind_id() == ks.call_suffix)?;
    let mut val_count = 0_usize;
    for_each_named_child(inner_suffix, |part| {
        if part.kind_id() == ks.value_arguments {
            for_each_named_child(part, |arg| {
                if arg.kind_id() == ks.value_argument {
                    val_count = val_count.saturating_add(1);
                }
            });
        }
    });
    let offset = u32::try_from(val_count).ok()?;
    Some((call_site_span(inner_callee, inner, src), offset))
}

/// Computes the span of a call site: for a member call (`receiver.method(...)`), starts at
/// the `.method` suffix so multiline chained calls land on the continuation line; otherwise
/// spans the whole `call_expression`.
fn call_site_span(mut callee: AstNode<'_>, call: AstNode<'_>, src: &str) -> Span {
    let ks = kinds();
    let fs = fields();
    loop {
        let ck = callee.kind_id();
        if ck == ks.navigation_expression {
            return callee
                .child_by_field_id(fs.suffix)
                .filter(|sfx| sfx.span().start_line != call.span().start_line)
                .map_or_else(|| call.span(), |sfx| span_between(sfx, call));
        } else if ck == ks.prefix_expression && !callee.text(src).starts_with('.') {
            match callee.child_by_field_id(fs.target) {
                Some(inner) => callee = inner,
                None => return call.span(),
            }
        } else if ck == ks.unsafe_expression || ck == ks.try_expression || ck == ks.await_expression
        {
            match callee
                .child_by_field_id(fs.expr)
                .or_else(|| last_named_child(callee))
            {
                Some(inner) => callee = inner,
                None => return call.span(),
            }
        } else if ck == ks.additive_expression
            || ck == ks.multiplicative_expression
            || ck == ks.conjunction_expression
            || ck == ks.disjunction_expression
            || ck == ks.comparison_expression
            || ck == ks.equality_expression
            || ck == ks.nil_coalescing_expression
            || ck == ks.bitwise_operation
            || ck == ks.infix_expression
        {
            match callee.child_by_field_id(fs.rhs) {
                Some(rhs) => callee = rhs,
                None => return call.span(),
            }
        } else {
            return call.span();
        }
    }
}

/// If `pattern` is a `.failure(ident)` enum case pattern (the standard `Result.failure`
/// binding), returns `(ident_name, ident_node)`.
fn failure_case_binding<'tree, 'src>(
    pattern: AstNode<'tree>,
    src: &'src str,
) -> Option<(&'src str, AstNode<'tree>)> {
    let raw = pattern.text(src);
    if !raw.contains(".failure(") {
        return None;
    }
    let mut names = Vec::new();
    collect_pattern_names(pattern, src, &mut names);
    let bound: Vec<(&str, AstNode<'_>)> = names
        .into_iter()
        .filter(|(name, _)| *name != "failure")
        .collect();
    match bound.as_slice() {
        [(name, at)] => Some((*name, *at)),
        _ => None,
    }
}

/// Returns `true` if `suffix` carries a trailing closure or a closure value argument.
/// Returns `true` if `suffix` carries a closure argument with an unannotated parameter (or
/// shorthand `$0`/`$1` usage) that may need `BindingSource::LambdaParam` from an implicit `self`
/// method.
fn suffix_has_unannotated_lambda_param(suffix: AstNode<'_>, src: &str) -> bool {
    let ks = kinds();
    let fs = fields();
    any_named_child(suffix, |child| {
        let ck = child.kind_id();
        if ck == ks.lambda_literal {
            return lambda_has_unannotated_param(child, src);
        }
        ck == ks.value_arguments
            && any_named_child(child, |arg| {
                arg.child_by_field_id(fs.value).is_some_and(|val| {
                    val.kind_id() == ks.lambda_literal && lambda_has_unannotated_param(val, src)
                })
            })
    })
}

/// Returns `true` if `lambda` declares at least one unannotated parameter (`{ x in ... }`) or
/// references a shorthand parameter (`$0`, `$1`).
fn lambda_has_unannotated_param(lambda: AstNode<'_>, src: &str) -> bool {
    let ks = kinds();
    let mut has_declared_params = false;
    let mut has_unannotated = false;
    for_each_named_child(lambda, |child| {
        if child.kind_id() == ks.lambda_function_type {
            for_each_named_child(child, |inner| {
                if inner.kind_id() == ks.lambda_function_type_parameters {
                    for_each_named_child(inner, |param| {
                        if param.kind_id() == ks.lambda_parameter {
                            has_declared_params = true;
                            if !any_named_child(param, |sub| ks.is_type_kind(sub.kind_id())) {
                                has_unannotated = true;
                            }
                        }
                    });
                }
            });
        }
    });
    if has_declared_params {
        has_unannotated
    } else {
        let text = lambda.text(src);
        text.contains("$0") || text.contains("$1")
    }
}

/// Unwraps leading non-dot prefix operators (`!a.b` -> `a.b`) and Swift expression markers
/// (`unsafe`, `try`, `await`) when Tree-sitter attaches them inside a receiver or operand.
fn unwrap_non_dot_prefix<'tree>(mut node: AstNode<'tree>, src: &str) -> AstNode<'tree> {
    let ks = kinds();
    let fs = fields();
    loop {
        let nk = node.kind_id();
        if nk == ks.prefix_expression && !node.text(src).starts_with('.') {
            match node.child_by_field_id(fs.target) {
                Some(inner) => node = inner,
                None => break,
            }
        } else if nk == ks.unsafe_expression || nk == ks.try_expression || nk == ks.await_expression
        {
            match node
                .child_by_field_id(fs.expr)
                .or_else(|| last_named_child(node))
            {
                Some(inner) => node = inner,
                None => break,
            }
        } else {
            break;
        }
    }
    node
}

/// Extracts the operator token text between `lhs` and `rhs` of a binary expression node.
fn binary_operator_token<'src>(
    node: AstNode<'_>,
    lhs: AstNode<'_>,
    rhs: AstNode<'_>,
    src: &'src str,
) -> Option<&'src str> {
    if let Some(op_node) = node.child_by_field_id(fields().op) {
        let token = op_node.text(src).trim();
        if !token.is_empty() {
            return Some(token);
        }
    }
    let lhs_id = lhs.id();
    let rhs_id = rhs.id();
    let lhs_end = lhs.end_byte();
    let rhs_start = rhs.start_byte();
    let mut found = None;
    for_each_fielded_child(node, |_fid, child| {
        if found.is_some() || child.id() == lhs_id || child.id() == rhs_id {
            return;
        }
        if child.start_byte() >= lhs_end && child.end_byte() <= rhs_start {
            let token = child.text(src).trim();
            if !token.is_empty() {
                found = Some(token);
            }
        }
    });
    found
}

/// Returns `true` if `op` is a built-in Swift infix operator that is not a custom free-function
/// operator overload.
fn is_builtin_non_overload_op(op: &str) -> bool {
    matches!(
        op,
        "&&" | "||"
            | "??"
            | "==="
            | "!=="
            | "="
            | "..<"
            | "..."
            | "&+"
            | "&-"
            | "&*"
            | "<<"
            | ">>"
            | "&"
            | "|"
            | "^"
            | "%"
            | "+="
            | "-="
            | "*="
            | "/="
            | "%="
            | "&="
            | "|="
            | "^="
            | "<<="
            | ">>="
    )
}

/// Returns the operator token if `node` is a custom (non-standard, non-builtin) `infix_expression`.
fn custom_infix_op<'src>(node: AstNode<'_>, src: &'src str) -> Option<&'src str> {
    let fs = fields();
    if node.kind_id() != kinds().infix_expression {
        return None;
    }
    let (lhs, rhs) = two_fields(node, fs.lhs, fs.rhs);
    let op = binary_operator_token(node, lhs?, rhs?, src)?;
    let is_standard = matches!(
        op,
        "==" | "!=" | "<" | "<=" | ">" | ">=" | "+" | "-" | "*" | "/"
    );
    (!is_standard && !is_builtin_non_overload_op(op)).then_some(op)
}

/// Returns `true` if `node` is an implicit-member expression (`.member` or `.member(...)`).
fn is_implicit_member_expr(node: AstNode<'_>, src: &str) -> bool {
    let ks = kinds();
    let nk = node.kind_id();
    if nk == ks.prefix_expression {
        return node.text(src).starts_with('.');
    }
    if nk == ks.call_expression {
        return first_named_child(node).is_some_and(|callee| {
            callee.kind_id() == ks.prefix_expression && callee.text(src).starts_with('.')
        });
    }
    false
}

/// Returns `true` if `call` is covered by an `await` expression — either enclosed by an
/// `await_expression` (before any closure or nested function boundary) or carrying an
/// `await_expression` along its receiver chain (since Tree-sitter Swift parses
/// `await a.b()` as `(call_expression (navigation_expression (await_expression a) b))`).
fn is_awaited_call(call: AstNode<'_>) -> bool {
    let ks = kinds();
    let fs = fields();
    let mut anc = call.parent();
    while let Some(parent) = anc {
        let pk = parent.kind_id();
        if pk == ks.await_expression {
            return true;
        }
        if pk == ks.lambda_literal || pk == ks.function_declaration {
            break;
        }
        anc = parent.parent();
    }
    let mut cur = call;
    loop {
        let ck = cur.kind_id();
        if ck == ks.await_expression {
            return true;
        }
        let next = if ck == ks.navigation_expression {
            cur.child_by_field_id(fs.target)
        } else if ck == ks.try_expression || ck == ks.unsafe_expression {
            cur.child_by_field_id(fs.expr)
                .or_else(|| last_named_child(cur))
        } else if ck == ks.call_expression || ck == ks.parenthesized_expression {
            first_named_child(cur)
        } else {
            None
        };
        let Some(child) = next else {
            return false;
        };
        cur = child;
    }
}

/// Unwraps `Optional<T>` / `Swift.Optional<T>` to `T` for contextual implicit-member lookup.
fn unwrap_optional_type(ty: &str) -> &str {
    let trimmed = ty.trim();
    trimmed
        .strip_prefix("Swift.Optional<")
        .or_else(|| trimmed.strip_prefix("Optional<"))
        .and_then(|rest| rest.strip_suffix('>'))
        .map_or(trimmed, str::trim)
}

/// Returns the root leading-dot `call_expression` or `prefix_expression` of a chained member
/// expression (e.g. `.make().configure()` -> `.make()`), if the chain starts with `.`.
fn leading_dot_chain_root<'tree>(mut node: AstNode<'tree>, src: &str) -> Option<AstNode<'tree>> {
    let ks = kinds();
    let fs = fields();
    loop {
        let nk = node.kind_id();
        if nk == ks.prefix_expression && node.text(src).starts_with('.') {
            return Some(node);
        } else if nk == ks.call_expression {
            let callee = first_named_child(node)?;
            if callee.kind_id() == ks.prefix_expression && callee.text(src).starts_with('.') {
                return Some(node);
            }
            node = callee;
        } else if nk == ks.navigation_expression {
            node = unwrap_non_dot_prefix(node.child_by_field_id(fs.target)?, src);
        } else {
            return None;
        }
    }
}

/// Unwraps a single-element parenthesized or tuple expression (`(expr)`).
fn single_parenthesized(node: AstNode<'_>) -> Option<AstNode<'_>> {
    if node.named_child_count() != 1 {
        return None;
    }
    let only = first_named_child(node)?;
    Some(only.child_by_field_id(fields().value).unwrap_or(only))
}

/// Returns the canonical external label of a Swift standard-library collection method when
/// called with a sole trailing closure (`x.first { ... }` binds `where:`).
fn stdlib_trailing_closure_label(callee: &str) -> Option<&'static str> {
    match callee {
        "first" | "last" | "contains" | "firstIndex" | "lastIndex" | "removeAll" => Some("where"),
        "drop" | "prefix" => Some("while"),
        "partition" | "sort" | "sorted" | "min" | "max" => Some("by"),
        _ => None,
    }
}

/// Returns the standard Swift unsafe buffer pointer type passed to the closure of
/// `withUnsafe*BufferPointer` / `withUnsafe*Bytes` / `withContiguous*StorageIfAvailable`.
fn stdlib_buffer_closure_param(method: &str) -> Option<&'static str> {
    match method {
        "withUnsafeMutableBufferPointer" | "withContiguousMutableStorageIfAvailable" => {
            Some("UnsafeMutableBufferPointer")
        }
        "withUnsafeBufferPointer" | "withContiguousStorageIfAvailable" => {
            Some("UnsafeBufferPointer")
        }
        "withUnsafeBytes" => Some("UnsafeRawBufferPointer"),
        "withUnsafeMutableBytes" => Some("UnsafeMutableRawBufferPointer"),
        _ => None,
    }
}

/// If `node` is `Array(expr)` (a single unlabelled argument), returns `expr`.
fn unwrap_array_init_arg<'tree>(node: AstNode<'tree>, src: &str) -> Option<AstNode<'tree>> {
    let ks = kinds();
    let fs = fields();
    if node.kind_id() != ks.call_expression || is_subscript(node) {
        return None;
    }
    let callee = first_named_child(node)?;
    if callee.kind_id() != ks.simple_identifier || callee.text(src) != "Array" {
        return None;
    }
    let suffix = find_named_child(node, |child| child.kind_id() == ks.call_suffix)?;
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
    val_opt
}

/// Returns the bound type of a `Range<T>` or `ClosedRange<T>`.
fn range_bound_type(base: &str) -> Option<String> {
    let trimmed = base.trim().trim_start_matches("Swift.");
    let inner = trimmed
        .strip_prefix("Range<")
        .or_else(|| trimmed.strip_prefix("ClosedRange<"))
        .and_then(|rest| rest.strip_suffix('>'))?
        .trim();
    (!inner.is_empty()).then(|| inner.to_owned())
}

/// Returns the type of `base[...]` for arrays, dictionaries, and single-parameter generic containers.
fn subscript_type(base: &str) -> Option<String> {
    if let Some(inner) = base
        .strip_prefix("Dictionary<")
        .and_then(|rest| rest.strip_suffix('>'))
    {
        let (_, value) = split_top_level_comma(inner)?;
        return Some(value.trim().to_owned());
    }
    element_type(base).or_else(|| {
        let path = type_path(base);
        (!matches!(path, "Range" | "ClosedRange" | "Result")).then(|| single_generic_arg(base))?
    })
}

/// Splits `K, V` at its first top-level comma.
fn split_top_level_comma(args: &str) -> Option<(&str, &str)> {
    let mut depth: u32 = 0;
    for (idx, ch) in args.char_indices() {
        match ch {
            '<' => depth = depth.saturating_add(1),
            '>' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                return Some((args.get(..idx)?, args.get(idx.saturating_add(1)..)?));
            }
            _ => {}
        }
    }
    None
}

/// Extracts the target type node from a type-casting pattern (`catch let err as IOError`,
/// `case let x as Foo:`).
fn find_cast_pattern_type(node: AstNode<'_>) -> Option<AstNode<'_>> {
    let ks = kinds();
    let mut found = None;
    for_each_named_child(node, |child| {
        if found.is_some() {
            return;
        }
        if ks.is_type_kind(child.kind_id()) {
            found = Some(child);
        } else {
            found = find_cast_pattern_type(child);
        }
    });
    found
}

/// Returns `true` if `ty` names a Swift standard integer type.
fn is_int_type(ty: &str) -> bool {
    matches!(
        ty,
        "Int"
            | "UInt"
            | "Int8"
            | "UInt8"
            | "Int16"
            | "UInt16"
            | "Int32"
            | "UInt32"
            | "Int64"
            | "UInt64"
    )
}

/// Returns `true` if a subscript `call` indexes with a range (`arr[a..<b]`, `arr[a...]`),
/// which yields a slice rather than a single element.
fn is_range_subscript(call: AstNode<'_>) -> bool {
    let ks = kinds();
    find_named_child(call, |child| child.kind_id() == ks.call_suffix)
        .and_then(|suffix| find_named_child(suffix, |child| child.kind_id() == ks.value_arguments))
        .and_then(|args| find_named_child(args, |arg| arg.kind_id() == ks.value_argument))
        .and_then(|arg| arg.child_by_field_id(fields().value))
        .is_some_and(|val| {
            let vk = val.kind_id();
            vk == ks.range_expression
                || vk == ks.open_start_range_expression
                || vk == ks.open_end_range_expression
                || vk == ks.fully_open_range
        })
}

/// Collects `(name, node)` for every identifier a pattern binds.
fn collect_pattern_names<'tree, 'src>(
    node: AstNode<'tree>,
    src: &'src str,
    out: &mut Vec<(&'src str, AstNode<'tree>)>,
) {
    let ks = kinds();
    let fs = fields();
    let node_is_pattern = node.kind_id() == ks.pattern;
    for_each_fielded_child(node, |fid, child| {
        let ck = child.kind_id();
        if fid == fs.bound_identifier
            || (fid == 0
                && ck == ks.simple_identifier
                && node_is_pattern
                && child
                    .next_sibling()
                    .is_none_or(|sib| sib.kind_id() != ks.tok_colon))
        {
            out.push((child.text(src).trim_matches('`'), child));
        } else if ck == ks.pattern
            || ck == ks.switch_pattern
            || ck == ks.tuple_pattern
            || ck == ks.value_binding_pattern
        {
            collect_pattern_names(child, src, out);
        } else {
            // Other pattern child.
        }
    });
}
