//! Collects [`ImplementsEvidence`]: places where a value of a concrete type is used as an
//! interface type, so structural dispatch from that interface to the type is certain.
//!
//! Go has no `implements` clause, so the core only knows that a type's method set satisfies an
//! interface. A site in the source that converts a `T` value to an `I` shows the value really
//! flows there:
//!
//! - `var _ I = (*T)(nil)` and other typed initializers (`var x I = &T{}`);
//! - `return &T{}` from a function whose result is declared as `I`;
//! - assignments to a variable, field or element declared as `I` (`x = t`, `s.f = t`,
//!   `m[k] = t`, `s = append(s, t)`);
//! - keyed or positional fields of a composite literal (`S{f: &T{}}`, `[]I{T{}}`);
//! - arguments to a function or method declared in the same file (`register(&T{})`).
//!
//! Only types that are syntactically certain are used: composite literals, conversions,
//! `new(T)`, results of same-file functions, and variables whose single declaration gives
//! them an explicit type. Go's static typing makes a variable's declared type its type for
//! its whole scope, so no flow analysis is needed. Names that are type parameters are never
//! used. Every pair is resolved by the core in this file's scope; a pair whose interface is not
//! an interface, or whose type does not implement it, is ignored there.

use std::collections::HashMap;

use uhdiff_hir::hir::{self, BindingSource, Callable, ImplementsEvidence, TypeKind};
use uhdiff_hir::parse::treesitter::Span;

use super::{extract_return_types, extract_type_params, receiver_type_params};
use crate::ast::{
    AstNode, TreeCursor, any_named_child, fields, for_each_named_child,
    for_each_named_child_cursor, func_parts, kinds, three_fields, two_fields,
};

/// Appends the [`ImplementsEvidence`] found anywhere in the file to `hir.implementations`.
pub(crate) fn collect(root: AstNode<'_>, source: &str, hir: &mut hir::File) {
    let mut pairs = Vec::new();
    {
        let scan = Scan::new(source, hir);
        let mut cursor = root.walk();
        scan.walk_cursor(&mut cursor, &Context::default(), &mut pairs);
    }
    pairs.sort();
    pairs.dedup();
    hir.implementations.extend(
        pairs
            .into_iter()
            .map(|(type_name, interface)| ImplementsEvidence::new(type_name, interface)),
    );
}

/// What is known about the innermost function around a node.
#[derive(Debug, Default)]
struct Context<'ctx> {
    /// Declared result types of the innermost function or function literal.
    results: Vec<String>,
    /// Type parameter names in scope (of the function, or of a generic receiver).
    type_params: &'ctx [String],
    /// How often each name is declared anywhere in the enclosing top-level function.
    decls: Option<&'ctx HashMap<&'ctx str, u32>>,
    /// Byte range `(start_byte, end_byte)` of the enclosing top-level function.
    func_range: Option<(u32, u32)>,
}

/// File-wide lookup tables built from the already extracted [`hir::File`].
#[derive(Debug)]
struct Scan<'src> {
    /// The file's source text.
    source: &'src str,
    /// The file's declarations.
    hir: &'src hir::File,
    /// Bindings grouped by name.
    bindings: HashMap<&'src str, Vec<&'src hir::Binding>>,
}

/// Whether `inner` lies within `(outer_start, outer_end)`.
const fn range_contains_span(outer: (u32, u32), inner: Span) -> bool {
    outer.0 <= inner.start_byte && inner.end_byte <= outer.1
}

/// Whether `(inner_start, inner_end)` lies within `outer`.
const fn span_contains_range(outer: Span, inner: (u32, u32)) -> bool {
    outer.start_byte <= inner.0 && inner.1 <= outer.end_byte
}

/// First word of a type parameter entry (`"K comparable"` -> `"K"`).
fn type_param_name(entry: &str) -> &str {
    entry.split_whitespace().next().unwrap_or(entry)
}

/// The base type name a value or target type refers to: pointer markers and type arguments
/// dropped (`*Set[K, V]` -> `Set`, `*vfs.MemFS` -> `vfs.MemFS`), or `None` when the text is not
/// a (possibly package-qualified) named type.
fn named_type(text: &str) -> Option<&str> {
    let trimmed = text.trim().trim_start_matches('*').trim();
    let base = trimmed.split('[').next().unwrap_or(trimmed).trim();
    let mut parts = base.split('.');
    let valid = |part: &str| {
        part.chars()
            .next()
            .is_some_and(|ch| ch.is_alphabetic() || ch == '_')
            && part.chars().all(|ch| ch.is_alphanumeric() || ch == '_')
    };
    let first = parts.next()?;
    let ok = valid(first) && parts.clone().count() <= 1 && parts.all(valid);
    (ok && !matches!(base, "error" | "any")).then_some(base)
}

/// The element type of a slice, array or map type text (`[]I`, `[4]I`, `map[K]I` -> `I`).
fn element_type(text: &str) -> Option<&str> {
    let trimmed = text.trim();
    let rest = trimmed.strip_prefix("map").unwrap_or(trimmed);
    if !rest.starts_with('[') {
        return None;
    }
    let mut depth = 0_u32;
    for (idx, ch) in rest.char_indices() {
        match ch {
            '[' => depth = depth.saturating_add(1),
            ']' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return rest.get(idx.saturating_add(1)..).map(str::trim);
                }
            }
            _ => {}
        }
    }
    None
}

/// The value expression of a composite literal element (`v` in `k: v` or in `v`).
fn literal_value(element: AstNode<'_>) -> Option<AstNode<'_>> {
    let ks = kinds();
    let value = if element.kind_id() == ks.keyed_element {
        element.child_by_field_id(fields().value)?
    } else {
        element
    };
    if value.kind_id() == ks.literal_element {
        value.named_child(0)
    } else {
        Some(value)
    }
}

/// The named children of `node`.
fn children(node: AstNode<'_>) -> Vec<AstNode<'_>> {
    let mut out = Vec::with_capacity(node.named_child_count());
    for_each_named_child(node, |child| out.push(child));
    out
}

/// The value expressions of an `expression_list` (or the node itself when it is not a list).
fn expressions(node: AstNode<'_>) -> Vec<AstNode<'_>> {
    if node.kind_id() == kinds().expression_list {
        children(node)
    } else {
        vec![node]
    }
}

/// Counts every name declared inside `node` (parameters, receivers, `:=`, `var`, `const`,
/// range variables, type-switch aliases). A type-switch alias in a clause that lists several
/// types has the switched value's (interface) type there, so it is counted twice to keep it
/// from being resolved through its first clause type.
fn count_decls<'src>(node: AstNode<'_>, source: &'src str, counts: &mut HashMap<&'src str, u32>) {
    let mut cursor = node.walk();
    count_decls_cursor(&mut cursor, source, counts);
}

/// Recursive cursor implementation of [`count_decls`] with O(1) leaf pruning.
fn count_decls_cursor<'src>(
    cursor: &mut TreeCursor<'_>,
    source: &'src str,
    counts: &mut HashMap<&'src str, u32>,
) {
    let node = AstNode::new(cursor.node());
    let ks = kinds();
    let kind_id = node.kind_id();
    if ks.is_walk_leaf(kind_id) {
        return;
    }
    let fs = fields();
    let mut bump = |name: &'src str, by: u32| {
        if name != "_" {
            let entry = counts.entry(name).or_insert(0);
            *entry = entry.saturating_add(by);
        }
    };
    if kind_id == ks.parameter_declaration
        || kind_id == ks.variadic_parameter_declaration
        || kind_id == ks.var_spec
        || kind_id == ks.const_spec
    {
        for_each_named_child(node, |child| {
            if child.kind_id() == ks.identifier {
                bump(child.text(source), 1);
            }
        });
    } else if kind_id == ks.short_var_declaration || kind_id == ks.range_clause {
        if let Some(left) = node.child_by_field_id(fs.left) {
            let left_kind = left.kind_id();
            if left_kind == ks.expression_list {
                for_each_named_child(left, |child| {
                    if child.kind_id() == ks.identifier {
                        bump(child.text(source), 1);
                    }
                });
            } else if left_kind == ks.identifier {
                bump(left.text(source), 1);
            } else {
                // Other left-hand expression.
            }
        }
    } else if kind_id == ks.type_switch_statement {
        if let Some(alias) = node
            .child_by_field_id(fs.alias)
            .and_then(|list| list.named_child(0))
        {
            let multi = any_named_child(node, |case| {
                if case.kind_id() != ks.type_case {
                    return false;
                }
                let colon = case_colon(case, source);
                let mut type_count = 0_usize;
                for_each_named_child(case, |child| {
                    if child.end_byte() <= colon {
                        type_count = type_count.saturating_add(1);
                    }
                });
                type_count > 1
            });
            bump(alias.text(source), if multi { 2 } else { 1 });
        }
    } else {
        // Other node kinds do not declare names.
    }
    for_each_named_child_cursor(cursor, |child_cursor| {
        count_decls_cursor(child_cursor, source, counts);
    });
}

/// Byte offset of the `:` that ends a `type_case` header (the end of the case when absent).
fn case_colon(case: AstNode<'_>, source: &str) -> usize {
    case.text(source).find(':').map_or_else(
        || case.end_byte(),
        |offset| case.start_byte().saturating_add(offset),
    )
}

impl<'src> Scan<'src> {
    /// Indexes the bindings of `hir`.
    fn new(source: &'src str, hir: &'src hir::File) -> Self {
        let mut bindings: HashMap<&str, Vec<&hir::Binding>> = HashMap::new();
        for binding in &hir.bindings {
            bindings
                .entry(binding.name.as_str())
                .or_default()
                .push(binding);
        }
        Self {
            source,
            hir,
            bindings,
        }
    }

    /// Walks the node currently focused by `cursor`, recording evidence pairs
    /// `(concrete type, interface)` into `out`.
    fn walk_cursor(
        &self,
        cursor: &mut TreeCursor<'_>,
        ctx: &Context<'_>,
        out: &mut Vec<(String, String)>,
    ) {
        let node = AstNode::new(cursor.node());
        let ks = kinds();
        let kind_id = node.kind_id();
        if ks.is_walk_leaf(kind_id) {
            return;
        }
        if kind_id == ks.function_declaration || kind_id == ks.method_declaration {
            self.walk_function(node, out);
            return;
        }
        if kind_id == ks.func_literal {
            let inner = Context {
                results: node
                    .child_by_field_id(fields().result)
                    .map_or_else(Vec::new, |res| extract_return_types(res, self.source)),
                type_params: ctx.type_params,
                decls: ctx.decls,
                func_range: ctx.func_range,
            };
            for_each_named_child_cursor(cursor, |child_cursor| {
                self.walk_cursor(child_cursor, &inner, out);
            });
            return;
        }
        if kind_id == ks.var_spec {
            self.var_spec(node, ctx, out);
        } else if kind_id == ks.return_statement {
            self.return_statement(node, ctx, out);
        } else if kind_id == ks.assignment_statement {
            self.assignment(node, ctx, out);
        } else if kind_id == ks.composite_literal {
            self.composite_literal(node, ctx, out);
        } else if kind_id == ks.call_expression {
            self.call_arguments(node, ctx, out);
        } else {
            // Other expression or statement container.
        }
        for_each_named_child_cursor(cursor, |child_cursor| {
            self.walk_cursor(child_cursor, ctx, out);
        });
    }

    /// Walks a top-level function or method with its own declaration counts, results and type
    /// parameters.
    fn walk_function(&self, node: AstNode<'_>, out: &mut Vec<(String, String)>) {
        let parts = func_parts(node);
        let Some(body) = parts.body else {
            return;
        };
        let mut decls = HashMap::new();
        count_decls(node, self.source, &mut decls);
        let type_params: Vec<String> = parts
            .type_parameters
            .map(|list| extract_type_params(list, self.source))
            .into_iter()
            .chain(
                parts
                    .receiver
                    .map(|recv| receiver_type_params(recv, self.source)),
            )
            .flatten()
            .map(|entry| type_param_name(&entry).to_owned())
            .collect();
        let ctx = Context {
            results: parts
                .result
                .map_or_else(Vec::new, |res| extract_return_types(res, self.source)),
            type_params: &type_params,
            decls: Some(&decls),
            func_range: Some(node.byte_range()),
        };
        let mut body_cursor = body.walk();
        self.walk_cursor(&mut body_cursor, &ctx, out);
    }

    /// Records a pair when both sides are named types and neither is a type parameter in
    /// scope (`extra` holds the type parameters of the declaration the interface comes from).
    fn push(
        ctx: &Context<'_>,
        value: Option<&str>,
        interface: Option<&str>,
        extra: &[String],
        out: &mut Vec<(String, String)>,
    ) {
        let (Some(value_name), Some(interface_text)) = (value.and_then(named_type), interface)
        else {
            return;
        };
        let Some(interface_name) = named_type(interface_text.trim_start_matches("...")) else {
            return;
        };
        let is_param = |name: &str| {
            ctx.type_params.iter().any(|param| param == name)
                || extra.iter().any(|param| type_param_name(param) == name)
        };
        if value_name != interface_name && !is_param(value_name) && !is_param(interface_name) {
            out.push((value_name.to_owned(), interface_name.to_owned()));
        }
    }

    /// How often `name` is declared in the enclosing top-level function (0 outside one).
    fn decl_count(ctx: &Context<'_>, name: &str) -> u32 {
        ctx.decls
            .and_then(|decls| decls.get(name).copied())
            .unwrap_or(0)
    }

    /// The explicit type of the variable `name` used at byte range `at`: its only declaration in
    /// the enclosing function, or a package-level variable of this file when the function does
    /// not declare the name.
    fn ident_type(&self, name: &str, at: (u32, u32), ctx: &Context<'_>) -> Option<&'src str> {
        let count = Self::decl_count(ctx, name);
        let mut found = self
            .bindings
            .get(name)?
            .iter()
            .filter(|binding| match count {
                0 => binding.enclosing_callable.is_none(),
                1 => {
                    binding.enclosing_callable.is_some()
                        && ctx
                            .func_range
                            .is_some_and(|func| range_contains_span(func, binding.span))
                        && span_contains_range(binding.scope_span, at)
                }
                _ => false,
            });
        let binding = found.next()?;
        if found.next().is_some() {
            return None;
        }
        if let BindingSource::ExplicitType { type_name } = &binding.source
            && !type_name.starts_with("func(")
        {
            Some(type_name.as_str())
        } else {
            None
        }
    }

    /// The only top-level function of this file named `name`, unless the enclosing function
    /// declares a local of that name.
    fn same_file_function(&self, name: &str, ctx: &Context<'_>) -> Option<&'src Callable> {
        if Self::decl_count(ctx, name) != 0 {
            return None;
        }
        let mut found = self
            .hir
            .callables
            .iter()
            .filter(|callable| callable.owner_type.is_none() && callable.name == name);
        let callable = found.next()?;
        found.next().is_none().then_some(callable)
    }

    /// The only method `name` this file declares on `owner`.
    fn same_file_method(&self, owner: &str, name: &str) -> Option<&'src Callable> {
        let mut found = self.hir.callables.iter().filter(|callable| {
            callable.owner_type.as_deref() == Some(owner) && callable.name == name
        });
        let callable = found.next()?;
        found.next().is_none().then_some(callable)
    }

    /// The struct named `name` declared in this file.
    fn same_file_struct(&self, name: &str) -> Option<&'src hir::TypeDecl> {
        self.hir
            .types
            .iter()
            .find(|decl| decl.name == name && decl.kind == TypeKind::Struct)
    }

    /// The static type of `expr` when it is syntactically certain.
    fn value_type(&self, expr: AstNode<'_>, ctx: &Context<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let kind_id = expr.kind_id();
        if kind_id == ks.parenthesized_expression {
            self.value_type(expr.named_child(0)?, ctx)
        } else if kind_id == ks.composite_literal
            || kind_id == ks.type_conversion_expression
            || kind_id == ks.type_assertion_expression
        {
            expr.child_by_field_id(fs.type_)
                .map(|ty| ty.text(self.source).to_owned())
        } else if kind_id == ks.unary_expression {
            let (op_opt, operand_opt) = two_fields(expr, fs.operator, fs.operand);
            if op_opt?.text(self.source) == "&" {
                self.value_type(operand_opt?, ctx)
            } else {
                None
            }
        } else if kind_id == ks.call_expression {
            self.call_type(expr, ctx)
        } else if kind_id == ks.identifier {
            self.ident_type(expr.text(self.source), expr.byte_range(), ctx)
                .map(str::to_owned)
        } else {
            None
        }
    }

    /// The type of a call that is a conversion (`(*T)(nil)`, `T(x)` for a type of this file),
    /// `new(T)`, or a call to a same-file function with one non-generic result.
    fn call_type(&self, call: AstNode<'_>, ctx: &Context<'_>) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let (func_opt, args_opt) = two_fields(call, fs.function, fs.arguments);
        let function = func_opt?;
        let func_kind = function.kind_id();
        if func_kind == ks.parenthesized_expression {
            let inner = function.named_child(0)?;
            if inner.kind_id() != ks.unary_expression {
                return None;
            }
            let (op_opt, operand_opt) = two_fields(inner, fs.operator, fs.operand);
            if op_opt.is_none_or(|op| op.text(self.source) != "*") {
                return None;
            }
            let operand = operand_opt?;
            // `(*T)(nil)` only converts: `T` is a type even when declared in another file of
            // the package (core drops the pair if it does not resolve to one). A local `T`
            // would make this a call through a dereferenced function pointer.
            let op_kind = operand.kind_id();
            let is_type_name = (op_kind == ks.identifier
                || op_kind == ks.selector_expression
                || op_kind == ks.type_identifier
                || op_kind == ks.qualified_type)
                && Self::decl_count(ctx, operand.text(self.source)) == 0;
            is_type_name.then(|| operand.text(self.source).to_owned())
        } else if func_kind == ks.identifier {
            let name = function.text(self.source);
            if name == "new" {
                return args_opt
                    .and_then(|args| args.named_child(0))
                    .map(|arg| arg.text(self.source).to_owned());
            }
            if self.is_type_of_file(name, ctx) {
                return Some(name.to_owned());
            }
            let callee = self.same_file_function(name, ctx)?;
            let [result] = callee.return_types.as_slice() else {
                return None;
            };
            Self::concrete_result(callee, result)
        } else {
            None
        }
    }

    /// Whether `name` is a type declared in this file and not shadowed by a local declaration.
    fn is_type_of_file(&self, name: &str, ctx: &Context<'_>) -> bool {
        Self::decl_count(ctx, name) == 0 && self.hir.types.iter().any(|decl| decl.name == name)
    }

    /// A callee's declared result type, unless it is one of the callee's type parameters.
    fn concrete_result(callee: &Callable, result: &str) -> Option<String> {
        let base = named_type(result)?;
        (!callee
            .type_params
            .iter()
            .any(|param| type_param_name(param) == base))
        .then(|| result.to_owned())
    }

    /// The declared type of an assignment target: a variable, a field of a same-file struct
    /// (`s.f`), or an element of a slice or map variable or field (`m[k]`).
    fn target_type(&self, target: AstNode<'_>, ctx: &Context<'_>) -> Option<(String, Vec<String>)> {
        let ks = kinds();
        let fs = fields();
        let kind_id = target.kind_id();
        if kind_id == ks.identifier {
            self.ident_type(target.text(self.source), target.byte_range(), ctx)
                .map(|ty| (ty.to_owned(), Vec::new()))
        } else if kind_id == ks.selector_expression {
            let (operand_opt, field_opt) = two_fields(target, fs.operand, fs.field);
            let operand = operand_opt?;
            let field = field_opt?.text(self.source);
            if operand.kind_id() != ks.identifier {
                return None;
            }
            let owner = self.ident_type(operand.text(self.source), operand.byte_range(), ctx)?;
            let decl = self.same_file_struct(named_type(owner)?)?;
            decl.fields
                .iter()
                .find(|candidate| candidate.name.as_deref() == Some(field))
                .map(|found| (found.type_name.clone(), decl.type_params.clone()))
        } else if kind_id == ks.index_expression {
            let (container, params) =
                self.target_type(target.child_by_field_id(fs.operand)?, ctx)?;
            element_type(&container).map(|elem| (elem.to_owned(), params))
        } else {
            None
        }
    }

    /// `var x I = v` (including `var _ I = (*T)(nil)`).
    fn var_spec(&self, spec: AstNode<'_>, ctx: &Context<'_>, out: &mut Vec<(String, String)>) {
        let ks = kinds();
        let fs = fields();
        let (Some(ty), Some(values)) = two_fields(spec, fs.type_, fs.value) else {
            return;
        };
        let mut names = 0_usize;
        for_each_named_child(spec, |child| {
            if child.kind_id() == ks.identifier {
                names = names.saturating_add(1);
            }
        });
        let value_nodes = expressions(values);
        if value_nodes.len() != names {
            return;
        }
        let interface = ty.text(self.source);
        for value in value_nodes {
            Self::push(
                ctx,
                self.value_type(value, ctx).as_deref(),
                Some(interface),
                &[],
                out,
            );
        }
    }

    /// `return v1, v2` against the declared results, or `return f()` for a same-file `f` with
    /// as many results.
    fn return_statement(
        &self,
        node: AstNode<'_>,
        ctx: &Context<'_>,
        out: &mut Vec<(String, String)>,
    ) {
        let Some(list) = node.named_child(0) else {
            return;
        };
        let values = expressions(list);
        if values.len() == ctx.results.len() {
            for (value, result) in values.into_iter().zip(&ctx.results) {
                Self::push(
                    ctx,
                    self.value_type(value, ctx).as_deref(),
                    Some(result),
                    &[],
                    out,
                );
            }
            return;
        }
        let [call] = values.as_slice() else {
            return;
        };
        let ks = kinds();
        if call.kind_id() != ks.call_expression {
            return;
        }
        let Some(callee) = call
            .child_by_field_id(fields().function)
            .filter(|function| function.kind_id() == ks.identifier)
            .and_then(|function| self.same_file_function(function.text(self.source), ctx))
        else {
            return;
        };
        if callee.return_types.len() != ctx.results.len() {
            return;
        }
        for (got, result) in callee.return_types.iter().zip(&ctx.results) {
            Self::push(
                ctx,
                Self::concrete_result(callee, got).as_deref(),
                Some(result),
                &[],
                out,
            );
        }
    }

    /// `x = v`, `s.f = v`, `m[k] = v`, and `s = append(s, v...)`.
    fn assignment(&self, node: AstNode<'_>, ctx: &Context<'_>, out: &mut Vec<(String, String)>) {
        let fs = fields();
        let (op_opt, left_opt, right_opt) = three_fields(node, fs.operator, fs.left, fs.right);
        if op_opt.is_none_or(|op| op.text(self.source) != "=") {
            return;
        }
        let (Some(left), Some(right)) = (left_opt, right_opt) else {
            return;
        };
        let (targets, values) = (expressions(left), expressions(right));
        if targets.len() != values.len() {
            return;
        }
        for (target, value) in targets.into_iter().zip(values) {
            if let Some((ty, params)) = self.target_type(target, ctx) {
                Self::push(
                    ctx,
                    self.value_type(value, ctx).as_deref(),
                    Some(&ty),
                    &params,
                    out,
                );
            }
        }
    }

    /// Elements of a slice or map literal (`[]I{&T{}}`), and fields of a same-file struct
    /// literal, keyed (`S{f: v}`) or positional (`S{v1, v2}`).
    fn composite_literal(
        &self,
        node: AstNode<'_>,
        ctx: &Context<'_>,
        out: &mut Vec<(String, String)>,
    ) {
        let ks = kinds();
        let fs = fields();
        let (Some(ty), Some(body)) = two_fields(node, fs.type_, fs.body) else {
            return;
        };
        let ty_text = ty.text(self.source);
        let elements = children(body);
        if let Some(elem) = element_type(ty_text) {
            for value in elements.into_iter().filter_map(literal_value) {
                Self::push(
                    ctx,
                    self.value_type(value, ctx).as_deref(),
                    Some(elem),
                    &[],
                    out,
                );
            }
            return;
        }
        let Some(decl) = named_type(ty_text).and_then(|name| self.same_file_struct(name)) else {
            return;
        };
        let keyed = elements
            .iter()
            .all(|element| element.kind_id() == ks.keyed_element);
        let positional = elements
            .iter()
            .all(|element| element.kind_id() != ks.keyed_element);
        for (idx, element) in elements.iter().enumerate() {
            let field = if keyed {
                let Some(key) = element
                    .child_by_field_id(fs.key)
                    .map(|key| key.text(self.source).trim())
                else {
                    continue;
                };
                decl.fields
                    .iter()
                    .find(|candidate| candidate.name.as_deref() == Some(key))
            } else if positional && elements.len() == decl.fields.len() {
                decl.fields.get(idx)
            } else {
                None
            };
            if let (Some(target_field), Some(value)) = (field, literal_value(*element)) {
                Self::push(
                    ctx,
                    self.value_type(value, ctx).as_deref(),
                    Some(&target_field.type_name),
                    &decl.type_params,
                    out,
                );
            }
        }
    }

    /// Arguments to `append` on a slice of interfaces, to a same-file function, or to a
    /// method this file declares on the receiver variable's type.
    fn call_arguments(
        &self,
        call: AstNode<'_>,
        ctx: &Context<'_>,
        out: &mut Vec<(String, String)>,
    ) {
        let ks = kinds();
        let fs = fields();
        let (Some(function), Some(args)) = two_fields(call, fs.function, fs.arguments) else {
            return;
        };
        let arg_nodes = children(args);
        let func_kind = function.kind_id();
        let callee = if func_kind == ks.identifier {
            let name = function.text(self.source);
            if name == "append" {
                let mut rest = arg_nodes.into_iter();
                let Some((container, params)) =
                    rest.next().and_then(|first| self.target_type(first, ctx))
                else {
                    return;
                };
                let Some(elem) = element_type(&container) else {
                    return;
                };
                for value in rest {
                    Self::push(
                        ctx,
                        self.value_type(value, ctx).as_deref(),
                        Some(elem),
                        &params,
                        out,
                    );
                }
                return;
            }
            self.same_file_function(name, ctx)
        } else if func_kind == ks.selector_expression {
            let (Some(operand), Some(method)) = two_fields(function, fs.operand, fs.field) else {
                return;
            };
            if operand.kind_id() != ks.identifier {
                return;
            }
            self.ident_type(operand.text(self.source), operand.byte_range(), ctx)
                .and_then(named_type)
                .and_then(|owner| self.same_file_method(owner, method.text(self.source)))
        } else {
            None
        };
        let Some(target) = callee else {
            return;
        };
        let mut generics = target.type_params.clone();
        if let Some(decl) = target
            .owner_type
            .as_deref()
            .and_then(|owner| self.hir.types.iter().find(|decl| decl.name == owner))
        {
            generics.extend(decl.type_params.iter().cloned());
        }
        for (idx, value) in arg_nodes.into_iter().enumerate() {
            if value.kind_id() == ks.variadic_argument {
                continue;
            }
            let param = target.params.get(idx).or_else(|| {
                target
                    .params
                    .last()
                    .filter(|last| last.type_name.starts_with("..."))
            });
            if let Some(target_param) = param {
                Self::push(
                    ctx,
                    self.value_type(value, ctx).as_deref(),
                    Some(&target_param.type_name),
                    &generics,
                    out,
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::extract::file;

    /// The `(type, interface)` evidence pairs extracted from `source`.
    fn pairs(source: &str) -> Vec<(String, String)> {
        file(source)
            .expect("valid Go should extract")
            .implementations
            .into_iter()
            .map(|entry| (entry.type_name, entry.interface))
            .collect()
    }

    /// Builds the expected pair list.
    fn expect(list: &[(&str, &str)]) -> Vec<(String, String)> {
        list.iter()
            .map(|&(ty, iface)| (ty.to_owned(), iface.to_owned()))
            .collect()
    }

    #[test]
    fn records_typed_initializers_and_returns() {
        let source = concat!(
            "package p\n",
            "var _ I = (*T)(nil)\n",
            "var _ vfs.FS = memFS{}\n",
            "var d J = new(U)\n",
            "func New() (I, error) {\n",
            "    t := &T2{}\n",
            "    return t, nil\n",
            "}\n",
            "func Make() K { return newV() }\n",
            "func newV() *V { return &V{} }\n",
        );
        assert_eq!(
            pairs(source),
            expect(&[
                ("T", "I"),
                ("T2", "I"),
                ("U", "J"),
                ("V", "K"),
                ("memFS", "vfs.FS"),
            ])
        );
    }

    #[test]
    fn records_assignments_fields_elements_and_arguments() {
        let source = concat!(
            "package p\n",
            "type S struct {\n",
            "    r Reader\n",
            "    all []Reader\n",
            "    byName map[string]Reader\n",
            "}\n",
            "func register(r Reader, rest ...Writer) {}\n",
            "func (s *S) use(r Reader) {}\n",
            "func f(s *S) {\n",
            "    var x Reader\n",
            "    x = &A{}\n",
            "    s.r = B{}\n",
            "    s.all = append(s.all, &C{})\n",
            "    s.byName[\"d\"] = &D{}\n",
            "    _ = S{r: &E{}}\n",
            "    _ = []Writer{&F{}}\n",
            "    register(&G{}, &H{}, &H2{})\n",
            "    s.use(&I{})\n",
            "}\n",
        );
        assert_eq!(
            pairs(source),
            expect(&[
                ("A", "Reader"),
                ("B", "Reader"),
                ("C", "Reader"),
                ("D", "Reader"),
                ("E", "Reader"),
                ("F", "Writer"),
                ("G", "Reader"),
                ("H", "Writer"),
                ("H2", "Writer"),
                ("I", "Reader"),
            ])
        );
    }

    #[test]
    fn skips_type_parameters_shadowing_and_multi_type_cases() {
        let source = concat!(
            "package p\n",
            "func g[T Reader](t T) Reader { return t }\n",
            "func h(x any) Reader {\n",
            "    switch v := x.(type) {\n",
            "    case *A, *B:\n",
            "        return v\n",
            "    }\n",
            "    return nil\n",
            "}\n",
            "func k(y *C) Reader {\n",
            "    if true {\n",
            "        y := other()\n",
            "        return y\n",
            "    }\n",
            "    return nil\n",
            "}\n",
        );
        assert_eq!(pairs(source), expect(&[]));
    }
}
