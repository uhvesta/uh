//! Walks Go function bodies and expressions to extract calls, local/global bindings,
//! generic call sites, range loops, type switches, closures, and function tables.

use uhdiff_hir::edge::PossibleReason;
use uhdiff_hir::hir::{self, Binding, BindingSource, CallSite};
use uhdiff_hir::parse::treesitter::Span;

use crate::ast::{
    AstNode, TreeCursor, fields, for_each_named_child, for_each_named_child_cursor, kinds,
    three_fields, two_fields,
};
use crate::extract::{
    anon_struct_type_text, extract_params_with_types, extract_type_decl, func_results,
    named_results_with_types, split_group, unnamed_func_types,
};

/// Walks a block or expression subtree to collect all call sites and bindings.
pub(crate) fn walk_node(
    node: AstNode<'_>,
    source: &str,
    enclosing_callable: Option<usize>,
    scope_span: Span,
    hir: &mut hir::File,
) {
    let mut cursor = node.walk();
    walk_cursor(&mut cursor, source, enclosing_callable, scope_span, hir);
}

/// Walks the node currently focused by `cursor` using cached integer kind IDs and leaf pruning.
fn walk_cursor(
    cursor: &mut TreeCursor<'_>,
    source: &str,
    enclosing_callable: Option<usize>,
    scope_span: Span,
    hir: &mut hir::File,
) {
    let node = AstNode::new(cursor.node());
    let ks = kinds();
    let kind_id = node.kind_id();
    if ks.is_walk_leaf(kind_id) {
        return;
    }

    // Blocks and the implicit blocks of `if`, `for`, `switch` and each case clause scope the
    // variables declared in them (`for i := 0; ...` ends with the loop).
    let next_scope = if ks.is_scope(kind_id) {
        node.span()
    } else {
        scope_span
    };

    if kind_id == ks.call_expression {
        extract_call_expression(node, source, enclosing_callable, hir);
    } else if kind_id == ks.type_conversion_expression {
        extract_generic_conversion_call(node, source, enclosing_callable, hir);
    } else if kind_id == ks.short_var_declaration {
        extract_short_var_decl(node, source, enclosing_callable, next_scope, hir);
    } else if kind_id == ks.var_declaration {
        extract_var_decl(node, source, enclosing_callable, next_scope, hir);
    } else if kind_id == ks.const_declaration {
        extract_const_decl(node, source, enclosing_callable, next_scope, hir);
    } else if kind_id == ks.for_statement {
        extract_for_range_bindings(node, source, enclosing_callable, hir);
    } else if kind_id == ks.type_declaration {
        extract_type_decl(node, source, &mut hir.types);
    } else if kind_id == ks.func_literal {
        extract_func_literal_params(node, source, enclosing_callable, hir);
    } else if kind_id == ks.type_switch_statement {
        extract_type_switch_bindings(node, source, enclosing_callable, hir);
    } else if kind_id == ks.communication_case {
        extract_receive_case_bindings(node, source, enclosing_callable, hir);
    } else if kind_id == ks.assignment_statement {
        record_package_reassignments(node, source, enclosing_callable, next_scope, hir);
    } else {
        // Other expression or statement container.
    }

    if enclosing_callable.is_some() {
        extract_function_references(node, kind_id, source, enclosing_callable, hir);
    }

    for_each_named_child_cursor(cursor, |child_cursor| {
        walk_cursor(child_cursor, source, enclosing_callable, next_scope, hir);
    });
}

/// Extracts the function references in a package-level declaration `node` (`var Now =
/// realNow`, `RunE: runRoot`, `map[string]func(){"a": a}`), attributed to the file's
/// `module_init` callable at `init` ([`hir::Callable::is_initializer`]).
pub(crate) fn walk_function_references(
    node: AstNode<'_>,
    source: &str,
    init: usize,
    hir: &mut hir::File,
) {
    let kind_id = node.kind_id();
    if kinds().is_walk_leaf(kind_id) {
        return;
    }
    extract_function_references(node, kind_id, source, Some(init), hir);
    for_each_named_child(node, |child| {
        walk_function_references(child, source, init, hir);
    });
}

/// Extracts package-level or local `var` declarations into [`Binding`]s (and any calls in RHS).
pub(crate) fn extract_var_decl(
    node: AstNode<'_>,
    source: &str,
    enclosing_callable: Option<usize>,
    scope_span: Span,
    hir: &mut hir::File,
) {
    let ks = kinds();
    for_each_named_child(node, |child| {
        let kind_id = child.kind_id();
        if kind_id == ks.var_spec {
            extract_var_spec(child, source, enclosing_callable, scope_span, hir);
        } else if kind_id == ks.var_spec_list {
            for_each_named_child(child, |spec| {
                if spec.kind_id() == ks.var_spec {
                    extract_var_spec(spec, source, enclosing_callable, scope_span, hir);
                }
            });
        } else {
            // Comment or other child.
        }
    });
}

/// Extracts typed package-level or local constants into [`Binding`]s. A spec that states
/// neither type nor value repeats the previous spec's (`const ( A Kind = iota; B )` gives `B`
/// the type `Kind`). Untyped package-level constants of literal values get no binding; every
/// local constant does (of its default type), since it shadows like a variable.
pub(crate) fn extract_const_decl(
    node: AstNode<'_>,
    source: &str,
    enclosing_callable: Option<usize>,
    scope_span: Span,
    hir: &mut hir::File,
) {
    let ks = kinds();
    let fs = fields();
    let mut previous: (Option<AstNode<'_>>, Option<AstNode<'_>>) = (None, None);
    for_each_named_child(node, |spec| {
        if spec.kind_id() != ks.const_spec {
            return;
        }
        let stated = two_fields(spec, fs.type_, fs.value);
        if stated.0.is_some() || stated.1.is_some() {
            previous = stated;
        }
        let (ty_node, values) = previous;
        let spec_span = spec.span();
        let scope = if enclosing_callable.is_some() {
            scope_after(spec_span, scope_span)
        } else {
            scope_span
        };
        let mut position = 0_usize;
        for_each_named_child(spec, |name_node| {
            if name_node.kind_id() != ks.identifier {
                return;
            }
            let pos = position;
            position = position.saturating_add(1);
            let name = name_node.text(source);
            if name == "_" {
                return;
            }
            let const_source = ty_node.map_or_else(
                || {
                    let value = values.and_then(|list| list.named_child(pos));
                    if enclosing_callable.is_some() {
                        // A local constant shadows like a variable, typed or not.
                        Some(value.map_or_else(
                            || explicit_type("int"),
                            |expr| declared_local_source(expr, source, 0, &mut hir.types),
                        ))
                    } else {
                        const_value_source(values, pos, source, &mut hir.types)
                    }
                },
                |ty| {
                    Some(BindingSource::ExplicitType {
                        type_name: ty.text(source).to_owned(),
                    })
                },
            );
            if let Some(typed) = const_source {
                hir.bindings.push(Binding::new(
                    name.to_owned(),
                    typed,
                    enclosing_callable,
                    scope,
                    spec_span,
                ));
            }
        });
    });
}

/// Records the function and method values `node` passes, stores or returns without calling
/// them, as [`CallSite::function_reference`] sites:
///
/// - arguments (`time.AfterFunc(d, w.tick)`, `p.DefineFunc("Not", parseNot[E])`), except those
///   of the builtins `new` and `make`, which take types;
/// - composite literal elements (`Args: NoArgs`, `obs: cw.counters.Observe`), never keys;
/// - assignment and declaration values (`cb = alwaysRetry`, `get := c.Get`);
/// - returned values (`return defaultUsageFunc`).
///
/// The core keeps only edges to callables the value resolves to, so a value that turns out to
/// be a variable, a stored field or an external name adds nothing.
fn extract_function_references(
    node: AstNode<'_>,
    kind_id: u16,
    source: &str,
    enclosing_callable: Option<usize>,
    hir: &mut hir::File,
) {
    let ks = kinds();
    let fs = fields();
    let mut emit = |element: AstNode<'_>| {
        let elem_kind = element.kind_id();
        if elem_kind == ks.comment {
            return;
        }
        let value = if elem_kind == ks.literal_element {
            match element.named_child(0) {
                Some(inner) => inner,
                None => return,
            }
        } else {
            element
        };
        if let Some(site) = function_reference(value, source, enclosing_callable, &mut hir.types) {
            hir.calls.push(site);
        }
    };
    if kind_id == ks.call_expression {
        let (func_opt, args_opt) = two_fields(node, fs.function, fs.arguments);
        let builtin_of_types =
            func_opt.is_some_and(|func| matches!(func.text(source), "new" | "make"));
        if builtin_of_types {
            return;
        }
        if let Some(args) = args_opt {
            for_each_named_child(args, emit);
        }
    } else if kind_id == ks.literal_value {
        for_each_named_child(node, |elem| {
            let elem_kind = elem.kind_id();
            if elem_kind == ks.keyed_element {
                if let Some(val) = elem.child_by_field_id(fs.value) {
                    emit(val);
                }
            } else if elem_kind == ks.literal_element {
                emit(elem);
            } else {
                // Comment or other child.
            }
        });
    } else if kind_id == ks.assignment_statement {
        // A compound assignment (`hits += v.Hits`) computes a number, never a function value.
        let (op_opt, right_opt) = two_fields(node, fs.operator, fs.right);
        if op_opt.is_some_and(|op| op.text(source) != "=") {
            return;
        }
        if let Some(right) = right_opt {
            for_each_named_child(right, emit);
        }
    } else if kind_id == ks.short_var_declaration {
        if let Some(right) = node.child_by_field_id(fs.right) {
            for_each_named_child(right, emit);
        }
    } else if kind_id == ks.var_spec {
        if let Some(val) = node.child_by_field_id(fs.value) {
            for_each_named_child(val, emit);
        }
    } else if kind_id == ks.return_statement {
        if let Some(list) = node.named_child(0) {
            for_each_named_child(list, emit);
        }
    } else {
        // Other node kinds never pass function references.
    }
}

/// A [`CallSite::function_reference`] site for an expression that may name a function or
/// method value: a name (`NoArgs`), a selector (`w.tick`, `pkg.F`, or the method expression
/// `(*T).Close`) or an instantiation (`parseNot[E]`). Other expressions name no callable.
fn function_reference(
    node: AstNode<'_>,
    source: &str,
    enclosing_callable: Option<usize>,
    types: &mut Vec<hir::TypeDecl>,
) -> Option<CallSite> {
    let ks = kinds();
    let fs = fields();
    let kind_id = node.kind_id();
    let (qualifier, callee, type_args) = if kind_id == ks.identifier {
        let name = node.text(source);
        if matches!(name, "nil" | "true" | "false" | "iota" | "_") {
            return None;
        }
        (None, name.to_owned(), Vec::new())
    } else if kind_id == ks.selector_expression {
        let (operand_opt, field_opt) = two_fields(node, fs.operand, fs.field);
        let operand = operand_opt?;
        let field = field_opt?;
        (
            Some(
                receiver_text(operand, source, types)
                    .unwrap_or_else(|| operand.text(source).to_owned()),
            ),
            field.text(source).to_owned(),
            Vec::new(),
        )
    } else if kind_id == ks.index_expression {
        let operand = node.child_by_field_id(fs.operand)?;
        let op_kind = operand.kind_id();
        if op_kind != ks.identifier && op_kind != ks.selector_expression {
            return None;
        }
        let (qualifier, callee, type_args) = indexed_callee(node, source, types);
        (qualifier, callee?, type_args)
    } else if kind_id == ks.type_instantiation_expression {
        let (qualifier, callee, type_args) = extract_generic_callee(node, source);
        (qualifier, callee?, type_args)
    } else if kind_id == ks.parenthesized_expression {
        return function_reference(node.named_child(0)?, source, enclosing_callable, types);
    } else {
        return None;
    };
    Some(
        CallSite::new(
            callee,
            qualifier,
            type_args,
            enclosing_callable,
            node.span(),
        )
        .with_function_reference(true),
    )
}

/// Extracts a `call_expression`, including generic `type_instantiation_expression` callees and
/// call-result callees (`Maybe(mw, f)(h)`).
fn extract_call_expression(
    node: AstNode<'_>,
    source: &str,
    enclosing_callable: Option<usize>,
    hir: &mut hir::File,
) {
    let ks = kinds();
    let fs = fields();
    let (func_opt, type_args_opt, args_opt) =
        three_fields(node, fs.function, fs.type_arguments, fs.arguments);
    let Some(func_node) = func_opt else {
        return;
    };

    let func_kind = func_node.kind_id();
    let (qualifier, callee, mut type_args) = if func_kind == ks.identifier {
        (None, Some(func_node.text(source).to_owned()), Vec::new())
    } else if func_kind == ks.selector_expression {
        let (op_opt, field_opt) = two_fields(func_node, fs.operand, fs.field);
        (
            op_opt.map(|op| {
                receiver_text(op, source, &mut hir.types)
                    .unwrap_or_else(|| op.text(source).to_owned())
            }),
            field_opt.map(|field| field.text(source).to_owned()),
            Vec::new(),
        )
    } else if func_kind == ks.index_expression {
        indexed_callee(func_node, source, &mut hir.types)
    } else if func_kind == ks.type_instantiation_expression {
        extract_generic_callee(func_node, source)
    } else {
        // Call-result callee (`Maybe(mw, f)(h)` or `(Maybe(mw, f))(h)`): emit a synthetic
        // `CallReturn` slot covering `node` and an outer `CallSite` starting after `made_span`.
        let mut inner = func_node;
        while inner.kind_id() == ks.parenthesized_expression {
            let Some(child) = inner.named_child(0) else {
                break;
            };
            inner = child;
        }
        let inner_kind = inner.kind_id();
        let is_call_result = inner_kind == ks.call_expression
            || (inner_kind == ks.type_conversion_expression
                && inner
                    .child_by_field_id(fs.type_)
                    .is_some_and(|ty| ty.kind_id() == ks.generic_type));
        if is_call_result {
            let made_span = inner.span();
            let node_span = node.span();
            let outer_span = Span::new(
                made_span.end_line,
                node_span.end_line,
                made_span.end_byte,
                node_span.end_byte,
            );
            let slot = inner.text(source).to_owned();
            hir.bindings.push(Binding::new(
                slot.clone(),
                BindingSource::CallReturn {
                    expr: slot.clone(),
                    return_index: 0,
                },
                enclosing_callable,
                node_span,
                made_span,
            ));
            let (callback_args, arg_count, _) =
                collect_call_args(args_opt, source, false, &mut hir.types);
            let site = CallSite::new(slot, None, Vec::new(), enclosing_callable, outer_span)
                .with_callback_args(callback_args);
            hir.calls.push(match arg_count {
                Some(count) => site.with_arg_count(count),
                None => site,
            });
        }
        return;
    };
    // A multi-argument instantiation (`pkg.F[A, B]()`) hangs its arguments off the call.
    if let Some(args) = type_args_opt
        && type_args.is_empty()
    {
        for_each_named_child(args, |arg| type_args.push(arg.text(source).to_owned()));
    }

    if let Some(callee_name) = callee {
        // A gRPC registration (`pb.RegisterFooServer(s, impl)`, `s.RegisterService(&desc,
        // impl)`) proves `impl` serves the service: its arguments are kept as expressions
        // for the resolver to type.
        let registers = qualifier.is_some() && callee_name.starts_with("Register");
        let (callback_args, arg_count, registered) =
            collect_call_args(args_opt, source, registers, &mut hir.types);
        let site = CallSite::new(
            callee_name,
            qualifier,
            type_args,
            enclosing_callable,
            node.span(),
        )
        .with_callback_args(callback_args);
        let call = if registered.len() == 2 && registered.iter().any(Option::is_some) {
            site.with_arg_types(registered)
        } else {
            site
        };
        hir.calls.push(match arg_count {
            Some(count) => call.with_arg_count(count),
            None => call,
        });
    }
}

/// Collects callback argument identifiers, effective argument count, and (for registration
/// calls) expression-typed argument strings from a call's `arguments` node.
fn collect_call_args(
    args_opt: Option<AstNode<'_>>,
    source: &str,
    registers: bool,
    types: &mut Vec<hir::TypeDecl>,
) -> (Vec<String>, Option<u32>, Vec<Option<String>>) {
    let ks = kinds();
    let mut callback_args = Vec::new();
    let mut arg_count = None;
    let mut registered = Vec::new();
    if let Some(args_node) = args_opt {
        let mut non_comment_count = 0_usize;
        let mut has_spread = false;
        let mut first_is_call = false;
        for_each_named_child(args_node, |arg| {
            let arg_kind = arg.kind_id();
            if arg_kind == ks.comment {
                return;
            }
            if registers {
                registered.push(registered_arg_text(arg, source, types));
            }
            if non_comment_count == 0 && arg_kind == ks.call_expression {
                first_is_call = true;
            }
            if arg_kind == ks.variadic_argument {
                has_spread = true;
            } else if arg_kind == ks.identifier {
                callback_args.push(arg.text(source).to_owned());
            } else {
                // Other argument expression.
            }
            non_comment_count = non_comment_count.saturating_add(1);
        });
        let sole_call = non_comment_count == 1 && first_is_call;
        if !has_spread && !sole_call {
            arg_count = u32::try_from(non_comment_count).ok();
        }
    }
    (callback_args, arg_count, registered)
}

/// An argument of a registration call as the expression the resolver types
/// (`#expr:<chain>`): `&x` as `x`, a composite literal or `new(T)` as a conversion
/// ([`receiver_text`]). `None` for an argument that is no value chain (a function literal).
fn registered_arg_text(
    arg: AstNode<'_>,
    source: &str,
    types: &mut Vec<hir::TypeDecl>,
) -> Option<String> {
    let ks = kinds();
    let fs = fields();
    let mut value = arg;
    if value.kind_id() == ks.unary_expression {
        let (op_opt, operand_opt) = two_fields(value, fs.operator, fs.operand);
        if op_opt?.text(source) != "&" {
            return None;
        }
        value = operand_opt?;
    }
    let kind_id = value.kind_id();
    if kind_id == ks.func_literal || kind_id == ks.variadic_argument {
        return None;
    }
    let text = receiver_text(value, source, types).unwrap_or_else(|| value.text(source).to_owned());
    Some(format!("#expr:{text}"))
}

/// Splits an indexed callee (`F[T]()`, `pkg.F[T]()`) into `(qualifier, callee, type_args)`.
///
/// The parser cannot tell a one-argument generic instantiation from an index, so the index is
/// passed as a type argument: a callee that resolves to a function is generic (a package
/// cannot declare a variable and a function of one name, and methods take no type parameters),
/// and one that does not resolve stays unresolved either way.
fn indexed_callee(
    node: AstNode<'_>,
    source: &str,
    types: &mut Vec<hir::TypeDecl>,
) -> (Option<String>, Option<String>, Vec<String>) {
    let ks = kinds();
    let fs = fields();
    let (operand_opt, index_opt) = two_fields(node, fs.operand, fs.index);
    let Some(operand) = operand_opt else {
        return (None, None, Vec::new());
    };
    let type_args = index_opt.map_or_default(|index| vec![index.text(source).to_owned()]);
    let op_kind = operand.kind_id();
    if op_kind == ks.selector_expression {
        let (op_opt, field_opt) = two_fields(operand, fs.operand, fs.field);
        (
            op_opt.map(|op| {
                receiver_text(op, source, types).unwrap_or_else(|| op.text(source).to_owned())
            }),
            field_opt.map(|field| field.text(source).to_owned()),
            type_args,
        )
    } else if op_kind == ks.identifier {
        (None, Some(operand.text(source).to_owned()), type_args)
    } else {
        (None, Some(operand.text(source).to_owned()), Vec::new())
    }
}

/// Rewrites a method-call receiver the core cannot type from its spelling, or returns `None`
/// when the receiver needs no rewrite.
///
/// A composite literal becomes a conversion (`T{}` -> `(T)(_)`, `&T{}` -> `(*T)(_)`), as does
/// an allocation (`new(T)` -> `(*T)(_)`), anonymous structs are synthesized into `__anon_<byte>`
/// types, redundant parentheses are dropped, and a parenthesized dereference (`(*c)[i]`,
/// `(*sv.validator.Load()).M()`) loses the `*`, since indexing and selecting see through pointers.
pub(crate) fn receiver_text(
    node: AstNode<'_>,
    source: &str,
    types: &mut Vec<hir::TypeDecl>,
) -> Option<String> {
    let ks = kinds();
    let fs = fields();
    let kind_id = node.kind_id();
    if kind_id == ks.composite_literal {
        let ty = node.child_by_field_id(fs.type_)?;
        let ty_name =
            anon_struct_type_text(ty, source, types).unwrap_or_else(|| ty.text(source).to_owned());
        Some(format!("({ty_name})(_)"))
    } else if kind_id == ks.call_expression {
        // The builtin `new(T)` allocates a `*T`, like `&T{}`.
        let (func_opt, args_opt) = two_fields(node, fs.function, fs.arguments);
        let func = func_opt?;
        let args = args_opt?;
        if func.kind_id() != ks.identifier || func.text(source) != "new" {
            return None;
        }
        let mut sole = None;
        let mut count = 0_usize;
        for_each_named_child(args, |arg| {
            if arg.kind_id() != ks.comment {
                if count == 0 {
                    sole = Some(arg);
                }
                count = count.saturating_add(1);
            }
        });
        if count == 1
            && let Some(ty) = sole
        {
            let ty_name = anon_struct_type_text(ty, source, types)
                .unwrap_or_else(|| ty.text(source).to_owned());
            Some(format!("(*{ty_name})(_)"))
        } else {
            None
        }
    } else if kind_id == ks.unary_expression {
        let (op_opt, operand_opt) = two_fields(node, fs.operator, fs.operand);
        let operand = operand_opt?;
        let op = op_opt?.text(source);
        let op_kind = operand.kind_id();
        if op == "&" && op_kind == ks.composite_literal {
            let ty = operand.child_by_field_id(fs.type_)?;
            let ty_name = anon_struct_type_text(ty, source, types)
                .unwrap_or_else(|| ty.text(source).to_owned());
            Some(format!("(*{ty_name})(_)"))
        } else if op == "&"
            && (op_kind == ks.identifier
                || op_kind == ks.selector_expression
                || op_kind == ks.index_expression)
        {
            // Taking the address of an addressable operand (`(&i.data).M()`) selects from
            // the same method set as the operand itself: Go calls pointer methods on
            // addressable values, and `&p` of a pointer `p` has no methods at all.
            Some(
                receiver_text(operand, source, types)
                    .unwrap_or_else(|| operand.text(source).to_owned()),
            )
        } else if op == "*" {
            // A dereferenced receiver (`(*c)[i]`, `(*sv.validator.Load()).M()`) drops the
            // `*`, since indexing and selecting see through pointers.
            Some(
                receiver_text(operand, source, types)
                    .unwrap_or_else(|| operand.text(source).to_owned()),
            )
        } else {
            None
        }
    } else if kind_id == ks.parenthesized_expression {
        let inner = node.named_child(0)?;
        let inner_kind = inner.kind_id();
        if inner_kind == ks.identifier
            || inner_kind == ks.selector_expression
            || inner_kind == ks.index_expression
            || inner_kind == ks.call_expression
        {
            Some(
                receiver_text(inner, source, types)
                    .unwrap_or_else(|| inner.text(source).to_owned()),
            )
        } else if inner_kind == ks.composite_literal
            || inner_kind == ks.unary_expression
            || inner_kind == ks.parenthesized_expression
        {
            receiver_text(inner, source, types)
        } else {
            None
        }
    } else if kind_id == ks.selector_expression {
        let (operand_opt, field_opt) = two_fields(node, fs.operand, fs.field);
        let base = receiver_text(operand_opt?, source, types)?;
        Some(format!("{base}.{}", field_opt?.text(source)))
    } else if kind_id == ks.index_expression {
        let (operand_opt, index_opt) = two_fields(node, fs.operand, fs.index);
        let base = receiver_text(operand_opt?, source, types)?;
        Some(format!("{base}[{}]", index_opt?.text(source)))
    } else {
        None
    }
}

/// Handles `tree-sitter-go`'s quirk where 1-argument generic calls (`NewSet[Foo](nil)`)
/// are parsed as `type_conversion_expression` with a `generic_type` target.
fn extract_generic_conversion_call(
    node: AstNode<'_>,
    source: &str,
    enclosing_callable: Option<usize>,
    hir: &mut hir::File,
) {
    let ks = kinds();
    let fs = fields();
    let (type_opt, args_opt) = two_fields(node, fs.type_, fs.arguments);
    let Some(type_node) = type_opt else {
        return;
    };
    if type_node.kind_id() != ks.generic_type {
        return;
    }

    let (qualifier, callee, type_args) = extract_generic_callee(type_node, source);
    if let Some(callee_name) = callee {
        let mut callback_args = Vec::new();
        if let Some(args_node) = args_opt {
            for_each_named_child(args_node, |arg| {
                if arg.kind_id() == ks.identifier {
                    callback_args.push(arg.text(source).to_owned());
                }
            });
        }
        hir.calls.push(
            CallSite::new(
                callee_name,
                qualifier,
                type_args,
                enclosing_callable,
                node.span(),
            )
            .with_callback_args(callback_args),
        );
    }
}

/// Splits a `type_instantiation_expression` or `generic_type` (e.g. `pkg.NewSet[int, string]`)
/// into `(qualifier, callee, type_args)`.
fn extract_generic_callee(
    node: AstNode<'_>,
    source: &str,
) -> (Option<String>, Option<String>, Vec<String>) {
    let ks = kinds();
    let fs = fields();
    let target = node.child_by_field_id(fs.type_);
    let (qualifier, callee) = target.map_or((None, None), |target_node| {
        let target_kind = target_node.kind_id();
        if target_kind == ks.identifier || target_kind == ks.type_identifier {
            (None, Some(target_node.text(source).to_owned()))
        } else if target_kind == ks.selector_expression {
            let (op_opt, field_opt) = two_fields(target_node, fs.operand, fs.field);
            (
                op_opt.map(|op| op.text(source).to_owned()),
                field_opt.map(|field| field.text(source).to_owned()),
            )
        } else if target_kind == ks.qualified_type {
            let (pkg_opt, name_opt) = two_fields(target_node, fs.package, fs.name);
            (
                pkg_opt.map(|pkg| pkg.text(source).to_owned()),
                name_opt.map(|name| name.text(source).to_owned()),
            )
        } else {
            (None, None)
        }
    });

    let mut type_args = Vec::new();
    for_each_named_child(node, |child| {
        if child.kind_id() == ks.type_arguments {
            for_each_named_child(child, |arg| {
                type_args.push(arg.text(source).to_owned());
            });
        }
    });

    (qualifier, callee, type_args)
}

/// Binds the variables a `select` case declares from a receive (`case v, ok := <-ch:`), scoped
/// to that case.
fn extract_receive_case_bindings(
    node: AstNode<'_>,
    source: &str,
    enclosing_callable: Option<usize>,
    hir: &mut hir::File,
) {
    let ks = kinds();
    let fs = fields();
    let Some(receive) = node
        .child_by_field_id(fs.communication)
        .filter(|comm| comm.kind_id() == ks.receive_statement)
    else {
        return;
    };
    let (Some(left), Some(right)) = two_fields(receive, fs.left, fs.right) else {
        return;
    };
    let between = source.get(left.end_byte()..right.start_byte());
    let is_declaration = between.is_some_and(|text| text.contains(":="));
    if !is_declaration {
        return;
    }
    let scope = scope_after(receive.span(), node.span());
    let left_span = left.span();
    for (idx, name) in collect_lhs_identifiers(left, source)
        .into_iter()
        .enumerate()
    {
        if name == "_" {
            continue;
        }
        let return_index = u32::try_from(idx).unwrap_or(u32::MAX);
        let source_val = declared_local_source(right, source, return_index, &mut hir.types);
        hir.bindings.push(Binding::new(
            name.to_owned(),
            source_val,
            enclosing_callable,
            scope,
            left_span,
        ));
    }
}

/// Records package-level variable reassignments inside functions or literals:
/// - unqualified `Hook = rhs` (when no local or parameter shadows `Hook`), emitting `{set}Hook`
///   plus legacy `Hook` when `rhs` is not a `func_literal`;
/// - package-qualified `pkg.Hook = rhs` (when `pkg` is an unshadowed import), emitting both
///   `{set}Hook` and `{set-in}Hook`.
///
/// Local variable reassignments are handled separately by [`crate::flow`].
fn record_package_reassignments(
    node: AstNode<'_>,
    source: &str,
    enclosing_callable: Option<usize>,
    block_span: Span,
    hir: &mut hir::File,
) {
    let ks = kinds();
    let fs = fields();
    let (op_opt, left_opt, right_opt) = three_fields(node, fs.operator, fs.left, fs.right);
    let (Some(left), Some(right)) = (left_opt, right_opt) else {
        return;
    };
    if op_opt.is_some_and(|op| op.text(source) != "=")
        || left.named_child_count() != right.named_child_count()
    {
        return;
    }
    let mut targets: Vec<AstNode<'_>> = Vec::new();
    for_each_named_child(left, |target| targets.push(target));
    let mut values: Vec<AstNode<'_>> = Vec::new();
    for_each_named_child(right, |value| values.push(value));
    let at = node.span();

    for (target, value) in targets.into_iter().zip(values) {
        let value_kind = value.kind_id();
        if !(value_kind == ks.identifier
            || value_kind == ks.selector_expression
            || value_kind == ks.func_literal)
        {
            continue;
        }
        record_one_package_reassignment(
            target,
            value,
            enclosing_callable,
            block_span,
            at,
            source,
            hir,
        );
    }
}

/// Emits `{set}<Var>` / `{set-in}<Var>` (and legacy unqualified reassignment binding) for a
/// single `(target, value)` pair when `target` is an unshadowed package variable or
/// `pkg.Var`.
fn record_one_package_reassignment(
    target: AstNode<'_>,
    value: AstNode<'_>,
    enclosing_callable: Option<usize>,
    block_span: Span,
    at: Span,
    source: &str,
    hir: &mut hir::File,
) {
    let ks = kinds();
    let fs = fields();
    let value_kind = value.kind_id();
    let has_local = |bindings: &[Binding], name: &str| -> bool {
        bindings.iter().any(|binding| {
            binding.name == name
                && binding.enclosing_callable == enclosing_callable
                && binding.scope_span.start_byte <= at.start_byte
                && at.end_byte <= binding.scope_span.end_byte
                && (enclosing_callable.is_some()
                    || binding.scope_span.end_byte <= block_span.end_byte)
        })
    };

    let target_kind = target.kind_id();
    if target_kind == ks.identifier {
        let name = target.text(source);
        if name == "_" || has_local(&hir.bindings, name) {
            return;
        }
        if let Some(set_source) =
            package_reassign_source(value, source, &has_local, &hir.bindings, &mut hir.types)
        {
            let mut set_binding = Binding::new(
                format!("{}{name}", hir::GO_PKG_VAR_SET_PREFIX),
                set_source,
                None,
                at,
                at,
            );
            set_binding.possible = Some(PossibleReason::ReassignableBinding);
            hir.bindings.push(set_binding);
        }
        if value_kind != ks.func_literal
            && let Some(legacy_source) = classify_expr(value, source, 0, &mut hir.types)
        {
            let mut binding = Binding::new(name.to_owned(), legacy_source, None, at, at);
            binding.possible = Some(PossibleReason::ReassignableBinding);
            hir.bindings.push(binding);
        }
    } else if target_kind == ks.selector_expression {
        let (Some(op), Some(field)) = two_fields(target, fs.operand, fs.field) else {
            return;
        };
        if op.kind_id() != ks.identifier {
            return;
        }
        let pkg = op.text(source);
        if has_local(&hir.bindings, pkg) || !has_package_import(&hir.imports, pkg) {
            return;
        }
        let var_name = field.text(source);
        if var_name == "_" {
            return;
        }
        let Some(set_source) =
            package_reassign_source(value, source, &has_local, &hir.bindings, &mut hir.types)
        else {
            return;
        };
        let mut set_binding = Binding::new(
            format!("{}{var_name}", hir::GO_PKG_VAR_SET_PREFIX),
            set_source,
            None,
            at,
            at,
        );
        set_binding.possible = Some(PossibleReason::ReassignableBinding);
        hir.bindings.push(set_binding);

        let mut in_binding = Binding::new(
            format!("{}{var_name}", hir::GO_PKG_VAR_SET_IN_PREFIX),
            BindingSource::Alias {
                target: pkg.to_owned(),
            },
            None,
            at,
            at,
        );
        in_binding.possible = Some(PossibleReason::ReassignableBinding);
        hir.bindings.push(in_binding);
    } else {
        // Index or dereference target.
    }
}

/// Classifies the RHS of a package-variable assignment for `{set}<Var>`.
fn package_reassign_source(
    value: AstNode<'_>,
    source: &str,
    has_local: &dyn Fn(&[Binding], &str) -> bool,
    bindings: &[Binding],
    types: &mut Vec<hir::TypeDecl>,
) -> Option<BindingSource> {
    let ks = kinds();
    let value_kind = value.kind_id();
    if value_kind == ks.func_literal {
        return Some(BindingSource::FunctionValue {
            target: "<closure>".to_owned(),
        });
    }
    if value_kind == ks.identifier {
        let rhs_name = value.text(source);
        if matches!(rhs_name, "nil" | "true" | "false" | "iota" | "_") {
            return None;
        }
        if has_local(bindings, rhs_name) {
            return Some(BindingSource::FunctionValue {
                target: "<closure>".to_owned(),
            });
        }
        return Some(BindingSource::FunctionValue {
            target: rhs_name.to_owned(),
        });
    }
    classify_expr(value, source, 0, types)
}

/// Returns `true` if `imports` brings a package into scope under the local name `pkg`.
fn has_package_import(imports: &[hir::Import], pkg: &str) -> bool {
    imports.iter().any(|import| {
        if import.is_glob {
            return false;
        }
        match import.alias.as_deref() {
            Some("_") => false,
            Some(alias) => alias == pkg,
            None => import.path.rsplit('/').next() == Some(pkg),
        }
    })
}

/// The hidden name [`bind_closure_signature`] binds a closure-valued local's signature under:
/// no Go identifier starts with `{`.
fn closure_signature_name(local: &str) -> String {
    format!("{{sig}}{local}")
}

/// Records the function type of the literal a local is bound to (`serve := func(t *T)
/// http.Header { ... }`), under [`closure_signature_name`] beside the local's own
/// [`BindingSource::FunctionValue`] binding, so a call of the local (`h := serve(t)`) has
/// the literal's declared result ([`called_result`]).
fn bind_closure_signature(
    name: &str,
    expr: AstNode<'_>,
    source: &str,
    enclosing_callable: Option<usize>,
    (scope, span): (Span, Span),
    hir: &mut hir::File,
) {
    let fs = fields();
    if enclosing_callable.is_none() || expr.kind_id() != kinds().func_literal {
        return;
    }
    let (Some(result), Some(body)) = two_fields(expr, fs.result, fs.body) else {
        return;
    };
    let Some(signature) = source.get(expr.start_byte()..body.start_byte()) else {
        return;
    };
    if result.end_byte() > body.start_byte() {
        return;
    }
    hir.bindings.push(Binding::new(
        closure_signature_name(name),
        explicit_type(&unnamed_func_types(signature.trim())),
        enclosing_callable,
        scope,
        span,
    ));
}

/// Extracts bindings from a `short_var_declaration` (`a, b := expr`).
fn extract_short_var_decl(
    node: AstNode<'_>,
    source: &str,
    enclosing_callable: Option<usize>,
    scope_span: Span,
    hir: &mut hir::File,
) {
    let fs = fields();
    let (Some(left), Some(right)) = two_fields(node, fs.left, fs.right) else {
        return;
    };

    let lhs_names = collect_lhs_identifiers(left, source);
    let rhs_count = right.named_child_count();
    let single_rhs = (rhs_count == 1).then(|| right.named_child(0)).flatten();
    let mut many_rhs: Vec<AstNode<'_>> = Vec::new();
    if rhs_count > 1 {
        many_rhs.reserve(rhs_count);
        for_each_named_child(right, |child| many_rhs.push(child));
    }
    let node_span = node.span();
    let var_scope = scope_after(node_span, scope_span);

    for (idx, name) in lhs_names.into_iter().enumerate() {
        if name == "_" {
            continue;
        }
        let rhs_node = if rhs_count == 1 {
            single_rhs
        } else {
            many_rhs.get(idx).copied()
        };
        let return_index = if rhs_count == 1 {
            u32::try_from(idx).unwrap_or(0)
        } else {
            0
        };
        if let Some(expr) = rhs_node {
            extract_function_table_entries(
                name,
                expr,
                source,
                enclosing_callable,
                var_scope,
                node_span,
                hir,
            );
            bind_closure_signature(
                name,
                expr,
                source,
                enclosing_callable,
                (var_scope, node_span),
                hir,
            );
            let binding_source = stdlib_func_result(expr, source, return_index).map_or_else(
                || declared_local_source(expr, source, return_index, &mut hir.types),
                explicit_type,
            );
            hir.bindings.push(Binding::new(
                name.to_owned(),
                binding_source,
                enclosing_callable,
                var_scope,
                node_span,
            ));
        }
    }
}

/// Returns the function type of a function-valued result of a standard-library call, e.g.
/// the `context.CancelFunc` in `ctx, cancel := context.WithTimeout(...)`, so that the later
/// `cancel()` is recognized as a call through a local function value.
fn stdlib_func_result(expr: AstNode<'_>, source: &str, return_index: u32) -> Option<&'static str> {
    if expr.kind_id() != kinds().call_expression || return_index != 1 {
        return None;
    }
    let func_node = expr.child_by_field_id(fields().function)?;
    match func_node.text(source) {
        "context.WithCancel"
        | "context.WithTimeout"
        | "context.WithDeadline"
        | "context.WithTimeoutCause"
        | "context.WithDeadlineCause"
        | "signal.NotifyContext" => Some("func()"),
        "context.WithCancelCause" => Some("func(error)"),
        _ => None,
    }
}

/// Narrows a local variable's scope to start where its declaration ends.
///
/// Go scopes a local variable from the end of its `ShortVarDecl`/`VarSpec` to the end of the
/// innermost block, so in `digest, err := fn.NewDigest(x)` the `digest` on the left does not
/// shadow the `digest` package for calls inside the declaration itself.
const fn scope_after(decl: Span, scope: Span) -> Span {
    if decl.end_byte >= scope.end_byte || decl.start_byte < scope.start_byte {
        return scope;
    }
    Span::new(decl.end_line, scope.end_line, decl.end_byte, scope.end_byte)
}

/// Extracts bindings from a single `var_spec` (`var x T = val`).
fn extract_var_spec(
    spec: AstNode<'_>,
    source: &str,
    enclosing_callable: Option<usize>,
    scope_span: Span,
    hir: &mut hir::File,
) {
    let ks = kinds();
    let fs = fields();
    let mut names = Vec::new();
    for_each_named_child(spec, |child| {
        if child.kind_id() == ks.identifier {
            names.push(child.text(source));
        }
    });

    let spec_span = spec.span();
    let var_scope = if enclosing_callable.is_some() {
        scope_after(spec_span, scope_span)
    } else {
        scope_span
    };
    let (ty_opt, value_list) = two_fields(spec, fs.type_, fs.value);
    let explicit_type = ty_opt.map(|ty_node| {
        anon_struct_type_text(ty_node, source, &mut hir.types)
            .unwrap_or_else(|| ty_node.text(source).to_owned())
    });
    let values_count = value_list.map_or(0, AstNode::named_child_count);
    let single_val = value_list
        .filter(|_| values_count == 1)
        .and_then(|values| values.named_child(0));
    let mut many_vals: Vec<AstNode<'_>> = Vec::new();
    if values_count > 1
        && let Some(values) = value_list
    {
        many_vals.reserve(values_count);
        for_each_named_child(values, |child| many_vals.push(child));
    }

    for (idx, name) in names.into_iter().enumerate() {
        if name == "_" {
            continue;
        }
        if let Some(type_name) = explicit_type.as_ref() {
            hir.bindings.push(Binding::new(
                name.to_owned(),
                BindingSource::ExplicitType {
                    type_name: type_name.clone(),
                },
                enclosing_callable,
                var_scope,
                spec_span,
            ));
            continue;
        }

        if value_list.is_some() {
            let rhs_node = if values_count == 1 {
                single_val
            } else {
                many_vals.get(idx).copied()
            };
            let return_index = if values_count == 1 {
                u32::try_from(idx).unwrap_or(0)
            } else {
                0
            };
            if let Some(expr) = rhs_node {
                extract_function_table_entries(
                    name,
                    expr,
                    source,
                    enclosing_callable,
                    var_scope,
                    spec_span,
                    hir,
                );
                bind_closure_signature(
                    name,
                    expr,
                    source,
                    enclosing_callable,
                    (var_scope, spec_span),
                    hir,
                );
                // A local always shadows; a package-level value is only bound when typed.
                let bound = if enclosing_callable.is_some() {
                    Some(declared_local_source(
                        expr,
                        source,
                        return_index,
                        &mut hir.types,
                    ))
                } else {
                    classify_expr(expr, source, return_index, &mut hir.types)
                };
                if let Some(binding_source) = bound {
                    hir.bindings.push(Binding::new(
                        name.to_owned(),
                        binding_source,
                        enclosing_callable,
                        var_scope,
                        spec_span,
                    ));
                }
            }
        }
    }
}

/// Extracts function-table entries from map/slice literals like
/// `map[string]func(){ "a": handleA }`.
fn extract_function_table_entries(
    table_name: &str,
    expr: AstNode<'_>,
    source: &str,
    enclosing_callable: Option<usize>,
    scope_span: Span,
    decl_span: Span,
    hir: &mut hir::File,
) {
    let ks = kinds();
    let fs = fields();
    if expr.kind_id() != ks.composite_literal {
        return;
    }
    let (Some(lit_type), Some(body)) = two_fields(expr, fs.type_, fs.body) else {
        return;
    };
    if !lit_type.text(source).contains("func(") {
        return;
    }

    for_each_named_child(body, |elem| {
        let value_node = if elem.kind_id() == ks.keyed_element {
            elem.named_child(1)
        } else {
            Some(elem)
        };
        let Some(val) = value_node else {
            return;
        };
        let inner = if val.kind_id() == ks.literal_element {
            val.named_child(0).unwrap_or(val)
        } else {
            val
        };
        let inner_kind = inner.kind_id();
        if inner_kind == ks.identifier || inner_kind == ks.selector_expression {
            hir.bindings.push(Binding::new(
                table_name.to_owned(),
                BindingSource::FunctionValue {
                    target: inner.text(source).to_owned(),
                },
                enclosing_callable,
                scope_span,
                decl_span,
            ));
        }
    });
}

/// Extracts `CollectionElem` binding from `for _, item := range items { ... }`.
fn extract_for_range_bindings(
    for_node: AstNode<'_>,
    source: &str,
    enclosing_callable: Option<usize>,
    hir: &mut hir::File,
) {
    let ks = kinds();
    let fs = fields();
    let Some(body) = for_node.child_by_field_id(fs.body) else {
        return;
    };
    let mut range_clause = None;
    for_each_named_child(for_node, |child| {
        if range_clause.is_none() && child.kind_id() == ks.range_clause {
            range_clause = Some(child);
        }
    });
    let Some(range) = range_clause else {
        return;
    };
    let (Some(left), Some(right)) = two_fields(range, fs.left, fs.right) else {
        return;
    };

    // A lone range variable is the element of a channel or an iterator function, but the
    // index of a slice, array or string and the key of a map: [`map_range_keys`] retracts it
    // unless the collection is a call or this file shows it is a channel. The key variable
    // binds the collection's key (a map's key type, an iterator's first value; an index has
    // none), so it shadows same-named types and functions.
    let lhs_names = collect_lhs_identifiers(left, source);
    let body_span = body.span();
    let range_span = range.span();
    if let Some((kind, slice_expr)) = slices_range_iter(hir, right, source) {
        bind_slices_range(
            kind,
            slice_expr,
            &lhs_names,
            enclosing_callable,
            (body_span, range_span),
            hir,
        );
        return;
    }

    let elem_name = match lhs_names.len() {
        1 => lhs_names.first().copied(),
        2 => lhs_names.get(1).copied(),
        _ => None,
    };
    for &name in &lhs_names {
        if name != "_" && Some(name) != elem_name {
            hir.bindings.push(Binding::new(
                name.to_owned(),
                BindingSource::CollectionKey {
                    collection: right.text(source).to_owned(),
                },
                enclosing_callable,
                body_span,
                range_span,
            ));
        }
    }

    if let Some(name) = elem_name
        && name != "_"
    {
        hir.bindings.push(Binding::new(
            name.to_owned(),
            BindingSource::CollectionElem {
                collection: right.text(source).to_owned(),
            },
            enclosing_callable,
            body_span,
            range_span,
        ));
    }
}

/// Extracts narrowed `ExplicitType` bindings from `switch x := v.(type) { case *Server: ... }`.
fn extract_type_switch_bindings(
    switch_node: AstNode<'_>,
    source: &str,
    enclosing_callable: Option<usize>,
    hir: &mut hir::File,
) {
    let ks = kinds();
    let fs = fields();
    let Some(alias_list) = switch_node.child_by_field_id(fs.alias) else {
        return;
    };
    let Some(alias_node) = alias_list.named_child(0) else {
        return;
    };
    let alias_name = alias_node.text(source);
    if alias_name == "_" {
        return;
    }

    // The asserted operand (`v` of `v.(type)`): the alias has its type where no single type
    // narrows it.
    let operand = switch_node.child_by_field_id(fs.value);
    for_each_named_child(switch_node, |case_node| {
        let case_kind = case_node.kind_id();
        if case_kind != ks.type_case && case_kind != ks.default_case {
            return;
        }
        let case_type = case_node.child_by_field_id(fs.type_);
        // In `case A, B:`, `case nil:` and `default:` the alias keeps the switch operand's
        // (interface) type, so binding it to a listed type would resolve its method calls to
        // the wrong receiver. It is still declared there, so it shadows.
        let single_type = case_type.filter(|ty| {
            ty.text(source) != "nil"
                && !source
                    .get(ty.end_byte()..)
                    .is_some_and(|rest| rest.trim_start().starts_with(','))
        });
        let (binding_source, span) = match (single_type, operand) {
            (Some(ty), _) => (explicit_type(ty.text(source)), ty.span()),
            (None, Some(value)) => (
                declared_local_source(value, source, 0, &mut hir.types),
                case_type.map_or_else(|| case_node.span(), AstNode::span),
            ),
            (None, None) => return,
        };
        hir.bindings.push(Binding::new(
            alias_name.to_owned(),
            binding_source,
            enclosing_callable,
            case_node.span(),
            span,
        ));
    });
}

/// Collects identifier names from an `expression_list` on the left-hand side of `:=` or `range`.
fn collect_lhs_identifiers<'src>(expr_list: AstNode<'_>, source: &'src str) -> Vec<&'src str> {
    let mut names = Vec::with_capacity(expr_list.named_child_count());
    for_each_named_child(expr_list, |child| names.push(child.text(source)));
    names
}

/// Classifies the right-hand side expression of a binding into a [`BindingSource`].
pub(crate) fn classify_expr(
    expr: AstNode<'_>,
    source: &str,
    return_index: u32,
    types: &mut Vec<hir::TypeDecl>,
) -> Option<BindingSource> {
    let ks = kinds();
    let fs = fields();
    let kind_id = expr.kind_id();
    let comma_ok = return_index == 1
        && (kind_id == ks.index_expression
            || kind_id == ks.type_assertion_expression
            || kind_id == ks.unary_expression);
    if comma_ok {
        // The second variable of `v, ok := m[k]`, `v, ok := x.(T)` and `v, ok := <-ch`.
        return Some(explicit_type("bool"));
    }
    if let Some(type_name) = untyped_default_type(expr, source) {
        return Some(explicit_type(type_name));
    }
    if kind_id == ks.composite_literal {
        expr.child_by_field_id(fs.type_).map(|ty_node| {
            let type_name = anon_struct_type_text(ty_node, source, types)
                .unwrap_or_else(|| ty_node.text(source).to_owned());
            BindingSource::ExplicitType { type_name }
        })
    } else if kind_id == ks.unary_expression {
        let (op_opt, operand_opt) = two_fields(expr, fs.operator, fs.operand);
        let op = operand_opt?;
        let operator = op_opt.map_or("", |operator| operator.text(source));
        if operator == "<-" {
            // `v := <-ch` is the channel's element; `v, ok := <-ch` adds a bool.
            return Some(BindingSource::CollectionElem {
                collection: op.text(source).to_owned(),
            });
        }
        if operator == "!" {
            return Some(explicit_type("bool"));
        }
        classify_expr(op, source, return_index, types)
    } else if kind_id == ks.call_expression {
        Some(classify_call_expr(expr, source, return_index, types))
    } else if kind_id == ks.type_conversion_expression {
        expr.child_by_field_id(fs.type_).map(|ty_node| {
            if ty_node.kind_id() == ks.generic_type {
                BindingSource::CallReturn {
                    expr: expr.text(source).to_owned(),
                    return_index,
                }
            } else {
                let type_name = anon_struct_type_text(ty_node, source, types)
                    .unwrap_or_else(|| ty_node.text(source).to_owned());
                BindingSource::ExplicitType { type_name }
            }
        })
    } else if kind_id == ks.type_assertion_expression {
        expr.child_by_field_id(fs.type_).map(|ty_node| {
            let type_name = anon_struct_type_text(ty_node, source, types)
                .unwrap_or_else(|| ty_node.text(source).to_owned());
            BindingSource::ExplicitType { type_name }
        })
    } else if kind_id == ks.selector_expression {
        let (op_opt, field_opt) = two_fields(expr, fs.operand, fs.field);
        let expr_text = match (op_opt, field_opt) {
            (Some(op), Some(field)) => receiver_text(op, source, types).map_or_else(
                || expr.text(source).to_owned(),
                |recv| format!("{recv}.{}", field.text(source)),
            ),
            _ => expr.text(source).to_owned(),
        };
        Some(BindingSource::FieldAccess { expr: expr_text })
    } else if kind_id == ks.index_expression {
        expr.child_by_field_id(fs.operand)
            .map(|op| BindingSource::CollectionElem {
                collection: op.text(source).to_owned(),
            })
    } else if kind_id == ks.slice_expression {
        // Slicing keeps the operand's type (a named slice stays named, a string a string);
        // an array becomes a slice of its element, which selects the same methods.
        classify_expr(expr.child_by_field_id(fs.operand)?, source, 0, types)
    } else if kind_id == ks.binary_expression {
        classify_binary_expr(expr, source, types)
    } else if kind_id == ks.parenthesized_expression {
        classify_expr(expr.named_child(0)?, source, return_index, types)
    } else if kind_id == ks.func_literal {
        Some(BindingSource::FunctionValue {
            target: "<closure>".to_owned(),
        })
    } else if kind_id == ks.identifier {
        Some(BindingSource::Alias {
            target: expr.text(source).to_owned(),
        })
    } else {
        None
    }
}

/// The type of a binary expression: `bool` for comparisons and logical operators; otherwise
/// the left operand's, since Go gives both operands of an arithmetic operator one type and a
/// shift the type of its left operand. A literal left operand is untyped and takes the right
/// operand's type, except in a shift, where the result stays untyped.
fn classify_binary_expr(
    expr: AstNode<'_>,
    source: &str,
    types: &mut Vec<hir::TypeDecl>,
) -> Option<BindingSource> {
    let fs = fields();
    let (op_opt, left_opt, right_opt) = three_fields(expr, fs.operator, fs.left, fs.right);
    let operator = op_opt?.text(source);
    if matches!(
        operator,
        "==" | "!=" | "<" | "<=" | ">" | ">=" | "&&" | "||"
    ) {
        return Some(BindingSource::ExplicitType {
            type_name: "bool".to_owned(),
        });
    }
    let left = left_opt?;
    if !is_untyped_literal(left, source) {
        return classify_expr(left, source, 0, types);
    }
    if matches!(operator, "<<" | ">>") {
        // `1 << n` with a variable `n` takes the type the constant would alone (`int`).
        return untyped_default_type(left, source).map(explicit_type);
    }
    let right = right_opt?;
    (!is_untyped_literal(right, source))
        .then(|| classify_expr(right, source, 0, types))
        .flatten()
}

/// Returns `true` for a literal or `iota` operand, possibly parenthesized, negated or combined
/// with other such operands, which stays untyped until another operand fixes its type.
fn is_untyped_literal(node: AstNode<'_>, source: &str) -> bool {
    let ks = kinds();
    let fs = fields();
    let kind_id = node.kind_id();
    if kind_id == ks.int_literal
        || kind_id == ks.float_literal
        || kind_id == ks.imaginary_literal
        || kind_id == ks.rune_literal
        || kind_id == ks.interpreted_string_literal
        || kind_id == ks.raw_string_literal
        || kind_id == ks.true_kw
        || kind_id == ks.false_kw
        || kind_id == ks.iota_kw
    {
        true
    } else if kind_id == ks.identifier {
        node.text(source) == "iota"
    } else if kind_id == ks.parenthesized_expression || kind_id == ks.unary_expression {
        node.named_child(0)
            .is_some_and(|inner| is_untyped_literal(inner, source))
    } else if kind_id == ks.binary_expression {
        let (left_opt, right_opt) = two_fields(node, fs.left, fs.right);
        left_opt.is_some_and(|side| is_untyped_literal(side, source))
            && right_opt.is_some_and(|side| is_untyped_literal(side, source))
    } else {
        false
    }
}

/// The default type a variable declared from the untyped constant expression `node` gets
/// (`n := 0` is an `int`, `s := "x"` a `string`), or `None` when `node` is not one. Go picks
/// the kind of the "largest" constant operand: complex over float over rune over integer;
/// strings and booleans only combine with their own kind.
fn untyped_default_type(node: AstNode<'_>, source: &str) -> Option<&'static str> {
    /// Ranks of the numeric default types, in the order Go's constant kinds combine.
    const NUMERIC: [&str; 4] = ["int", "rune", "float64", "complex128"];
    if !is_untyped_literal(node, source) {
        return None;
    }
    let ks = kinds();
    let fs = fields();
    let kind_id = node.kind_id();
    if kind_id == ks.interpreted_string_literal || kind_id == ks.raw_string_literal {
        Some("string")
    } else if kind_id == ks.true_kw || kind_id == ks.false_kw {
        Some("bool")
    } else if kind_id == ks.rune_literal {
        Some("rune")
    } else if kind_id == ks.float_literal {
        Some("float64")
    } else if kind_id == ks.imaginary_literal {
        Some("complex128")
    } else if kind_id == ks.parenthesized_expression {
        untyped_default_type(node.named_child(0)?, source)
    } else if kind_id == ks.unary_expression {
        let (op_opt, operand_opt) = two_fields(node, fs.operator, fs.operand);
        if op_opt.is_some_and(|op| op.text(source) == "!") {
            return Some("bool");
        }
        untyped_default_type(operand_opt?, source)
    } else if kind_id == ks.binary_expression {
        let (op_opt, left_opt, right_opt) = three_fields(node, fs.operator, fs.left, fs.right);
        let operator = op_opt?.text(source);
        if matches!(
            operator,
            "==" | "!=" | "<" | "<=" | ">" | ">=" | "&&" | "||"
        ) {
            return Some("bool");
        }
        let left = untyped_default_type(left_opt?, source)?;
        if matches!(operator, "<<" | ">>") {
            return Some(left);
        }
        let right = untyped_default_type(right_opt?, source)?;
        let rank = |ty: &str| NUMERIC.iter().position(|numeric| *numeric == ty);
        match (rank(left), rank(right)) {
            (Some(left_rank), Some(right_rank)) => NUMERIC.get(left_rank.max(right_rank)).copied(),
            _ => Some(left),
        }
    } else {
        // An integer literal or `iota`.
        Some("int")
    }
}

/// An [`BindingSource::ExplicitType`] of `type_name`.
fn explicit_type(type_name: &str) -> BindingSource {
    BindingSource::ExplicitType {
        type_name: type_name.to_owned(),
    }
}

/// How a declared local is bound when [`classify_expr`] cannot type its value: as the value's
/// expression ([`BindingSource::Alias`] of its text), which the core types where it can. Every
/// declared local gets a binding, so it always shadows same-named functions and packages.
fn declared_local_source(
    expr: AstNode<'_>,
    source: &str,
    return_index: u32,
    types: &mut Vec<hir::TypeDecl>,
) -> BindingSource {
    classify_expr(expr, source, return_index, types).unwrap_or_else(|| BindingSource::Alias {
        target: expr.text(source).to_owned(),
    })
}

/// Extracts parameter bindings from a `func_literal` (`func(flag *Flag) { ... }`).
fn extract_func_literal_params(
    func_node: AstNode<'_>,
    source: &str,
    enclosing_callable: Option<usize>,
    hir: &mut hir::File,
) {
    let fs = fields();
    let (params_opt, result_opt) = two_fields(func_node, fs.parameters, fs.result);
    let scope_span = func_node.span();
    // Parameters (a variadic `args ...T` is a `[]T` inside) and named results are the
    // literal's locals.
    let params = params_opt.map_or_else(Vec::new, |params| {
        extract_params_with_types(params, source, &mut hir.types)
    });
    for param in
        params
            .into_iter()
            .chain(named_results_with_types(result_opt, source, &mut hir.types))
    {
        let Some(name) = param.name.filter(|name| name != "_") else {
            continue;
        };
        let type_name = param
            .type_name
            .strip_prefix("...")
            .map_or_else(|| param.type_name.clone(), |elem| format!("[]{elem}"));
        hir.bindings.push(Binding::new(
            name,
            BindingSource::ExplicitType { type_name },
            enclosing_callable,
            scope_span,
            scope_span,
        ));
    }
}

/// Classifies a `call_expression` RHS, special-casing Go's `new(T)` and `make(T, ...)`.
fn classify_call_expr(
    expr: AstNode<'_>,
    source: &str,
    return_index: u32,
    types: &mut Vec<hir::TypeDecl>,
) -> BindingSource {
    let ks = kinds();
    let fs = fields();
    let (func_opt, args_opt) = two_fields(expr, fs.function, fs.arguments);
    if let Some(func_node) = func_opt {
        if matches!(func_node.text(source), "new" | "make")
            && let Some(args) = args_opt
            && let Some(first_arg) = args.named_child(0)
        {
            let type_name = anon_struct_type_text(first_arg, source, types)
                .unwrap_or_else(|| first_arg.text(source).to_owned());
            return BindingSource::ExplicitType { type_name };
        }
        // `v := func() *version { ...; return v }()`: an immediately called literal returns what
        // its own signature declares.
        if func_node.kind_id() == ks.func_literal
            && let Some(result) = func_node.child_by_field_id(fs.result)
            && let Some(type_name) = func_results(&format!("func() {}", result.text(source)))
                .and_then(|results| results.into_iter().nth(usize::try_from(return_index).ok()?))
        {
            return BindingSource::ExplicitType { type_name };
        }
    }

    BindingSource::CallReturn {
        expr: expr.text(source).to_owned(),
        return_index,
    }
}

/// Types call receivers whose type the spelling fixes but the core cannot read from it. The
/// call gets a receiver binding of that type, under a braced name no source identifier has:
///
/// - a type assertion (`e.Value.(*logFuture).respond()`) has the asserted type;
/// - an indexed local of a named slice or map type declared in this file
///   (`func (c Multi) With() { c[i].With() }` with `type Multi []metrics.Counter`) has the
///   named type's element (`metrics.Counter`), never the named type itself;
/// - a call of a type parameter or of a function-typed variable: see [`called_result`].
///
/// `type_params` holds each callable's type parameter names, by callable index.
pub(crate) fn type_shaped_receivers(hir: &mut hir::File, type_params: &[Vec<String>]) {
    once_value_types(hir);
    typed_call_results(hir, type_params);
    let mut added = Vec::new();
    for idx in 0..hir.calls.len() {
        let Some(call) = hir.calls.get(idx) else {
            continue;
        };
        let Some(qualifier) = call.qualifier.as_deref() else {
            continue;
        };
        if let Some(result) = called_result(
            hir,
            type_params,
            qualifier,
            call.enclosing_callable,
            call.span,
            0,
        )
        .or_else(|| constrained_field_type(hir, qualifier, call.enclosing_callable, call.span))
        {
            let name = format!("{{recv@{}}}", call.span.start_byte);
            added.push(Binding::new(
                name.clone(),
                BindingSource::ExplicitType { type_name: result },
                call.enclosing_callable,
                call.span,
                call.span,
            ));
            if let Some(rewritten) = hir.calls.get_mut(idx) {
                rewritten.qualifier = Some(name);
            }
        }
    }
    hir.bindings.append(&mut added);
    for call in &mut hir.calls {
        let Some(qualifier) = call.qualifier.as_deref() else {
            continue;
        };
        if let Some(asserted) = asserted_type(qualifier) {
            // Named by position: the core splits a receiver chain at any `.` outside brackets.
            let name = format!("{{recv@{}}}", call.span.start_byte);
            added.push(Binding::new(
                name.clone(),
                BindingSource::ExplicitType {
                    type_name: asserted.to_owned(),
                },
                call.enclosing_callable,
                call.span,
                call.span,
            ));
            call.qualifier = Some(name);
            continue;
        }
        let Some(root) = indexed_root(qualifier) else {
            continue;
        };
        let declared = hir
            .bindings
            .iter()
            .filter(|binding| {
                binding.name == root
                    && call.enclosing_callable.is_some()
                    && binding.enclosing_callable == call.enclosing_callable
                    && binding.scope_span.start_byte <= call.span.start_byte
                    && call.span.end_byte <= binding.scope_span.end_byte
                    && binding.span.start_byte <= call.span.start_byte
            })
            .max_by_key(|binding| binding.span.start_byte);
        let Some(BindingSource::ExplicitType { type_name }) =
            declared.map(|binding| &binding.source)
        else {
            continue;
        };
        let named = type_name.trim_start_matches('*');
        let Some(elem) = hir
            .types
            .iter()
            .find(|decl| decl.name == named && decl.kind == hir::TypeKind::Alias)
            .and_then(|decl| decl.alias_target.as_deref())
            .and_then(collection_element)
        else {
            continue;
        };
        let name = format!("{{{qualifier}}}");
        added.push(Binding::new(
            name.clone(),
            BindingSource::ExplicitType { type_name: elem },
            call.enclosing_callable,
            call.span,
            call.span,
        ));
        call.qualifier = Some(name);
    }
    hir.bindings.extend(added);
}

/// The type of the value `call` (spelled `name(args)` or a standard-library generic call)
/// produces, when the spelling fixes it:
///
/// - `errors.AsType[T](err)` returns `(T, bool)`;
/// - `p.Load()` / `p.Swap(...)` on a same-file `atomic.Pointer[T]` returns `*T`, and
///   `p.CompareAndSwap(...)` returns `bool`;
/// - `PI(&x)` where `PI` is a type parameter of the enclosing callable converts to `PI`;
/// - `get()` where the nearest visible `get` in this file is declared with a function type
///   (`var get func() *Engine`, `mk func() (*T, error)` as a parameter) yields that type's
///   result at `return_index`.
fn called_result(
    hir: &hir::File,
    type_params: &[Vec<String>],
    call: &str,
    enclosing: Option<usize>,
    at: Span,
    return_index: u32,
) -> Option<String> {
    if let Some(stdlib) = stdlib_generic_result(hir, call, enclosing, at, return_index) {
        return Some(stdlib);
    }
    let name = bare_call_name(call)?;
    if let Some(callable) = enclosing
        && type_params
            .get(callable)
            .is_some_and(|names| names.iter().any(|param| param == name))
    {
        return (return_index == 0).then(|| name.to_owned());
    }
    let func_type = visible_type(hir, name, enclosing, at)
        .or_else(|| visible_type(hir, &closure_signature_name(name), enclosing, at))?;
    let results = func_results(func_type)?;
    results
        .get(usize::try_from(return_index).ok()?)
        .filter(|result| !result.is_empty())
        .cloned()
}

/// Which `slices` package iterator function a `for ... range` clause invokes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SlicesIter {
    /// `slices.All(s)` or `slices.Backward(s)`: yields `(int, E)`.
    Indexed,
    /// `slices.Values(s)`: yields `E`.
    Values,
}

/// The local package name a file imports `path` under (its explicit alias, or the last path
/// segment when imported unaliased), or `None` if `path` is not imported or is blank/dot.
fn import_alias<'hir>(hir: &'hir hir::File, path: &str) -> Option<&'hir str> {
    hir.imports.iter().find_map(|import| {
        if import.path != path || import.is_glob {
            return None;
        }
        match import.alias.as_deref() {
            Some("_") => None,
            Some(alias) => Some(alias),
            None => import.path.rsplit('/').next(),
        }
    })
}

/// Splits a call expression `callee(args)` into `(callee, args)` when the trailing `)` matches
/// a `(` with balanced brackets.
fn split_call_expr(call: &str) -> Option<(&str, &str)> {
    let body = call.trim().strip_suffix(')')?;
    let mut depth = 1_usize;
    for (offset, ch) in body.char_indices().rev() {
        match ch {
            ')' | ']' | '}' => depth = depth.saturating_add(1),
            '(' | '[' | '{' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    if ch != '(' {
                        return None;
                    }
                    return Some((
                        body.get(..offset)?.trim(),
                        body.get(offset.saturating_add(1)..)?,
                    ));
                }
            }
            _ => {}
        }
    }
    None
}

/// If `right` is a call to `slices.All(s)`, `slices.Backward(s)` or `slices.Values(s)` (when
/// the file imports the standard `slices` package), returns the iterator kind and the slice
/// argument text `s`.
fn slices_range_iter(
    hir: &hir::File,
    right: AstNode<'_>,
    source: &str,
) -> Option<(SlicesIter, String)> {
    let ks = kinds();
    let kind_id = right.kind_id();
    if kind_id != ks.call_expression && kind_id != ks.type_conversion_expression {
        return None;
    }
    let slices_alias = import_alias(hir, "slices")?;
    let (callee, args) = split_call_expr(right.text(source))?;
    let without_type_args = callee.split('[').next().unwrap_or(callee).trim();
    let func_name = without_type_args
        .strip_prefix(slices_alias)?
        .strip_prefix('.')?;
    let kind = match func_name {
        "All" | "Backward" => SlicesIter::Indexed,
        "Values" => SlicesIter::Values,
        _ => return None,
    };
    let arg = args.trim();
    (!arg.is_empty()).then(|| (kind, arg.to_owned()))
}

/// Returns the result type of a standard-library generic call whose signature this file fixes:
/// `errors.AsType[T](err)` -> `(T, bool)` and `atomic.Pointer[T].Load()` / `Swap(...)` -> `*T`
/// (`CompareAndSwap(...)` -> `bool`).
fn stdlib_generic_result(
    hir: &hir::File,
    call: &str,
    enclosing: Option<usize>,
    at: Span,
    return_index: u32,
) -> Option<String> {
    let (callee, _args) = split_call_expr(call)?;
    if let Some(errors_alias) = import_alias(hir, "errors")
        && let Some(rest) = callee.strip_prefix(errors_alias)
        && let Some(inner) = rest
            .strip_prefix(".AsType[")
            .and_then(|tail| tail.strip_suffix(']'))
    {
        let target = inner.trim();
        if !target.is_empty() {
            return match return_index {
                0 => Some(target.to_owned()),
                1 => Some("bool".to_owned()),
                _ => None,
            };
        }
    }
    if return_index == 0
        && let Some(atomic_alias) = import_alias(hir, "sync/atomic")
        && let Some((receiver, method)) = callee.rsplit_once('.')
        && matches!(method, "Load" | "Swap" | "CompareAndSwap")
    {
        let segments = split_dot_segments(receiver.trim());
        let recv_type = resolve_segments_type(hir, &segments, enclosing, at)?;
        let inner = recv_type
            .trim()
            .trim_start_matches('*')
            .trim()
            .strip_prefix(atomic_alias)?
            .strip_prefix(".Pointer[")?
            .strip_suffix(']')?
            .trim();
        if !inner.is_empty() {
            return match method {
                "Load" | "Swap" => Some(format!("*{inner}")),
                "CompareAndSwap" => Some("bool".to_owned()),
                _ => None,
            };
        }
    }
    None
}

/// Splits `expr` at top-level `.` separators (outside brackets).
fn split_dot_segments(expr: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0_usize;
    let mut start = 0_usize;
    for (offset, ch) in expr.char_indices() {
        match ch {
            '(' | '[' | '{' => depth = depth.saturating_add(1),
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            '.' if depth == 0 => {
                parts.push(expr.get(start..offset).unwrap_or_default().trim());
                start = offset.saturating_add(1);
            }
            _ => {}
        }
    }
    parts.push(expr.get(start..).unwrap_or_default().trim());
    parts
}

/// Emits the range-loop bindings for `slices.All(s)`, `slices.Backward(s)`, or `slices.Values(s)`.
fn bind_slices_range(
    kind: SlicesIter,
    slice_expr: String,
    lhs_names: &[&str],
    enclosing_callable: Option<usize>,
    (scope_span, range_span): (Span, Span),
    hir: &mut hir::File,
) {
    match kind {
        SlicesIter::Indexed => {
            if let Some(&index_name) = lhs_names.first()
                && index_name != "_"
            {
                hir.bindings.push(Binding::new(
                    index_name.to_owned(),
                    BindingSource::ExplicitType {
                        type_name: "int".to_owned(),
                    },
                    enclosing_callable,
                    scope_span,
                    range_span,
                ));
            }
            if let Some(&elem_name) = lhs_names.get(1)
                && elem_name != "_"
            {
                hir.bindings.push(Binding::new(
                    elem_name.to_owned(),
                    BindingSource::CollectionElem {
                        collection: slice_expr,
                    },
                    enclosing_callable,
                    scope_span,
                    range_span,
                ));
            }
        }
        SlicesIter::Values => {
            if let Some(&elem_name) = lhs_names.first()
                && elem_name != "_"
            {
                hir.bindings.push(Binding::new(
                    elem_name.to_owned(),
                    BindingSource::CollectionElem {
                        collection: slice_expr,
                    },
                    enclosing_callable,
                    scope_span,
                    range_span,
                ));
            }
        }
    }
}

/// Splits an optionally indexed segment (`slots[i]`) into `(base, is_indexed)`.
fn split_indexed_segment(segment: &str) -> Option<(&str, bool)> {
    let trimmed = segment.trim();
    let Some(open) = trimmed.find('[') else {
        return (!trimmed.is_empty()).then_some((trimmed, false));
    };
    if !trimmed.ends_with(']') {
        return None;
    }
    let base = trimmed.get(..open)?.trim();
    (!base.is_empty()).then_some((base, true))
}

/// Resolves a dotted field/index chain (`sv.validator`, `q.slots[i]`) to its declared type
/// string using bindings and structs declared in this file.
fn resolve_segments_type(
    hir: &hir::File,
    segments: &[&str],
    enclosing: Option<usize>,
    at: Span,
) -> Option<String> {
    let (first, rest) = segments.split_first()?;
    let root_text = first.trim().trim_start_matches(['*', '&']).trim();
    let (root_name, root_indexed) = split_indexed_segment(root_text)?;
    let mut current = visible_type(hir, root_name, enclosing, at)?.to_owned();
    if root_indexed {
        current = collection_element(&current)?;
    }
    for segment in rest {
        let (field_name, indexed) = split_indexed_segment(segment)?;
        let struct_name = current
            .trim()
            .trim_start_matches('*')
            .trim()
            .split('[')
            .next()?
            .trim();
        let decl = hir
            .types
            .iter()
            .find(|ty| ty.name == struct_name && ty.kind == hir::TypeKind::Struct)?;
        let field = decl
            .fields
            .iter()
            .find(|candidate| candidate.name.as_deref() == Some(field_name))?;
        current.clone_from(&field.type_name);
        if indexed {
            current = collection_element(&current)?;
        }
    }
    Some(current)
}

/// If `expr` accesses a field of an uninstantiated generic struct declared in this file whose
/// field type is a constrained type parameter of that struct (e.g. `f.creator` on
/// `FlagBase[T, C, VC ValueCreator[T, C]]` where `creator VC`), returns the constraint
/// (`ValueCreator[T, C]`).
fn constrained_field_type(
    hir: &hir::File,
    expr: &str,
    enclosing: Option<usize>,
    at: Span,
) -> Option<String> {
    if expr.contains('(') {
        return None;
    }
    let segments = split_dot_segments(expr.trim());
    if segments.len() < 2 {
        return None;
    }
    let (field_seg, prefix) = segments.split_last()?;
    if field_seg.contains('[') {
        return None;
    }
    let owner_raw = resolve_segments_type(hir, prefix, enclosing, at)?;
    // Only when the receiver has no concrete type arguments: instantiated structs
    // (`FlagBase[bool, BoolConfig, boolValue]`) let the core substitute concrete args.
    if owner_raw.contains('[') {
        return None;
    }
    let owner_name = owner_raw.trim().trim_start_matches('*').trim();
    let decl = hir
        .types
        .iter()
        .find(|ty| ty.name == owner_name && ty.kind == hir::TypeKind::Struct)?;
    if decl.type_params.is_empty() {
        return None;
    }
    let field = decl
        .fields
        .iter()
        .find(|candidate| candidate.name.as_deref() == Some(*field_seg))?;
    let field_ty = field.type_name.trim();
    let (ptr, bare) = field_ty
        .strip_prefix('*')
        .map_or(("", field_ty), |rest| ("*", rest.trim()));
    let constraint = decl.type_params.iter().find_map(|entry| {
        let (param, bound) = entry.split_once(char::is_whitespace)?;
        let trimmed = bound.trim();
        (param == bare && !trimmed.is_empty()).then_some(trimmed)
    })?;
    Some(format!("{ptr}{constraint}"))
}

/// The callee of a call spelled `name(args)` with a plain identifier callee, or `None`.
fn bare_call_name(call: &str) -> Option<&str> {
    let open = call.find('(')?;
    let name = call.get(..open)?;
    let is_identifier = name
        .chars()
        .next()
        .is_some_and(|first| first.is_alphabetic() || first == '_')
        && name.chars().all(|ch| ch.is_alphanumeric() || ch == '_');
    let (_, rest) = split_group(call.get(open..)?)?;
    (is_identifier && rest.is_empty()).then_some(name)
}

/// The type of an untyped constant's value at `position` of `values`; `iota` has none.
fn const_value_source(
    values: Option<AstNode<'_>>,
    position: usize,
    source: &str,
    types: &mut Vec<hir::TypeDecl>,
) -> Option<BindingSource> {
    let value = values?.named_child(position)?;
    if is_untyped_literal(value, source) {
        return None;
    }
    classify_expr(value, source, 0, types)
}

/// Retracts the element type from a lone range variable (`for k := range m`), which is an
/// element only when the collection is a call (an iterator function) or this file shows it
/// is a channel: a variable declared with a channel type or a same-file named channel type,
/// or a field (`p.work`) that every same-file struct declaring that field name gives a
/// channel type. Over anything else it is an index or a map key: the collection's key, or the
/// integer's type when ranging over a same-file named integer.
pub(crate) fn map_range_keys(node: AstNode<'_>, source: &str, hir: &mut hir::File) {
    let mut cursor = node.walk();
    map_range_keys_cursor(&mut cursor, source, hir);
}

/// Recursive cursor implementation of [`map_range_keys`] with O(1) leaf pruning.
fn map_range_keys_cursor(cursor: &mut TreeCursor<'_>, source: &str, hir: &mut hir::File) {
    let node = AstNode::new(cursor.node());
    let ks = kinds();
    let kind_id = node.kind_id();
    if ks.is_walk_leaf(kind_id) {
        return;
    }
    if kind_id == ks.range_clause {
        let fs = fields();
        let (left_opt, right_opt) = two_fields(node, fs.left, fs.right);
        if let (Some(left), Some(right)) = (left_opt, right_opt)
            && let [name] = collect_lhs_identifiers(left, source).as_slice()
        {
            let (start_byte, end_byte) = node.byte_range();
            if let Some(idx) = hir.bindings.iter().position(|binding| {
                binding.name == *name
                    && binding.span.start_byte == start_byte
                    && binding.span.end_byte == end_byte
                    && matches!(
                        binding.source,
                        BindingSource::CollectionElem { collection: _ }
                    )
            }) && right.kind_id() != ks.call_expression
                && slices_range_iter(hir, right, source).is_none()
                && !is_known_chan(hir, right, source, idx)
            {
                let ranged = integer_range_type(hir, right, source, idx);
                let collection = right.text(source).to_owned();
                if let Some(binding) = hir.bindings.get_mut(idx) {
                    binding.source = ranged.map_or_else(
                        || BindingSource::CollectionKey { collection },
                        |type_name| BindingSource::ExplicitType { type_name },
                    );
                }
            }
        }
    }
    for_each_named_child_cursor(cursor, |child_cursor| {
        map_range_keys_cursor(child_cursor, source, hir);
    });
}

/// The named integer type of `collection` when it is a variable or constant this file gives
/// a same-file type defined over a builtin integer (`for i := range NumAlgorithms`): ranging
/// over an integer yields values of its type.
fn integer_range_type(
    hir: &hir::File,
    collection: AstNode<'_>,
    source: &str,
    idx: usize,
) -> Option<String> {
    const INTEGERS: [&str; 12] = [
        "int", "int8", "int16", "int32", "int64", "uint", "uint8", "uint16", "uint32", "uint64",
        "uintptr", "byte",
    ];
    if collection.kind_id() != kinds().identifier {
        return None;
    }
    let binding = hir.bindings.get(idx)?;
    let type_name = visible_type(
        hir,
        collection.text(source),
        binding.enclosing_callable,
        binding.span,
    )?
    .trim();
    hir.types
        .iter()
        .any(|decl| {
            decl.name == type_name
                && decl
                    .alias_target
                    .as_deref()
                    .is_some_and(|target| INTEGERS.contains(&target.trim()))
        })
        .then(|| type_name.to_owned())
}

/// Whether this file shows `collection` (ranged over by binding `idx`) is a channel.
fn is_known_chan(hir: &hir::File, collection: AstNode<'_>, source: &str, idx: usize) -> bool {
    let ks = kinds();
    let is_chan = |type_name: &str| {
        let is_chan_type = |text: &str| {
            let trimmed = text.trim();
            trimmed.starts_with("chan ") || trimmed.starts_with("<-chan ")
        };
        is_chan_type(type_name)
            || hir.types.iter().any(|decl| {
                decl.name == type_name.trim()
                    && decl.alias_target.as_deref().is_some_and(is_chan_type)
            })
    };
    let kind_id = collection.kind_id();
    if kind_id == ks.identifier {
        hir.bindings.get(idx).is_some_and(|binding| {
            visible_type(
                hir,
                collection.text(source),
                binding.enclosing_callable,
                binding.span,
            )
            .is_some_and(is_chan)
        })
    } else if kind_id == ks.selector_expression {
        collection
            .child_by_field_id(fields().field)
            .is_some_and(|field| {
                let name = field.text(source);
                let mut types = hir
                    .types
                    .iter()
                    .flat_map(|decl| &decl.fields)
                    .filter(|declared| declared.name.as_deref() == Some(name))
                    .map(|declared| declared.type_name.as_str())
                    .peekable();
                types.peek().is_some() && types.all(is_chan)
            })
    } else {
        false
    }
}

/// The declared type of the `name` visible at `at`: the innermost local of the enclosing
/// callable declared before it, else its parameter, else the one package-level `name` of
/// this file. `None` when that binding has no explicit type, or a local declared later in
/// the same scope may shadow it.
fn visible_type<'hir>(
    hir: &'hir hir::File,
    name: &str,
    enclosing: Option<usize>,
    at: Span,
) -> Option<&'hir str> {
    let explicit = |binding: &'hir Binding| {
        if let BindingSource::ExplicitType { type_name } = &binding.source {
            Some(type_name.as_str())
        } else {
            None
        }
    };
    let contains = |binding: &Binding| {
        binding.scope_span.start_byte <= at.start_byte && at.end_byte <= binding.scope_span.end_byte
    };
    if let Some(callable) = enclosing {
        let locals: Vec<&Binding> = hir
            .bindings
            .iter()
            .filter(|binding| {
                binding.name == name && binding.enclosing_callable == enclosing && contains(binding)
            })
            .collect();
        let before = locals
            .iter()
            .filter(|binding| {
                // Parameters are declared by the whole callable, which encloses their scope.
                binding.span.end_byte <= at.start_byte
                    || (binding.span.start_byte <= binding.scope_span.start_byte
                        && binding.scope_span.end_byte <= binding.span.end_byte)
            })
            .max_by_key(|binding| (binding.scope_span.start_byte, binding.span.start_byte));
        if let Some(local) = before {
            return explicit(local);
        }
        if !locals.is_empty() {
            return None;
        }
        if let Some(param) = hir
            .callables
            .get(callable)?
            .params
            .iter()
            .find(|param| param.name.as_deref() == Some(name))
        {
            return Some(param.type_name.as_str());
        }
    }
    let mut globals = hir
        .bindings
        .iter()
        .filter(|binding| binding.name == name && binding.enclosing_callable.is_none());
    let global = globals.next()?;
    if globals.next().is_some() {
        return None;
    }
    explicit(global)
}

/// Types bindings of `x := PI(&v)`, `x, err := get()`, stdlib generic calls, and constrained
/// generic struct fields the way [`called_result`] and [`constrained_field_type`] type receivers.
fn typed_call_results(hir: &mut hir::File, type_params: &[Vec<String>]) {
    let typed: Vec<(usize, String)> = hir
        .bindings
        .iter()
        .enumerate()
        .filter_map(|(idx, binding)| {
            let src = &binding.source;
            let resolved = if let BindingSource::CallReturn { expr, return_index } = src {
                called_result(
                    hir,
                    type_params,
                    expr,
                    binding.enclosing_callable,
                    binding.span,
                    *return_index,
                )
            } else if let BindingSource::FieldAccess { expr } = src {
                constrained_field_type(hir, expr, binding.enclosing_callable, binding.span)
            } else {
                None
            };
            resolved.map(|result| (idx, result))
        })
        .collect();
    for (idx, type_name) in typed {
        if let Some(binding) = hir.bindings.get_mut(idx) {
            binding.source = BindingSource::ExplicitType { type_name };
        }
    }
}

/// Gives `var get = sync.OnceValue(func() *Engine { ... })` the function type it holds
/// (`func() *Engine`), and `sync.OnceValues` the two-result one, when the file imports the
/// standard `sync` package under its own name.
fn once_value_types(hir: &mut hir::File) {
    let imports_sync = hir.imports.iter().any(|import| {
        import.path == "sync" && import.alias.as_deref().is_none_or(|alias| alias == "sync")
    });
    if !imports_sync {
        return;
    }
    for binding in &mut hir.bindings {
        let BindingSource::CallReturn {
            expr,
            return_index: 0,
        } = &binding.source
        else {
            continue;
        };
        if let Some(type_name) = once_value_type(expr) {
            binding.source = BindingSource::ExplicitType { type_name };
        }
    }
}

/// The function type `sync.OnceValue(func() T { ... })` (or `OnceValues`) returns.
fn once_value_type(expr: &str) -> Option<String> {
    let (arity, args) = if let Some(rest) = expr.strip_prefix("sync.OnceValue(") {
        (1, rest)
    } else {
        (2, expr.strip_prefix("sync.OnceValues(")?)
    };
    let (params, after) = split_group(args.trim_start().strip_prefix("func")?)?;
    if !params.trim().is_empty() {
        return None;
    }
    let results = after.get(..after.find('{')?)?.trim();
    if results.is_empty() || results.contains("struct") || results.contains("interface") {
        return None;
    }
    let signature = unnamed_func_types(&format!("func() {results}"));
    let count = func_results(&signature)?.len();
    (count == arity).then_some(signature)
}

/// The asserted type of a receiver spelled `expr.(T)`, or `None` for any other shape.
fn asserted_type(qualifier: &str) -> Option<&str> {
    let body = qualifier.strip_suffix(')')?;
    let mut depth = 1_usize;
    for (offset, ch) in body.char_indices().rev() {
        match ch {
            ')' => depth = depth.saturating_add(1),
            '(' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    let operand = body.get(..offset)?.strip_suffix('.')?;
                    let asserted = body.get(offset.saturating_add(1)..)?.trim();
                    return (!operand.is_empty() && !asserted.is_empty() && asserted != "type")
                        .then_some(asserted);
                }
            }
            _ => {}
        }
    }
    None
}

/// The identifier indexed by a receiver spelled `name[index]`, or `None` for any other shape.
fn indexed_root(qualifier: &str) -> Option<&str> {
    let open = qualifier.find('[')?;
    let root = qualifier.get(..open)?;
    let is_identifier = root
        .chars()
        .next()
        .is_some_and(|first| first.is_alphabetic() || first == '_')
        && root.chars().all(|ch| ch.is_alphanumeric() || ch == '_');
    let mut depth = 0_usize;
    for (offset, ch) in qualifier.char_indices().skip(open) {
        match ch {
            '[' => depth = depth.saturating_add(1),
            ']' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 && offset.saturating_add(1) != qualifier.len() {
                    return None;
                }
            }
            _ => {}
        }
    }
    (is_identifier && depth == 0).then_some(root)
}

/// The element type of a slice (`[]T` -> `T`) or the value type of a map (`map[K]V` -> `V`).
fn collection_element(target: &str) -> Option<String> {
    let trimmed = target.trim();
    if let Some(elem) = trimmed.strip_prefix("[]") {
        return Some(elem.trim().to_owned());
    }
    let rest = trimmed.strip_prefix("map[")?;
    let mut depth = 1_usize;
    for (offset, ch) in rest.char_indices() {
        match ch {
            '[' => depth = depth.saturating_add(1),
            ']' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    let value = rest.get(offset.saturating_add(1)..)?.trim();
                    return (!value.is_empty()).then(|| value.to_owned());
                }
            }
            _ => {}
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use crate::extract::file;
    use uhdiff_hir::hir::BindingSource;
    use uhdiff_hir::hir::File;

    #[test]
    fn indexed_callees_are_generic_instantiations() {
        let source = concat!(
            "package p\n",
            "func f() {\n",
            "    dsl.NewParser[*Ctx]()\n",
            "    Make[int]()\n",
            "    dsl.Pair[int, string]()\n",
            "}\n",
        );
        let hir = file(source).expect("valid Go should extract");
        let calls: Vec<(Option<&str>, &str, Vec<&str>)> = hir
            .calls
            .iter()
            .map(|call| {
                (
                    call.qualifier.as_deref(),
                    call.callee.as_str(),
                    call.type_args.iter().map(String::as_str).collect(),
                )
            })
            .collect();
        assert_eq!(
            calls,
            vec![
                (Some("dsl"), "NewParser", vec!["*Ctx"]),
                (None, "Make", vec!["int"]),
                (Some("dsl"), "Pair", vec!["int", "string"]),
            ]
        );
    }

    #[test]
    fn channel_receives_bind_the_channel_element() {
        let source = concat!(
            "package p\n",
            "func f(r *R) {\n",
            "    d := <-r.ch\n",
            "    e, ok := <-r.ch\n",
            "    select {\n",
            "    case c := <-r.calls:\n",
            "        c.respond()\n",
            "    case r.last = <-r.ch:\n",
            "    }\n",
            "}\n",
        );
        let hir = file(source).expect("valid Go should extract");
        let bound: Vec<(&str, BindingSource)> = hir
            .bindings
            .iter()
            .filter(|binding| binding.name != "r")
            .map(|binding| (binding.name.as_str(), binding.source.clone()))
            .collect();
        let elem = |collection: &str| BindingSource::CollectionElem {
            collection: collection.to_owned(),
        };
        assert_eq!(
            bound,
            [
                ("d", elem("r.ch")),
                ("e", elem("r.ch")),
                ("ok", explicit("bool")),
                ("c", elem("r.calls"))
            ]
        );
        let case = hir
            .bindings
            .iter()
            .find(|binding| binding.name == "c")
            .expect("case binding");
        let case_start = source.find("case c").and_then(|at| u32::try_from(at).ok());
        assert!(case_start.is_some_and(|at| case.scope_span.start_byte > at));
    }

    #[test]
    fn asserted_receivers_bind_the_asserted_type() {
        let source = concat!(
            "package p\n",
            "func f(e *list.Element, srv any) {\n",
            "    e.Value.(*logFuture).respond(err)\n",
            "    srv.(TestServer).Test(ctx, in)\n",
            "    g(x).(T).M()\n",
            "}\n",
        );
        let hir = file(source).expect("valid Go should extract");
        let typed: Vec<(Option<&str>, Option<BindingSource>)> = hir
            .calls
            .iter()
            .filter(|call| call.callee != "g" && !call.function_reference)
            .map(|call| {
                let qualifier = call.qualifier.as_deref();
                let bound = hir
                    .bindings
                    .iter()
                    .find(|binding| Some(binding.name.as_str()) == qualifier)
                    .map(|binding| binding.source.clone());
                (qualifier, bound)
            })
            .collect();
        let at = |text: &str| format!("{{recv@{}}}", source.find(text).unwrap_or_default());
        let explicit = |type_name: &str| {
            Some(BindingSource::ExplicitType {
                type_name: type_name.to_owned(),
            })
        };
        assert_eq!(
            typed,
            [
                (Some(at("e.Value").as_str()), explicit("*logFuture")),
                (Some(at("srv.(").as_str()), explicit("TestServer")),
                (Some(at("g(x)").as_str()), explicit("T")),
            ]
        );
    }

    #[test]
    fn called_func_literals_bind_their_declared_result() {
        let source = concat!(
            "package p\n",
            "func f() {\n",
            "    v := func() *version { return cur }()\n",
            "    it, err := func() (keyspan.FragmentIterator, error) { return nil, nil }()\n",
            "    a, b := func() (x, y *T) { return }()\n",
            "    g := func() {}()\n",
            "}\n",
        );
        let hir = file(source).expect("valid Go should extract");
        let bound = |name: &str| {
            hir.bindings
                .iter()
                .find(|binding| binding.name == name)
                .map(|binding| binding.source.clone())
        };
        let explicit = |type_name: &str| {
            Some(BindingSource::ExplicitType {
                type_name: type_name.to_owned(),
            })
        };
        assert_eq!(bound("v"), explicit("*version"));
        assert_eq!(bound("it"), explicit("keyspan.FragmentIterator"));
        assert_eq!(bound("err"), explicit("error"));
        assert_eq!(bound("a"), explicit("*T"));
        assert_eq!(bound("b"), explicit("*T"));
        assert!(!matches!(
            bound("g"),
            Some(BindingSource::ExplicitType { type_name: _ })
        ));
    }

    #[test]
    fn indexed_named_collection_receivers_bind_the_element_type() {
        let source = concat!(
            "package p\n",
            "type Multi []metrics.Counter\n",
            "type Errs map[string]error\n",
            "func (c Multi) With() {\n",
            "    c[i].With()\n",
            "    c[f(i)].Add(1)\n",
            "}\n",
            "func (e Errs) Error() string { return e[k].Error() }\n",
            "func g(xs []*A) { xs[0].M() }\n",
        );
        let hir = file(source).expect("valid Go should extract");
        let qualifiers: Vec<Option<&str>> = hir
            .calls
            .iter()
            .filter(|call| call.callee != "f" && !call.function_reference)
            .map(|call| call.qualifier.as_deref())
            .collect();
        assert_eq!(
            qualifiers,
            [
                Some("{c[i]}"),
                Some("{c[f(i)]}"),
                Some("{e[k]}"),
                Some("xs[0]")
            ]
        );
        let bound = |name: &str| {
            hir.bindings
                .iter()
                .find(|binding| binding.name == name)
                .map(|binding| binding.source.clone())
        };
        assert_eq!(
            bound("{c[i]}"),
            Some(BindingSource::ExplicitType {
                type_name: "metrics.Counter".to_owned()
            })
        );
        assert_eq!(
            bound("{e[k]}"),
            Some(BindingSource::ExplicitType {
                type_name: "error".to_owned()
            })
        );
    }

    #[test]
    fn type_switch_alias_binds_only_single_type_cases() {
        let source = concat!(
            "package p\n",
            "func f(x any) {\n",
            "    switch v := x.(type) {\n",
            "    case *A:\n",
            "        v.M()\n",
            "    case *B, *C:\n",
            "        v.M()\n",
            "    }\n",
            "}\n",
        );
        let hir = file(source).expect("valid Go should extract");
        let types: Vec<&str> = hir
            .bindings
            .iter()
            .filter(|binding| binding.name == "v")
            .filter_map(|binding| {
                if let BindingSource::ExplicitType { type_name } = &binding.source {
                    Some(type_name.as_str())
                } else {
                    None
                }
            })
            .collect();
        assert_eq!(types, ["*A"]);
    }

    /// The source of each binding named `name`, in declaration order.
    fn sources_of(hir: &File, name: &str) -> Vec<BindingSource> {
        hir.bindings
            .iter()
            .filter(|binding| binding.name == name)
            .map(|binding| binding.source.clone())
            .collect()
    }

    fn explicit(type_name: &str) -> BindingSource {
        BindingSource::ExplicitType {
            type_name: type_name.to_owned(),
        }
    }

    /// The source of the binding a call's receiver qualifier names, by callee.
    fn receiver_of(hir: &File, callee: &str) -> Option<BindingSource> {
        let qualifier = hir
            .calls
            .iter()
            .find(|call| call.callee == callee)?
            .qualifier
            .clone()?;
        hir.bindings
            .iter()
            .find(|binding| binding.name == qualifier)
            .map(|binding| binding.source.clone())
    }

    #[test]
    fn consts_and_operators_bind_their_types() {
        let source = concat!(
            "package p\n",
            "const (\n",
            "    A Kind = iota\n",
            "    B\n",
            ")\n",
            "func f(a, b int, n uint) {\n",
            "    ok := a < b && b > 0\n",
            "    s := 1 << n\n",
            "    const C Kind = 2\n",
            "    _, _, _ = ok, s, C\n",
            "}\n",
        );
        let hir = file(source).expect("valid Go should extract");
        assert_eq!(sources_of(&hir, "A"), [explicit("Kind")]);
        assert_eq!(sources_of(&hir, "B"), [explicit("Kind")]);
        assert_eq!(sources_of(&hir, "C"), [explicit("Kind")]);
        assert_eq!(sources_of(&hir, "ok"), [explicit("bool")]);
        // A non-constant shift of an untyped constant has the type the constant would take
        // alone: `s := 1` is an `int`.
        assert_eq!(sources_of(&hir, "s"), [explicit("int")]);
    }

    #[test]
    fn every_local_declaration_binds_even_untyped_ones() {
        let source = concat!(
            "package p\n",
            "func f(v any, ch chan int, m map[string]int, xs []T) {\n",
            "    name := \"local\"\n",
            "    count, ratio := 0, 1.5\n",
            "    var limit = 10\n",
            "    const max = 'x'\n",
            "    tail := xs[1:]\n",
            "    neg := !ok2\n",
            "    for step := 0; step < 3; step++ {}\n",
            "    if flag := 1 + 2.0; flag > 0 {}\n",
            "    got, found := m[name]\n",
            "    switch w := v.(type) {\n",
            "    case int, string:\n",
            "    case nil:\n",
            "    default:\n",
            "    }\n",
            "    select { case r, open := <-ch: _ = r }\n",
            "    g := func(args ...int) (total int) { return }\n",
            "    for k := range m {}\n",
            "    _, _, _, _, _, _, _, _ = name, count, ratio, limit, tail, neg, got, found\n",
            "    _, _ = g, open\n",
            "}\n",
        );
        let hir = file(source).expect("valid Go should extract");
        assert_eq!(sources_of(&hir, "name"), [explicit("string")]);
        assert_eq!(sources_of(&hir, "count"), [explicit("int")]);
        assert_eq!(sources_of(&hir, "ratio"), [explicit("float64")]);
        assert_eq!(sources_of(&hir, "limit"), [explicit("int")]);
        assert_eq!(sources_of(&hir, "max"), [explicit("rune")]);
        assert_eq!(sources_of(&hir, "step"), [explicit("int")]);
        assert_eq!(sources_of(&hir, "flag"), [explicit("float64")]);
        assert_eq!(sources_of(&hir, "neg"), [explicit("bool")]);
        assert_eq!(sources_of(&hir, "found"), [explicit("bool")]);
        assert_eq!(sources_of(&hir, "open"), [explicit("bool")]);
        assert_eq!(sources_of(&hir, "args"), [explicit("[]int")]);
        assert_eq!(sources_of(&hir, "total"), [explicit("int")]);
        assert_eq!(sources_of(&hir, "k").len(), 1);
        let sliced = BindingSource::Alias {
            target: "xs".to_owned(),
        };
        assert_eq!(sources_of(&hir, "tail"), [sliced]);
        // Each case of the type switch declares `w`: the multi-type, `nil` and default cases
        // keep the operand's type.
        let alias = BindingSource::Alias {
            target: "v".to_owned(),
        };
        assert_eq!(sources_of(&hir, "w"), [alias.clone(), alias.clone(), alias]);
        // The `for` clause's variable is scoped to the loop, not the rest of the body.
        let step = hir
            .bindings
            .iter()
            .find(|binding| binding.name == "step")
            .expect("step is bound");
        assert_eq!(step.scope_span.end_line, 9);
    }

    #[test]
    fn lone_range_variables_are_elements_only_of_channels_and_calls() {
        let source = concat!(
            "package p\n",
            "type P struct { work chan *E }\n",
            "func f(p *P, m map[string]V, ch chan *E, xs []V, ls L) {\n",
            "    for k := range m { k.M() }\n",
            "    for c := range ch { c.M() }\n",
            "    for w := range p.work { w.M() }\n",
            "    for t := range ls.All() { t.M() }\n",
            "    for i, v := range xs { i.M(); v.M() }\n",
            "    for j := range xs { j.M() }\n",
            "}\n",
        );
        let hir = file(source).expect("valid Go should extract");
        let is_elem = |name: &str| {
            matches!(
                sources_of(&hir, name).as_slice(),
                [BindingSource::CollectionElem { collection: _ }]
            )
        };
        let key_of = |name: &str, of: &str| matches!(sources_of(&hir, name).as_slice(), [BindingSource::CollectionKey { collection }] if collection == of);
        assert!(key_of("k", "m"));
        assert!(is_elem("c"));
        assert!(is_elem("w"));
        assert!(is_elem("t"));
        assert!(key_of("i", "xs"));
        assert!(is_elem("v"));
        assert!(key_of("j", "xs"));
    }

    #[test]
    fn ranging_over_a_named_integer_yields_its_type() {
        let source = concat!(
            "package p\n",
            "type Algorithm uint8\n",
            "const (\n",
            "    None Algorithm = iota\n",
            "    NumAlgorithms\n",
            ")\n",
            "func f(n int) {\n",
            "    for i := range NumAlgorithms { i.String() }\n",
            "    for j := range n { _ = j }\n",
            "}\n",
        );
        let hir = file(source).expect("valid Go should extract");
        assert_eq!(sources_of(&hir, "i"), [explicit("Algorithm")]);
        assert!(matches!(
            sources_of(&hir, "j").as_slice(),
            [BindingSource::CollectionKey { collection }] if collection == "n"
        ));
    }

    #[test]
    fn called_func_values_type_their_receivers() {
        let source = concat!(
            "package p\n",
            "import \"sync\"\n",
            "var engine = sync.OnceValue(func() *Engine { return New() })\n",
            "func f() { engine().Run() }\n",
            "func g(mk func(int) T) { mk(1).Make() }\n",
            "func h[PI any](x X) { PI(x).Conv() }\n",
            "func k() { mk := func() U { return U{} }; mk().Late() }\n",
        );
        let hir = file(source).expect("valid Go should extract");
        assert_eq!(receiver_of(&hir, "Run"), Some(explicit("*Engine")));
        assert_eq!(receiver_of(&hir, "Make"), Some(explicit("T")));
        assert_eq!(receiver_of(&hir, "Conv"), Some(explicit("PI")));
    }

    #[test]
    fn deref_call_receiver_and_atomic_pointer_load_are_typed() {
        let source = concat!(
            "package jwt\n",
            "import \"sync/atomic\"\n",
            "type Validator interface { Validate() bool }\n",
            "type Forwarding struct { validator atomic.Pointer[Validator] }\n",
            "func (sv *Forwarding) Validate() bool {\n",
            "    cur := sv.validator.Load()\n",
            "    old := sv.validator.Swap(cur)\n",
            "    ok := sv.validator.CompareAndSwap(old, cur)\n",
            "    _ = ok\n",
            "    return (*sv.validator.Load()).Validate()\n",
            "}\n",
            "func derefCall() {\n",
            "    (*getVal()).Run()\n",
            "}\n",
        );
        let hir = file(source).expect("valid Go should extract");
        assert_eq!(sources_of(&hir, "cur"), [explicit("*Validator")]);
        assert_eq!(sources_of(&hir, "old"), [explicit("*Validator")]);
        assert_eq!(sources_of(&hir, "ok"), [explicit("bool")]);
        assert_eq!(receiver_of(&hir, "Validate"), Some(explicit("*Validator")));
        let run_qualifier = hir
            .calls
            .iter()
            .find(|call| call.callee == "Run")
            .and_then(|call| call.qualifier.as_deref());
        assert_eq!(run_qualifier, Some("getVal()"));
    }

    #[test]
    fn errors_as_type_and_slices_iterators_bind_element_types() {
        let source = concat!(
            "package p\n",
            "import (\n",
            "    \"errors\"\n",
            "    \"slices\"\n",
            ")\n",
            "func f(err error, digests []Digest) {\n",
            "    if exitErr, ok := errors.AsType[ExitCoder](err); ok {\n",
            "        exitErr.ExitCode()\n",
            "    }\n",
            "    for idx, d := range slices.Backward(digests) {\n",
            "        _, _ = idx, d\n",
            "    }\n",
            "    for _, item := range slices.All(digests) {\n",
            "        _ = item\n",
            "    }\n",
            "    for onlyIdx := range slices.All(digests) {\n",
            "        _ = onlyIdx\n",
            "    }\n",
            "    for val := range slices.Values(digests) {\n",
            "        _ = val\n",
            "    }\n",
            "}\n",
        );
        let hir = file(source).expect("valid Go should extract");
        assert_eq!(sources_of(&hir, "exitErr"), [explicit("ExitCoder")]);
        assert_eq!(sources_of(&hir, "ok"), [explicit("bool")]);
        assert_eq!(sources_of(&hir, "idx"), [explicit("int")]);
        assert_eq!(sources_of(&hir, "onlyIdx"), [explicit("int")]);
        let elem = |collection: &str| BindingSource::CollectionElem {
            collection: collection.to_owned(),
        };
        assert_eq!(sources_of(&hir, "d"), [elem("digests")]);
        assert_eq!(sources_of(&hir, "item"), [elem("digests")]);
        assert_eq!(sources_of(&hir, "val"), [elem("digests")]);
    }

    #[test]
    fn generic_struct_field_uses_type_param_constraint() {
        let source = concat!(
            "package cli\n",
            "type ValueCreator[T any, C any] interface {\n",
            "    Create(T, *T, C) Value\n",
            "}\n",
            "type FlagBase[T any, C any, VC ValueCreator[T, C]] struct {\n",
            "    Value T\n",
            "    creator VC\n",
            "}\n",
            "func (f *FlagBase[T, C, V]) newValue() Value {\n",
            "    c := f.creator\n",
            "    _ = c\n",
            "    return f.creator.Create(f.Value, new(T), f.Config)\n",
            "}\n",
        );
        let hir = file(source).expect("valid Go should extract");
        assert_eq!(sources_of(&hir, "c"), [explicit("ValueCreator[T, C]")]);
        assert_eq!(
            receiver_of(&hir, "Create"),
            Some(explicit("ValueCreator[T, C]"))
        );
    }
}
