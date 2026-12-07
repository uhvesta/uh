//! Lowers a parsed Go CST into the language-agnostic [`hir::File`].

use core::ops::Range;
use core::{iter, mem};

use seated_tree::SeatedTree;
use uhdiff_hir::edge::PossibleReason;
use uhdiff_hir::hir::{
    self, Binding, BindingSource, Callable, CallableKind, Field, Import, MethodSig, Param,
    ReturnedValue, TypeDecl, TypeKind, Visibility,
};
use uhdiff_hir::parse::treesitter::{ParseError, ParsedTree, Span};

use crate::ast::{
    AstNode, any_named_child, fields, for_each_named_child, func_parts, kinds, parse_with,
    three_fields, two_fields,
};
use uhdiff_hir::language::Adapter as _;

use crate::{body, build_tags, cgo, flow, stdlib};

// Declared here, not in `lib.rs`, so the module stays private to extraction.
#[path = "evidence.rs"]
mod evidence;

/// Parses Go source text and lowers it directly into a [`hir::File`].
///
/// # Errors
///
/// Returns [`ParseError`] if the Go Tree-sitter parser cannot be initialized or
/// fails to return a syntax tree.
pub fn file(source: &str) -> Result<hir::File, ParseError> {
    parse_with(source, |parsed| tree_raw(parsed, source))
}

/// Lowers an already-parsed Go [`ParsedTree`] into a [`hir::File`].
#[must_use]
pub fn tree(_parsed: &ParsedTree, source: &str) -> hir::File {
    parse_with(source, |parsed| tree_raw(parsed, source)).unwrap_or_default()
}

/// Lowers a [`SeatedTree`] into a [`hir::File`] using cached integer kind/field IDs
/// and reusable cursor traversals.
fn tree_raw(parsed: &SeatedTree<'_>, source: &str) -> hir::File {
    let mut hir = hir::File::default();
    let root = AstNode::new(parsed.root_node());
    let file_span = root.span();
    let ks = kinds();
    // Package-level `var`/`const` declarations with the range of `hir.calls` each produced.
    let mut init_decls: Vec<(AstNode<'_>, usize, usize)> = Vec::new();
    // Function literals stored in package-level variables, with their callables.
    let mut literals: Vec<(Span, usize)> = Vec::new();

    for_each_named_child(root, |child| {
        let kind_id = child.kind_id();
        if kind_id == ks.package_clause {
            hir.package = extract_package(child, source);
        } else if kind_id == ks.import_declaration {
            extract_imports(child, source, &mut hir.imports);
        } else if kind_id == ks.type_declaration {
            extract_type_decl(child, source, &mut hir.types);
            declare_interface_methods(child, source, &mut hir);
        } else if kind_id == ks.var_declaration || kind_id == ks.const_declaration {
            let first = hir.calls.len();
            let first_binding = hir.bindings.len();
            body::walk_node(child, source, None, file_span, &mut hir);
            if kind_id == ks.var_declaration {
                literals.extend(literal_functions(
                    child,
                    source,
                    first..hir.calls.len(),
                    first_binding,
                    &mut hir,
                ));
            }
            init_decls.push((child, first, hir.calls.len()));
        } else if kind_id == ks.function_declaration {
            extract_function(child, source, &mut hir);
        } else if kind_id == ks.method_declaration {
            extract_method(child, source, &mut hir);
        } else {
            // Comment or other top-level node.
        }
    });

    cgo::extract(root, source, file_span, &mut hir);
    attach_module_init(&mut hir, &init_decls, &literals, source);
    // Before the literal locals are told apart from package-level values by their scope.
    keep_package_reassignments(&mut hir, file_span);
    scope_literal_locals(&mut hir, file_span);
    expand_stdlib_embeds(&mut hir);
    complete_interfaces(&mut hir.types);
    let type_params: Vec<Vec<String>> = hir
        .callables
        .iter()
        .map(|callable| {
            callable
                .type_params
                .iter()
                .filter_map(|entry| entry.split_whitespace().next())
                .map(str::to_owned)
                .collect()
        })
        .collect();
    constrain_receiver_type_params(&mut hir);
    method_expression_arities(&mut hir);
    bind_function_aliases(&mut hir);
    drop_any_conversions(&mut hir);
    drop_package_type_conversions(&mut hir);
    erase_array_lengths(&mut hir);
    body::type_shaped_receivers(&mut hir, &type_params);
    if hir.bindings.iter().any(|binding| {
        matches!(
            binding.source,
            BindingSource::CollectionElem { collection: _ }
        )
    }) {
        body::map_range_keys(root, source, &mut hir);
    }
    evidence::collect(root, source, &mut hir);
    if build_tags::never_builds(source) {
        // The go tool leaves the file out of its package (it is run alone, `go run gen.go`):
        // its functions are visible only to itself, and it never mutates or exports into
        // other files/packages.
        for callable in &mut hir.callables {
            callable.visibility = Visibility::File;
        }
        hir.bindings.retain(|binding| {
            !binding.name.starts_with(hir::GO_PKG_VAR_SET_PREFIX)
                && !binding.name.starts_with(hir::GO_PKG_VAR_SET_IN_PREFIX)
                && !binding.name.starts_with("{export}")
        });
    }
    hir
}

/// Gives the call sites and function references of package-level `var`/`const` initializers
/// (`var conf = cfg.Load()`, the body of `var onExit = func() { cleanup() }`,
/// `RunE: runRoot` in a composite literal) the file's `module_init` initializer as their
/// caller ([`Callable::is_initializer`]): Go runs them when the package is initialized.
///
/// `module_init` spans the first through the last declaration holding one, and is only
/// emitted when one does. The declarations' bindings stay package-scoped.
fn attach_module_init(
    hir: &mut hir::File,
    decls: &[(AstNode<'_>, usize, usize)],
    literals: &[(Span, usize)],
    source: &str,
) {
    if decls.is_empty() {
        return;
    }
    let init = hir.callables.len();
    let mut holding: Vec<Span> = Vec::new();
    for &(decl, first, end) in decls {
        let mut owns = false;
        for call in hir.calls.get_mut(first..end).into_iter().flatten() {
            if call.enclosing_callable.is_none() {
                call.enclosing_callable = Some(init);
                owns = true;
            }
        }
        let before = hir.calls.len();
        body::walk_function_references(decl, source, init, hir);
        // A reference inside a stored function literal is made by that literal's callable.
        for call in hir.calls.get_mut(before..).into_iter().flatten() {
            if let Some(&(_, literal)) = literals.iter().find(|(span, _)| within(call.span, *span))
            {
                call.enclosing_callable = Some(literal);
            } else {
                owns = true;
            }
        }
        if owns {
            holding.push(decl.span());
        }
    }
    let (Some(first), Some(last)) = (holding.first(), holding.last()) else {
        return;
    };
    let span = Span::new(
        first.start_line,
        last.end_line,
        first.start_byte,
        last.end_byte,
    );
    hir.callables.push(Callable::module_init(span));
}

/// Whether `inner` lies within `outer`.
const fn within(inner: Span, outer: Span) -> bool {
    outer.start_byte <= inner.start_byte && inner.end_byte <= outer.end_byte
}

/// Makes each function literal a package-level `var` declaration stores under one name
/// (`var noResync = func() time.Duration { return 0 }`) a function callable of that name: it
/// is fully known code, run when the variable is called, not when the package is initialized.
/// The calls (`calls`) and bindings (from `first_binding`) the walk of `decl` made inside the
/// literal become the callable's, and the variable holds the callable as a function value, so
/// `noResync()` reaches it (only possibly, if the variable is reassigned anywhere). A package
/// never declares a function and a variable of one name. Returns each literal's span with its
/// callable.
fn literal_functions(
    decl: AstNode<'_>,
    source: &str,
    calls: Range<usize>,
    first_binding: usize,
    hir: &mut hir::File,
) -> Vec<(Span, usize)> {
    let ks = kinds();
    let fs = fields();
    let mut specs: Vec<AstNode<'_>> = Vec::new();
    for_each_named_child(decl, |child| {
        if child.kind_id() == ks.var_spec {
            specs.push(child);
        } else if child.kind_id() == ks.var_spec_list {
            for_each_named_child(child, |spec| {
                if spec.kind_id() == ks.var_spec {
                    specs.push(spec);
                }
            });
        } else {
            // Comment.
        }
    });
    let mut literals = Vec::new();
    for spec in specs {
        let mut names: Vec<&str> = Vec::new();
        for_each_named_child(spec, |child| {
            if child.kind_id() == ks.identifier {
                names.push(child.text(source));
            }
        });
        let Some(value_list) = spec.child_by_field_id(fs.value) else {
            continue;
        };
        let mut values: Vec<AstNode<'_>> = Vec::new();
        for_each_named_child(value_list, |child| {
            if child.kind_id() != ks.comment {
                values.push(child);
            }
        });
        if names.len() != values.len() {
            continue;
        }
        for (name, literal) in names.into_iter().zip(values) {
            if name == "_" || literal.kind_id() != ks.func_literal {
                continue;
            }
            let parts = func_parts(literal);
            let params = parts.parameters.map_or_else(Vec::new, |list| {
                extract_params_with_types(list, source, &mut hir.types)
            });
            let return_types = parts.result.map_or_else(Vec::new, |res| {
                extract_return_types_with_types(res, source, &mut hir.types)
            });
            let named_res = named_results_with_types(parts.result, source, &mut hir.types);
            let shape = signature_shape(name, &params);
            let span = literal.span();
            let idx = hir.callables.len();
            hir.callables.push(
                Callable::new(
                    name.to_owned(),
                    CallableKind::Function,
                    None,
                    Vec::new(),
                    params,
                    return_types,
                    span,
                )
                .with_visibility(shape.0)
                .with_arity(shape.1, 0),
            );
            for call in hir.calls.get_mut(calls.clone()).into_iter().flatten() {
                if call.enclosing_callable.is_none() && within(call.span, span) {
                    call.enclosing_callable = Some(idx);
                }
            }
            for binding in hir.bindings.get_mut(first_binding..).into_iter().flatten() {
                if binding.enclosing_callable.is_none() && within(binding.scope_span, span) {
                    binding.enclosing_callable = Some(idx);
                } else if binding.enclosing_callable.is_none()
                    && binding.name == name
                    && binding.source
                        == (BindingSource::FunctionValue {
                            target: "<closure>".to_owned(),
                        })
                {
                    binding.source = BindingSource::FunctionValue {
                        target: name.to_owned(),
                    };
                } else {
                    // Another declaration of the group.
                }
            }
            if let Some(body_node) = parts.body {
                let flow_res = flow::run(body_node, source, idx, hir);
                extract_returned_values(body_node, source, idx, &named_res, &flow_res, hir);
            }
            // Its function references are recorded by [`attach_module_init`], which gives them
            // this callable.
            literals.push((span, idx));
        }
    }
    literals
}

/// Gives the locals of function literals in package-level declarations (the `cmd` and `err`
/// of `var rootCmd = &Command{Run: func(cmd *Command) { err := ... }}`) the file's
/// `module_init` as their callable, which owns the literal's calls: walked without a
/// callable they would be package-level values every function of the package sees. Without
/// a `module_init` the literal has no calls those locals could type, so they are dropped.
///
/// Every package-level declaration is scoped to the whole file; a narrower scope is a
/// literal's (its parameters, its body's blocks).
fn scope_literal_locals(hir: &mut hir::File, file_span: Span) {
    let init = hir
        .callables
        .iter()
        .position(|callable| callable.is_initializer);
    let in_literal =
        |binding: &Binding| binding.enclosing_callable.is_none() && binding.scope_span != file_span;
    match init {
        Some(idx) => hir
            .bindings
            .iter_mut()
            .filter(|binding| in_literal(binding))
            .for_each(|binding| binding.enclosing_callable = Some(idx)),
        None => hir.bindings.retain(|binding| !in_literal(binding)),
    }
}

/// Fixes the argument counts of method expressions called directly (`Point.Scale(p, 2)`,
/// `(*Point).Reset(&p)`) or through a local holding one (`f := Point.Scale; f(p, 2)`), which
/// pass the receiver as an extra first argument, so the core's arity check compares the
/// method's own parameters.
///
/// A call qualified by a name this file declares as a type, and binds to no value visible
/// at the call, is a method expression: its count drops by one. A name the file neither
/// binds nor imports nor declares (a type or a package-level variable of a sibling file),
/// or an imported package's member (`pkg.T.M(..)` or `pkg.Var.M(..)`), may be either, so
/// its call keeps no count.
fn method_expression_arities(hir: &mut hir::File) {
    let imported: Vec<String> = hir
        .imports
        .iter()
        .filter_map(|import| {
            import
                .alias
                .clone()
                .or_else(|| implied_package_name(&import.path))
        })
        .collect();
    let is_word =
        |text: &str| !text.is_empty() && text.chars().all(|ch| ch == '_' || ch.is_alphanumeric());
    // Receivers and parameters are bindings too.
    let visible = |name: &str, owner: Option<usize>, at: Span| {
        hir.bindings.iter().rev().find(|binding| {
            let scope = binding.scope_span;
            binding.name == name
                && (binding.enclosing_callable.is_none()
                    || binding.enclosing_callable == owner
                        && (scope.start_byte..=scope.end_byte).contains(&at.start_byte)
                        && at.end_byte <= scope.end_byte)
        })
    };
    // The count a call whose method is selected from `qualifier` keeps: one less when
    // `qualifier` is a type of this file, none when it may be a type or a value, unchanged
    // (`None`) for a value.
    let selected_from = |written: &str, owner: Option<usize>, at: Span, count: u32| {
        let qualifier = written
            .strip_prefix("(*")
            .and_then(|inner| inner.strip_suffix(')'))
            .unwrap_or(written);
        if let Some((package, member)) = qualifier.split_once('.') {
            return (imported.iter().any(|name| name == package) && is_word(member))
                .then_some(None);
        }
        if !is_word(qualifier)
            || visible(qualifier, owner, at).is_some()
            || imported.iter().any(|name| name == qualifier)
        {
            return None;
        }
        if hir.types.iter().any(|decl| decl.name == qualifier) {
            return Some(Some(count.saturating_sub(1)));
        }
        let declares_value = hir
            .callables
            .iter()
            .any(|callable| callable.owner_type.is_none() && callable.name == qualifier);
        // A call through a same-file function's result is not a method expression.
        (!declares_value).then_some(None)
    };
    let mut adjusted: Vec<(usize, Option<u32>)> = Vec::new();
    for (idx, call) in hir.calls.iter().enumerate() {
        let Some(count) = call.arg_count.filter(|count| *count > 0) else {
            continue;
        };
        if call.function_reference {
            continue;
        }
        let owner = call.enclosing_callable;
        // `Point.Scale(p, 2)`, or `f(p, 2)` through a local `f := Point.Scale` or package
        // variable `var me = Point.Scale`.
        let selector = call.qualifier.as_deref().or_else(|| {
            let binding = visible(&call.callee, owner, call.span)?;
            if let BindingSource::FieldAccess { expr } = &binding.source {
                expr.rsplit_once('.').map(|(operand, _)| operand.trim())
            } else {
                None
            }
        });
        if let Some(fixed) =
            selector.and_then(|operand| selected_from(operand, owner, call.span, count))
        {
            adjusted.push((idx, fixed));
        }
    }
    for (idx, count) in adjusted {
        if let Some(call) = hir.calls.get_mut(idx) {
            call.arg_count = count;
        }
    }
}

/// Turns aliases of a top-level function declared in the same file (`var Show = DefaultShow`,
/// `show := DefaultShow`) into function values, so `Show()` resolves to `DefaultShow`.
///
/// A local alias is skipped when its callable binds the target name itself, since the local
/// then shadows the function.
fn bind_function_aliases(hir: &mut hir::File) {
    let functions: Vec<String> = hir
        .callables
        .iter()
        .filter(|callable| callable.kind == CallableKind::Function && !callable.is_initializer)
        .map(|callable| callable.name.clone())
        .collect();
    let locals: Vec<(Option<usize>, String)> = hir
        .bindings
        .iter()
        .filter(|binding| binding.enclosing_callable.is_some())
        .map(|binding| (binding.enclosing_callable, binding.name.clone()))
        .collect();
    for binding in &mut hir.bindings {
        if binding.name.starts_with(hir::GO_PKG_VAR_SET_IN_PREFIX) {
            continue;
        }
        let BindingSource::Alias { target } = &binding.source else {
            continue;
        };
        let shadowed = binding.enclosing_callable.is_some()
            && locals
                .iter()
                .any(|(owner, name)| *owner == binding.enclosing_callable && name == target);
        if functions.contains(target) && !shadowed {
            binding.source = BindingSource::FunctionValue {
                target: target.clone(),
            };
        }
    }
}

/// Removes `any(x)` "calls": they convert to the predeclared interface type `any`, unless the
/// file declares a function of that name.
fn drop_any_conversions(hir: &mut hir::File) {
    if hir.callables.iter().any(|callable| callable.name == "any") {
        return;
    }
    hir.calls
        .retain(|call| call.qualifier.is_some() || call.callee != "any");
}

/// Keeps the package-level reassignments the body walk recorded (`handler = c` inside a
/// function, with no local of that name in scope: [`BindingSource::FunctionValue`] bindings
/// at package level marked [`PossibleReason::ReassignableBinding`]) only where the value
/// surely is a function, so the variable's other values join its possible targets
/// (`var handler = a` then `func init() { handler = c }`: a call of `handler()` may run
/// either): the file declares the variable as a function value, or the value names a function
/// the file declares. Anything else (`count = n`) may be any variable and is dropped. Each
/// kept one is in scope for the whole file, as a `var` declaration is.
/// Whether `binding` is a package-level hook/reassignment marker (`{set}*`, `{set-in}*`,
/// `{cgo}*`, `{export}*`) preserved unconditionally by [`keep_package_reassignments`].
fn is_pkg_hook_binding(binding: &Binding) -> bool {
    binding.enclosing_callable.is_none()
        && (binding.name.starts_with(hir::GO_PKG_VAR_SET_PREFIX)
            || binding.name.starts_with(hir::GO_PKG_VAR_SET_IN_PREFIX)
            || binding.name.starts_with("{cgo}")
            || binding.name.starts_with("{export}"))
}

/// Keeps package-level reassignments that may target a function variable, plus `{set}*` /
/// `{set-in}*` / `{cgo}*` / `{export}*` bindings, and expands their scope to `file_span`.
fn keep_package_reassignments(hir: &mut hir::File, file_span: Span) {
    let is_reassignment = |binding: &Binding| {
        binding.enclosing_callable.is_none()
            && binding.possible == Some(PossibleReason::ReassignableBinding)
            && !is_pkg_hook_binding(binding)
    };
    let file_functions: Vec<&str> = hir
        .callables
        .iter()
        .filter(|callable| callable.owner_type.is_none() && !callable.is_initializer)
        .map(|callable| callable.name.as_str())
        .collect();
    // A name bound to a value is an alias until [`bind_function_aliases`] sees a function.
    let names_function = |source: &BindingSource| match source {
        BindingSource::FunctionValue { target } | BindingSource::Alias { target } => {
            file_functions.contains(&target.as_str())
        }
        BindingSource::ExplicitType { type_name: _ }
        | BindingSource::FieldAccess { expr: _ }
        | BindingSource::CallReturn {
            expr: _,
            return_index: _,
        }
        | BindingSource::CollectionElem { collection: _ }
        | BindingSource::CollectionKey { collection: _ }
        | BindingSource::Merged { targets: _ }
        | BindingSource::OrFallback {
            declared: _,
            fallback: _,
        }
        | BindingSource::LambdaParam {
            call: _,
            arg_index: _,
            param_index: _,
            declared: _,
        } => false,
    };
    let declared_function_values: Vec<String> = hir
        .bindings
        .iter()
        .filter(|binding| {
            binding.enclosing_callable.is_none()
                && !is_reassignment(binding)
                && !is_pkg_hook_binding(binding)
                && match &binding.source {
                    BindingSource::FunctionValue { target: _ }
                    | BindingSource::FieldAccess { expr: _ } => true,
                    BindingSource::ExplicitType { type_name } => {
                        type_name.trim_start().starts_with("func(")
                    }
                    BindingSource::Alias { target: _ } => names_function(&binding.source),
                    BindingSource::CallReturn {
                        expr: _,
                        return_index: _,
                    }
                    | BindingSource::CollectionElem { collection: _ }
                    | BindingSource::CollectionKey { collection: _ }
                    | BindingSource::Merged { targets: _ }
                    | BindingSource::OrFallback {
                        declared: _,
                        fallback: _,
                    }
                    | BindingSource::LambdaParam {
                        call: _,
                        arg_index: _,
                        param_index: _,
                        declared: _,
                    } => false,
                }
        })
        .map(|binding| binding.name.clone())
        .collect();
    let dropped: Vec<usize> = hir
        .bindings
        .iter()
        .enumerate()
        .filter(|(_, binding)| {
            is_reassignment(binding)
                && !declared_function_values.contains(&binding.name)
                && !names_function(&binding.source)
        })
        .map(|(at, _)| at)
        .collect();
    let mut at = 0_usize;
    hir.bindings.retain(|_| {
        let kept = dropped.binary_search(&at).is_err();
        at = at.saturating_add(1);
        kept
    });
    for binding in &mut hir.bindings {
        if is_reassignment(binding)
            || (binding.enclosing_callable.is_none()
                && (binding.name.starts_with(hir::GO_PKG_VAR_SET_PREFIX)
                    || binding.name.starts_with(hir::GO_PKG_VAR_SET_IN_PREFIX)))
        {
            binding.scope_span = file_span;
        }
    }
}

/// Removes `pkg.T(x)` "calls" that convert to a type `T` of an imported package: a conversion
/// runs no code. Without type information `pkg.T(x)` reads as a call of a function `T`
/// as well, so only what is knowable counts as a type: a standard-library type the library
/// tables list ([`stdlib::is_type`]: `http.HandlerFunc(f)`, `time.Duration(n)`), or a name
/// this file writes in a type position (`func f() pflag.NormalizedName`, a field, a
/// parameter or a declared variable of that type). A package never declares a function and a
/// type of one name, so either proves `pkg.T` a type. Any other `pkg.T(x)` stays a call. A
/// function passed to a conversion (`http.HandlerFunc(fn)`) keeps its own function-reference
/// site. A qualifier a local binding or parameter shadows is no package.
fn drop_package_type_conversions(hir: &mut hir::File) {
    let package_name = |import: &Import| match import.alias.as_deref() {
        Some("_" | ".") => None,
        Some(alias) => Some(alias.to_owned()),
        None => import.path.rsplit('/').next().map(str::to_owned),
    };
    let packages: Vec<(String, &str)> = hir
        .imports
        .iter()
        .filter_map(|import| Some((package_name(import)?, import.path.as_str())))
        .collect();
    if packages.is_empty() {
        return;
    }
    let mut type_texts: Vec<&str> = Vec::new();
    for decl in &hir.types {
        type_texts.extend(decl.fields.iter().map(|field| field.type_name.as_str()));
        for sig in &decl.method_sigs {
            type_texts.extend(sig.param_types.iter().map(String::as_str));
            type_texts.extend(sig.return_types.iter().map(String::as_str));
        }
        type_texts.extend(decl.alias_target.as_deref());
    }
    for callable in &hir.callables {
        type_texts.extend(callable.params.iter().map(|param| param.type_name.as_str()));
        type_texts.extend(callable.return_types.iter().map(String::as_str));
    }
    for binding in &hir.bindings {
        if let BindingSource::ExplicitType { type_name } = &binding.source {
            type_texts.push(type_name);
        }
    }
    let mut written_types: Vec<(&str, &str)> = Vec::new();
    for text in type_texts {
        qualified_names(text, &mut written_types);
    }
    let conversions: Vec<usize> = hir
        .calls
        .iter()
        .enumerate()
        .filter(|(_, call)| {
            let Some(qualifier) = call.qualifier.as_deref() else {
                return false;
            };
            if call.function_reference || call.is_property_access {
                return false;
            }
            let Some(&(_, path)) = packages.iter().find(|(name, _)| name == qualifier) else {
                return false;
            };
            let names_type = (crate::GoAdapter.is_stdlib_import(path)
                && stdlib::is_type(path, &call.callee))
                || written_types.contains(&(qualifier, call.callee.as_str()));
            names_type && !shadows_package(hir, call, qualifier)
        })
        .map(|(at, _)| at)
        .collect();
    let mut converted: Vec<(String, String)> = conversions
        .iter()
        .filter_map(|&at| hir.calls.get(at))
        .filter_map(|call| Some((call.qualifier.clone()?, call.callee.clone())))
        .collect();
    converted.sort_unstable();
    converted.dedup();
    let mut at = 0_usize;
    hir.calls.retain(|_| {
        let kept = conversions.binary_search(&at).is_err();
        at = at.saturating_add(1);
        kept
    });
    type_conversion_values(hir, &converted);
}

/// Spells every conversion `pkg.T(x)` of `converted` that an expression text holds (a
/// binding's value, a call's receiver chain, an argument the core types) as the conversion
/// form `(pkg.T)(_)`: its value has the type `pkg.T` (`hf := http.HandlerFunc(f);
/// hf.ServeHTTP(..)` calls `net/http.HandlerFunc.ServeHTTP`, `time.Duration(n).Seconds()`
/// `time.Duration.Seconds`), where the dropped call would leave a value nothing produces. A
/// text at a place where a local or parameter shadows the package keeps its spelling.
fn type_conversion_values(hir: &mut hir::File, converted: &[(String, String)]) {
    if converted.is_empty() {
        return;
    }
    let shadowed = |file: &hir::File, owner: Option<usize>, at: u32| {
        converted
            .iter()
            .any(|(package, _)| shadows_package_at(file, owner, at, package))
    };
    let mut binding_rewrites: Vec<(usize, BindingSource)> = Vec::new();
    for (idx, binding) in hir.bindings.iter().enumerate() {
        let mut source = binding.source.clone();
        if rewrite_binding_source(&mut source, converted)
            && !shadowed(hir, binding.enclosing_callable, binding.span.start_byte)
        {
            binding_rewrites.push((idx, source));
        }
    }
    for (idx, source) in binding_rewrites {
        if let Some(binding) = hir.bindings.get_mut(idx) {
            binding.source = source;
        }
    }
    let mut call_rewrites: Vec<(usize, Option<String>, Vec<Option<String>>)> = Vec::new();
    for (idx, call) in hir.calls.iter().enumerate() {
        let qualifier = call
            .qualifier
            .as_deref()
            .and_then(|text| rewrite_conversions(text, converted));
        let mut arg_types = call.arg_types.clone();
        let mut args_changed = false;
        for text in arg_types.iter_mut().flatten() {
            if let Some(rewritten) = rewrite_conversions(text, converted) {
                *text = rewritten;
                args_changed = true;
            }
        }
        if (qualifier.is_some() || args_changed)
            && !shadowed(hir, call.enclosing_callable, call.span.start_byte)
        {
            call_rewrites.push((idx, qualifier, arg_types));
        }
    }
    for (idx, qualifier, arg_types) in call_rewrites {
        if let Some(call) = hir.calls.get_mut(idx) {
            if qualifier.is_some() {
                call.qualifier = qualifier;
            }
            call.arg_types = arg_types;
        }
    }
}

/// Applies [`rewrite_conversions`] to every expression text of `source`; whether any changed.
fn rewrite_binding_source(source: &mut BindingSource, converted: &[(String, String)]) -> bool {
    let rewrite = |text: &mut String| {
        rewrite_conversions(text, converted).is_some_and(|rewritten| {
            *text = rewritten;
            true
        })
    };
    match source {
        BindingSource::CallReturn {
            expr,
            return_index: _,
        }
        | BindingSource::FieldAccess { expr } => rewrite(expr),
        BindingSource::CollectionElem { collection }
        | BindingSource::CollectionKey { collection } => rewrite(collection),
        BindingSource::Merged { targets } => {
            let mut changed = false;
            for target in targets {
                changed |= rewrite(target);
            }
            changed
        }
        BindingSource::OrFallback {
            declared: _,
            fallback,
        } => rewrite_binding_source(fallback, converted),
        BindingSource::ExplicitType { type_name: _ }
        | BindingSource::Alias { target: _ }
        | BindingSource::FunctionValue { target: _ }
        | BindingSource::LambdaParam {
            call: _,
            arg_index: _,
            param_index: _,
            declared: _,
        } => false,
    }
}

/// `text` with every `pkg.T(args)` of `converted` (not itself selected from a value, as in
/// `x.pkg.T(..)`) spelled `(pkg.T)(_)`, or `None` when it holds none.
fn rewrite_conversions(text: &str, converted: &[(String, String)]) -> Option<String> {
    let is_word = |byte: u8| byte.is_ascii_alphanumeric() || byte == b'_';
    let bytes = text.as_bytes();
    let mut out = String::with_capacity(text.len());
    let mut copied = 0_usize;
    let mut at = 0_usize;
    let mut changed = false;
    while at < bytes.len() {
        let starts_word = at
            .checked_sub(1)
            .and_then(|before| bytes.get(before))
            .is_none_or(|&byte| !is_word(byte) && byte != b'.');
        let rest = text.get(at..).unwrap_or_default();
        let head = starts_word
            .then(|| {
                converted.iter().find_map(|(package, name)| {
                    let after = rest
                        .strip_prefix(package.as_str())?
                        .strip_prefix('.')?
                        .strip_prefix(name.as_str())?;
                    after
                        .starts_with('(')
                        .then(|| rest.len().saturating_sub(after.len()))
                        .map(|len| (len, package, name))
                })
            })
            .flatten();
        let Some((head_len, package, name)) = head else {
            at = at.saturating_add(1);
            continue;
        };
        let open = at.saturating_add(head_len);
        let Some(close) = matching_paren(text, open) else {
            break;
        };
        out.push_str(text.get(copied..at).unwrap_or_default());
        for piece in ["(", package.as_str(), ".", name.as_str(), ")(_)"] {
            out.push_str(piece);
        }
        copied = close.saturating_add(1);
        at = copied;
        changed = true;
    }
    changed.then(|| {
        out.push_str(text.get(copied..).unwrap_or_default());
        out
    })
}

/// The byte offset of the `)` closing the `(` at `open` in `text`.
fn matching_paren(text: &str, open: usize) -> Option<usize> {
    let mut depth = 0_usize;
    for (offset, byte) in text.as_bytes().get(open..)?.iter().enumerate() {
        match byte {
            b'(' => depth = depth.saturating_add(1),
            b')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(open.saturating_add(offset));
                }
            }
            _ => {}
        }
    }
    None
}

/// Every `pkg.Name` a type text names (`map[string]*pflag.Flag` -> `("pflag", "Flag")`).
fn qualified_names<'text>(text: &'text str, out: &mut Vec<(&'text str, &'text str)>) {
    let is_word = |byte: u8| byte.is_ascii_alphanumeric() || byte == b'_';
    let bytes = text.as_bytes();
    let mut start = 0_usize;
    while start < bytes.len() {
        let end = bytes
            .get(start..)
            .and_then(|rest| rest.iter().position(|&byte| !is_word(byte)))
            .map_or(bytes.len(), |len| start.saturating_add(len));
        let preceded_by_dot = start
            .checked_sub(1)
            .and_then(|before| bytes.get(before))
            .is_some_and(|&byte| byte == b'.');
        if end > start
            && !preceded_by_dot
            && bytes.get(end) == Some(&b'.')
            && let (Some(pkg), Some(rest)) =
                (text.get(start..end), text.get(end.saturating_add(1)..))
        {
            let name_len = rest.bytes().take_while(|&byte| is_word(byte)).count();
            if let Some(name) = rest.get(..name_len)
                && name.starts_with(|ch: char| ch.is_ascii_uppercase())
            {
                out.push((pkg, name));
            }
        }
        start = end.saturating_add(1);
    }
}

/// Whether a local binding or a parameter of the enclosing callable named `name` is in scope
/// at `call`, so `name.X(..)` is a call on that value, not on a package.
fn shadows_package(hir: &hir::File, call: &hir::CallSite, name: &str) -> bool {
    shadows_package_at(hir, call.enclosing_callable, call.span.start_byte, name)
}

/// Whether a local binding or a parameter of the callable `owner` named `name` is in scope at
/// the byte offset `at`.
fn shadows_package_at(hir: &hir::File, owner: Option<usize>, at: u32, name: &str) -> bool {
    hir.bindings.iter().any(|binding| {
        binding.name == name
            && binding.scope_span.start_byte <= at
            && at < binding.scope_span.end_byte
    }) || owner
        .and_then(|idx| hir.callables.get(idx))
        .is_some_and(|callable| {
            callable
                .params
                .iter()
                .any(|param| param.name.as_deref() == Some(name))
        })
}

/// Rewrites every array type `[N]T` in the file's type strings to the slice type `[]T`.
///
/// The length is a constant expression (`[ntCatchAll + 1]nodes`) the core cannot read as a
/// type; element access is the same for arrays and slices.
fn erase_array_lengths(hir: &mut hir::File) {
    for decl in &mut hir.types {
        for field in &mut decl.fields {
            erase_in(&mut field.type_name);
        }
        for sig in &mut decl.method_sigs {
            sig.param_types.iter_mut().for_each(erase_in);
            sig.return_types.iter_mut().for_each(erase_in);
        }
        if let Some(target) = decl.alias_target.as_mut() {
            erase_in(target);
        }
    }
    for callable in &mut hir.callables {
        for param in &mut callable.params {
            erase_in(&mut param.type_name);
        }
        callable.return_types.iter_mut().for_each(erase_in);
    }
    for binding in &mut hir.bindings {
        if let BindingSource::ExplicitType { type_name } = &mut binding.source {
            erase_in(type_name);
        }
    }
}

/// Replaces `text` with [`slice_type`] of it when that differs, drops the parameter names
/// of function types in it (see [`unnamed_func_types`]), and spells the empty interface
/// `any` (see [`empty_interfaces_as_any`]).
fn erase_in(text: &mut String) {
    if text.contains('[') {
        *text = slice_type(text);
    }
    if text.contains("func(") {
        *text = unnamed_func_types(text);
    }
    if text.contains("interface") {
        *text = empty_interfaces_as_any(text);
    }
}

/// Returns `text` with every empty interface type (`interface{}`, `interface { }`) spelled
/// `any`, the predeclared alias it is identical to, so signatures compare equal whichever
/// spelling they use.
fn empty_interfaces_as_any(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(at) = rest.find("interface") {
        let (before, from) = rest.split_at(at);
        out.push_str(before);
        let after = from.get("interface".len()..).unwrap_or_default();
        let starts_word = !before
            .chars()
            .next_back()
            .is_some_and(|ch| ch.is_alphanumeric() || ch == '_' || ch == '.');
        let body = after.trim_start();
        let empty = body
            .strip_prefix('{')
            .map(str::trim_start)
            .and_then(|inner| inner.strip_prefix('}'));
        match empty {
            Some(tail) if starts_word => {
                out.push_str("any");
                rest = tail;
            }
            _ => {
                out.push_str("interface");
                rest = after;
            }
        }
    }
    out.push_str(rest);
    out
}

/// Returns `text` with every function type's parameter and result names dropped
/// (`func(rpc RPC) (n int, err error)` -> `func(RPC) (int, error)`), since names are not part
/// of a Go function type's identity.
pub(crate) fn unnamed_func_types(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(at) = rest.find("func(") {
        let opens_type = !rest
            .get(..at)
            .and_then(|before| before.chars().next_back())
            .is_some_and(|ch| ch.is_alphanumeric() || ch == '_');
        let (head, tail) = rest.split_at(at.saturating_add("func".len()));
        out.push_str(head);
        let Some((params, after)) = split_group(tail) else {
            out.push_str(tail);
            return out;
        };
        if !opens_type {
            out.push_str(&params_text(params, false));
            rest = after;
            continue;
        }
        out.push_str(&params_text(params, true));
        let results_start = after.len().saturating_sub(after.trim_start().len());
        if let Some(group) = after
            .get(results_start..)
            .filter(|rem| rem.starts_with('('))
            && let Some((results, after_results)) = split_group(group)
        {
            out.push_str(after.get(..results_start).unwrap_or_default());
            out.push_str(&params_text(results, true));
            rest = after_results;
        } else {
            rest = after;
        }
    }
    out.push_str(rest);
    out
}

/// The result types of a function type (`func(int) (*T, error)` -> `["*T", "error"]`,
/// `func()` -> `[]`), names dropped, or `None` when `text` is not a function type.
pub(crate) fn func_results(text: &str) -> Option<Vec<String>> {
    let (_, tail) = split_group(text.trim().strip_prefix("func")?)?;
    let after = tail.trim();
    if after.is_empty() {
        return Some(Vec::new());
    }
    if after.starts_with('(') {
        let (results, rest) = split_group(after)?;
        if !rest.trim().is_empty() {
            return None;
        }
        let unnamed = params_text(results, true);
        let inner = unnamed.strip_prefix('(')?.strip_suffix(')')?;
        return Some(
            split_commas(inner)
                .into_iter()
                .map(|piece| piece.trim().to_owned())
                .collect(),
        );
    }
    Some(vec![after.to_owned()])
}

/// Splits `(...)rest` into the text inside the balanced parentheses and `rest`.
pub(crate) fn split_group(text: &str) -> Option<(&str, &str)> {
    let mut depth = 0_usize;
    for (offset, ch) in text.char_indices() {
        match ch {
            '(' | '[' | '{' => depth = depth.saturating_add(1),
            ')' | ']' | '}' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some((text.get(1..offset)?, text.get(offset.saturating_add(1)..)?));
                }
            }
            _ => {}
        }
    }
    None
}

/// Renders a parenthesized parameter list with its names dropped when `strip` holds (nested
/// function types are normalized either way). Go names either every parameter or none, and
/// `a, b T` gives both names the type `T`.
fn params_text(params: &str, strip: bool) -> String {
    let pieces = split_commas(params);
    let named = strip && pieces.iter().any(|piece| param_name_split(piece).is_some());
    let mut types: Vec<String> = Vec::with_capacity(pieces.len());
    let mut pending = 0_usize;
    for piece in &pieces {
        if !named {
            types.push(unnamed_func_types(piece.trim()));
            continue;
        }
        match param_name_split(piece) {
            Some(raw_type) => {
                let ty = unnamed_func_types(raw_type);
                types.extend(iter::repeat_n(ty, pending.saturating_add(1)));
                pending = 0;
            }
            None => pending = pending.saturating_add(1),
        }
    }
    format!("({})", types.join(", "))
}

/// The type of a `name Type` parameter, or `None` when the piece is a bare type or name.
fn param_name_split(piece: &str) -> Option<&str> {
    let (name, ty) = piece.trim().split_once(char::is_whitespace)?;
    let is_name = name
        .chars()
        .next()
        .is_some_and(|first| first.is_alphabetic() || first == '_')
        && name.chars().all(|ch| ch.is_alphanumeric() || ch == '_')
        && !matches!(name, "chan" | "func" | "map" | "struct" | "interface");
    (is_name && !ty.trim().is_empty()).then(|| ty.trim())
}

/// Splits `text` at the commas outside any brackets.
fn split_commas(text: &str) -> Vec<&str> {
    let mut pieces = Vec::new();
    let mut depth = 0_usize;
    let mut start = 0_usize;
    for (offset, ch) in text.char_indices() {
        match ch {
            '(' | '[' | '{' => depth = depth.saturating_add(1),
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                pieces.push(text.get(start..offset).unwrap_or_default());
                start = offset.saturating_add(1);
            }
            _ => {}
        }
    }
    let last = text.get(start..).unwrap_or_default();
    if !last.trim().is_empty() || !pieces.is_empty() {
        pieces.push(last);
    }
    pieces
}

/// Returns `text` with the length of every array type erased (`*[4]T` -> `*[]T`).
///
/// A `[` that follows an identifier character or `.` opens a map key or type arguments
/// (`map[K]V`, `Set[T]`) and is kept; any other `[` opens an array or slice type.
fn slice_type(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars();
    let mut prev: Option<char> = None;
    while let Some(ch) = chars.next() {
        let opens_array =
            ch == '[' && !prev.is_some_and(|before| before.is_alphanumeric() || before == '_');
        if !opens_array {
            out.push(ch);
            prev = Some(ch);
            continue;
        }
        let mut depth = 1_usize;
        for inner in chars.by_ref() {
            match inner {
                '[' => depth = depth.saturating_add(1),
                ']' => depth = depth.saturating_sub(1),
                _ => {}
            }
            if depth == 0 {
                break;
            }
        }
        out.push_str("[]");
        prev = Some(']');
    }
    out
}

/// Flattens the method sets of standard-library interfaces embedded in this file's interfaces
/// (`type BlockDevice interface { io.ReaderAt; io.WriterAt; Close() error }`).
///
/// The core cannot see external method sets and would otherwise treat `io.ReaderAt` as no
/// requirement at all, so any type with a `Close` method would "implement" `BlockDevice`. An
/// embedded standard-library interface missing from [`stdlib::interface_members`] adds an
/// unsatisfiable requirement (a method named `pkg.Name`), so no structural implementation is
/// claimed for it.
///
/// `net/http` interfaces stay unexpanded: their implementations are mostly wrappers that embed
/// the interface (`struct { http.ResponseWriter; ... }`), whose promoted methods the core
/// cannot see either, so a flattened requirement would only drop true implementations.
fn expand_stdlib_embeds(hir: &mut hir::File) {
    let imports = &hir.imports;
    for iface in &mut hir.types {
        if iface.kind != TypeKind::Interface {
            continue;
        }
        let mut methods: Vec<String> = Vec::new();
        let mut sigs: Vec<MethodSig> = Vec::new();
        for field in iface.fields.iter().filter(|field| field.name.is_none()) {
            let Some((qualifier, name)) = field.type_name.trim().split_once('.') else {
                continue;
            };
            let is_ident = |text: &str| {
                !text.is_empty() && text.chars().all(|ch| ch.is_alphanumeric() || ch == '_')
            };
            if !is_ident(qualifier) || !is_ident(name) {
                continue;
            }
            let Some(path) = imports
                .iter()
                .find(|import| {
                    import
                        .alias
                        .as_deref()
                        .or_else(|| import.path.rsplit('/').next())
                        == Some(qualifier)
                })
                .map(|import| import.path.as_str())
            else {
                continue;
            };
            let first_segment = path.split('/').next().unwrap_or(path);
            if first_segment.contains('.') || path == "net/http" {
                continue;
            }
            let (canon_path, canon_name) = stdlib::alias_of(path, name).unwrap_or((path, name));
            let Some(members) = stdlib::interface_members(canon_path, canon_name) else {
                methods.push(format!("{qualifier}.{name}"));
                sigs.push(MethodSig::new(format!("{qualifier}.{name}"), Vec::new()));
                continue;
            };
            for (method, params, results) in members {
                if iface
                    .methods
                    .iter()
                    .any(|known_method| known_method == method)
                    || methods.iter().any(|known_method| known_method == method)
                {
                    continue;
                }
                methods.push((*method).to_owned());
                sigs.push(
                    MethodSig::new(
                        (*method).to_owned(),
                        params.iter().map(|param| (*param).to_owned()).collect(),
                    )
                    .with_return_types(results.iter().map(|ty| (*ty).to_owned()).collect()),
                );
            }
        }
        iface.methods.extend(methods);
        iface.method_sigs.extend(sigs);
    }
}

/// Returns the name part of a type parameter entry (`"T"` for `"T Item"`).
fn param_name(entry: &str) -> &str {
    entry.split_whitespace().next().unwrap_or(entry)
}

/// Returns the names of type parameter entries (`["K", "V"]` for `["K comparable", "V Item"]`).
fn param_names(entries: &[String]) -> Vec<String> {
    entries
        .iter()
        .map(|entry| param_name(entry).to_owned())
        .collect()
}

/// Gives each method of a generic type declared in this file its receiver's type parameters
/// with the constraints the type declares for them, by position (`func (s *Set[E]) ...` on
/// `type Set[T Item] ...` gets `["E Item"]`), so receivers typed as a type parameter stand for
/// its constraint. Methods whose receiver declares no constrained parameter keep none: the
/// core then falls back to the owner type's own (same-named) parameters.
fn constrain_receiver_type_params(hir: &mut hir::File) {
    for callable in &mut hir.callables {
        if callable.kind != CallableKind::Method || callable.type_params.is_empty() {
            continue;
        }
        let receiver_names = mem::take(&mut callable.type_params);
        let Some(owner) = callable.owner_type.as_deref().and_then(|owner| {
            hir.types
                .iter()
                .find(|ty| ty.name == owner && ty.type_params.len() == receiver_names.len())
        }) else {
            continue;
        };
        let constrained: Vec<String> = receiver_names
            .iter()
            .zip(&owner.type_params)
            .map(|(name, entry)| {
                let constraint = entry
                    .split_once(char::is_whitespace)
                    .map(|(_, constraint)| constraint.trim());
                constraint.map_or_else(|| name.clone(), |bound| format!("{name} {bound}"))
            })
            .collect();
        if constrained
            .iter()
            .zip(&receiver_names)
            .any(|(entry, name)| entry != name)
        {
            callable.type_params = constrained;
        }
    }
}

/// Returns the bare name of an embedded interface element declared in this package
/// (`Decoder[T, U]` -> `Decoder`), or `None` for qualified (`io.Closer`) or composite elements.
fn local_embedded_name(type_text: &str) -> Option<&str> {
    let base = type_text.split('[').next().unwrap_or(type_text).trim();
    let is_ident = !base.is_empty() && base.chars().all(|ch| ch.is_alphanumeric() || ch == '_');
    is_ident.then_some(base)
}

/// Returns `true` if any identifier token of `type_text` is one of `type_params`.
fn mentions_type_param(type_text: &str, type_params: &[String]) -> bool {
    type_text
        .split(|ch: char| !(ch.is_alphanumeric() || ch == '_'))
        .any(|token| type_params.iter().any(|param| param == token))
}

/// Methods and signatures to flatten into the interface at an index.
type InterfaceAddition = (usize, Vec<String>, Vec<MethodSig>);

/// Splits the type arguments of an instantiated name (`Decoder[T, []U]` -> `["T", "[]U"]`) at
/// top-level commas; a name without arguments has none.
fn type_arg_texts(type_text: &str) -> Vec<String> {
    let Some(open) = type_text.find('[') else {
        return Vec::new();
    };
    let Some(inner) = type_text
        .get(open.saturating_add(1)..)
        .and_then(|rest| rest.strip_suffix(']'))
    else {
        return Vec::new();
    };
    let mut args = Vec::new();
    let mut depth = 0_usize;
    let mut start = 0_usize;
    for (offset, ch) in inner.char_indices() {
        match ch {
            '(' | '[' | '{' => depth = depth.saturating_add(1),
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                args.extend(inner.get(start..offset).map(|arg| arg.trim().to_owned()));
                start = offset.saturating_add(1);
            }
            _ => {}
        }
    }
    args.extend(inner.get(start..).map(|arg| arg.trim().to_owned()));
    args.retain(|arg| !arg.is_empty());
    args
}

/// Replaces each identifier token of `type_text` that names a type parameter with its argument.
fn substitute_type_params(type_text: &str, names: &[String], args: &[String]) -> String {
    let substitute = |token: &str| -> String {
        names
            .iter()
            .position(|name| name == token)
            .and_then(|pos| args.get(pos))
            .map_or_else(|| token.to_owned(), Clone::clone)
    };
    let mut out = String::with_capacity(type_text.len());
    let mut start = 0_usize;
    for (offset, ch) in type_text.char_indices() {
        if !(ch.is_alphanumeric() || ch == '_') {
            out.push_str(&substitute(
                type_text.get(start..offset).unwrap_or_default(),
            ));
            out.push(ch);
            start = offset.saturating_add(ch.len_utf8());
        }
    }
    out.push_str(&substitute(type_text.get(start..).unwrap_or_default()));
    out
}

/// The signatures an interface takes from an embedded interface, in the embedder's terms: the
/// embedded interface's type parameters become the embedding's type arguments
/// (`Coder[T] interface { Decoder[[]T] }` reads `Decode(in []T)`). When the arguments do not
/// line up with the parameters, signatures that mention a parameter keep only their name.
fn embedded_sigs(sigs: &[MethodSig], type_params: &[String], embed_text: &str) -> Vec<MethodSig> {
    let names = param_names(type_params);
    let args = type_arg_texts(embed_text);
    sigs.iter()
        .map(|original| {
            let mut sig = original.clone();
            if names.is_empty() {
                return sig;
            }
            if args.len() == names.len() {
                for ty in &mut sig.param_types {
                    *ty = substitute_type_params(ty, &names, &args);
                }
                return sig;
            }
            if sig
                .param_types
                .iter()
                .any(|ty| mentions_type_param(ty, &names))
            {
                sig.param_types.clear();
            }
            sig
        })
        .collect()
}

/// Completes the method sets of interfaces declared in this file.
///
/// - Methods of embedded interfaces declared in the same file are flattened in
///   (`type Coder[T, U] interface { Decoder[T, U]; Encoder[T, U] }`), so interfaces that
///   only embed others still get implementations and dynamic-dispatch edges. Their
///   signatures are rewritten in the embedder's type arguments (see [`embedded_sigs`]).
/// - Parameter types that mention the interface's own type parameters are kept: the core
///   binds each type parameter to one consistent substitution when it checks an implementer.
/// - Every method gets a signature; one the source does not spell has no parameter types.
fn complete_interfaces(types: &mut [TypeDecl]) {
    for _ in 0_u8..4_u8 {
        let mut additions: Vec<InterfaceAddition> = Vec::new();
        for (idx, iface) in types.iter().enumerate() {
            if iface.kind != TypeKind::Interface {
                continue;
            }
            let mut new_methods = Vec::new();
            let mut new_sigs = Vec::new();
            for field in iface.fields.iter().filter(|field| field.name.is_none()) {
                let Some(base) = local_embedded_name(&field.type_name) else {
                    continue;
                };
                let Some(src) = types.iter().find(|ty| {
                    ty.kind == TypeKind::Interface && ty.name == base && ty.name != iface.name
                }) else {
                    continue;
                };
                let sigs = embedded_sigs(&src.method_sigs, &src.type_params, &field.type_name);
                for method in &src.methods {
                    if !iface.methods.contains(method) && !new_methods.contains(method) {
                        new_methods.push(method.clone());
                        new_sigs.extend(sigs.iter().filter(|sig| &sig.name == method).cloned());
                    }
                }
            }
            if !new_methods.is_empty() {
                additions.push((idx, new_methods, new_sigs));
            }
        }
        if additions.is_empty() {
            break;
        }
        for (idx, methods, sigs) in additions {
            if let Some(iface) = types.get_mut(idx) {
                iface.methods.extend(methods);
                iface.method_sigs.extend(sigs);
            }
        }
    }

    for iface in types.iter_mut() {
        if iface.kind != TypeKind::Interface {
            continue;
        }
        for method in &iface.methods {
            if !iface.method_sigs.iter().any(|sig| &sig.name == method) {
                iface
                    .method_sigs
                    .push(MethodSig::new(method.clone(), Vec::new()));
            }
        }
    }
}

/// Extracts the package identifier from a `package_clause`.
fn extract_package(node: AstNode<'_>, source: &str) -> Option<String> {
    let pkg_ident = kinds().package_identifier;
    let mut pkg = None;
    for_each_named_child(node, |child| {
        if pkg.is_none() && child.kind_id() == pkg_ident {
            pkg = Some(child.text(source).to_owned());
        }
    });
    pkg
}

/// Extracts single or grouped `import_spec` nodes from an `import_declaration`.
fn extract_imports(node: AstNode<'_>, source: &str, out: &mut Vec<Import>) {
    let ks = kinds();
    for_each_named_child(node, |child| {
        let kind_id = child.kind_id();
        if kind_id == ks.import_spec {
            if let Some(import) = extract_import_spec(child, source) {
                out.push(import);
            }
        } else if kind_id == ks.import_spec_list {
            for_each_named_child(child, |spec| {
                if spec.kind_id() == ks.import_spec
                    && let Some(import) = extract_import_spec(spec, source)
                {
                    out.push(import);
                }
            });
        } else {
            // Comment or other child.
        }
    });
}

/// Extracts one `import_spec` node (`import [alias] "path"`).
fn extract_import_spec(node: AstNode<'_>, source: &str) -> Option<Import> {
    let fs = fields();
    let (path_opt, name_opt) = two_fields(node, fs.path, fs.name);
    let path_node = path_opt?;
    let raw_path = path_node.text(source);
    let path = raw_path
        .trim_matches(|ch| ch == '"' || ch == '`')
        .to_owned();
    let alias_text = name_opt.map(|name| name.text(source).to_owned());
    let is_glob = alias_text.as_deref() == Some(".");
    let alias = if is_glob {
        None
    } else {
        alias_text.or_else(|| implied_package_name(&path))
    };

    Some(Import::new(path, None, alias, is_glob, node.span()))
}

/// Declares each method an interface of the `type_declaration` lists itself as a bodyless
/// method of the interface: the declaration node that calls on the interface reach.
fn declare_interface_methods(node: AstNode<'_>, source: &str, hir: &mut hir::File) {
    let ks = kinds();
    let fs = fields();
    for_each_named_child(node, |spec| {
        if spec.kind_id() != ks.type_spec {
            return;
        }
        let (Some(name), Some(iface)) = two_fields(spec, fs.name, fs.type_) else {
            return;
        };
        if iface.kind_id() != ks.interface_type {
            return;
        }
        let owner_name = name.text(source);
        for_each_named_child(iface, |elem| {
            if elem.kind_id() != ks.method_elem {
                return;
            }
            let (Some(method_name), params_opt, result_opt) =
                three_fields(elem, fs.name, fs.parameters, fs.result)
            else {
                return;
            };
            let method = method_name.text(source).to_owned();
            let params = params_opt.map_or_else(Vec::new, |list| {
                extract_params_with_types(list, source, &mut hir.types)
            });
            let return_types = result_opt.map_or_else(Vec::new, |res| {
                extract_return_types_with_types(res, source, &mut hir.types)
            });
            let shape = signature_shape(&method, &params);
            hir.callables.push(
                Callable::new(
                    method,
                    CallableKind::Method,
                    Some(owner_name.to_owned()),
                    Vec::new(),
                    params,
                    return_types,
                    elem.span(),
                )
                .with_visibility(shape.0)
                .with_arity(shape.1, 0)
                .with_body(false),
            );
        });
    });
}

/// Extracts all `type_spec` and `type_alias` entries from a `type_declaration`.
pub(crate) fn extract_type_decl(node: AstNode<'_>, source: &str, out: &mut Vec<TypeDecl>) {
    let ks = kinds();
    for_each_named_child(node, |child| {
        let kind_id = child.kind_id();
        if kind_id == ks.type_spec || kind_id == ks.type_alias {
            extract_type_spec(child, source, out);
        }
    });
}

/// Extracts a single `type_spec` or `type_alias` into a [`TypeDecl`], plus one synthetic
/// struct per anonymous struct-typed field (see [`extract_struct_fields`]).
fn extract_type_spec(node: AstNode<'_>, source: &str, out: &mut Vec<TypeDecl>) {
    let ks = kinds();
    let fs = fields();
    let (name_opt, type_opt, type_params_opt) =
        three_fields(node, fs.name, fs.type_, fs.type_parameters);
    let Some(name) = name_opt.map(|name_node| name_node.text(source).to_owned()) else {
        return;
    };
    let Some(type_node) = type_opt else {
        return;
    };
    let type_params =
        type_params_opt.map_or_else(Vec::new, |list| extract_type_params(list, source));
    let decl_span = node.span();

    let type_kind = type_node.kind_id();
    let mut decl = if type_kind == ks.struct_type {
        let fields = extract_struct_fields(type_node, source, &name, out);
        TypeDecl::new(
            name,
            TypeKind::Struct,
            type_params,
            fields,
            Vec::new(),
            None,
            decl_span,
        )
    } else if type_kind == ks.interface_type {
        let (fields, methods, method_sigs) = extract_interface_members(type_node, source);
        TypeDecl::new(
            name,
            TypeKind::Interface,
            type_params,
            fields,
            methods,
            None,
            decl_span,
        )
        .with_method_sigs(method_sigs)
    } else {
        let mut fields = Vec::new();
        push_component_fields(type_node, source, &name, decl_span, &mut fields);
        // `type ID = string` names `string` itself; `type ID string` defines a new type.
        if node.kind_id() == ks.type_alias {
            fields.push(Field::new(
                Some(hir::TRANSPARENT_ALIAS_FIELD.to_owned()),
                String::new(),
                decl_span,
            ));
        }
        TypeDecl::new(
            name,
            TypeKind::Alias,
            type_params,
            fields,
            Vec::new(),
            Some(type_node.text(source).to_owned()),
            decl_span,
        )
    };
    if let Some(list) = type_params_opt {
        push_constraint_fields(list, source, decl_span, &mut decl.fields);
    }
    let generic_names = param_names(&decl.type_params);
    decl.fields.retain(|field| {
        !(field
            .name
            .as_deref()
            .is_some_and(|field_name| field_name.contains('#'))
            && generic_names.contains(&field.type_name))
    });
    out.push(decl);
}

/// Name of the synthetic struct emitted for the anonymous struct type of `owner.field`.
///
/// Uses `__` instead of `.` because the core strips everything up to the last `.` when
/// normalizing type names.
fn anon_struct_name(owner: &str, field: &str) -> String {
    format!("{owner}__{field}")
}

/// Extracts `struct_node` into a synthetic [`TypeDecl`] named `synth_name` and appends it to
/// `out` (recursively synthesizing nested anonymous struct fields).
pub(crate) fn synthesize_anon_struct(
    struct_node: AstNode<'_>,
    source: &str,
    synth_name: String,
    out: &mut Vec<TypeDecl>,
) {
    if out.iter().any(|decl| decl.name == synth_name) {
        return;
    }
    let inner_fields = extract_struct_fields(struct_node, source, &synth_name, out);
    out.push(TypeDecl::new(
        synth_name,
        TypeKind::Struct,
        Vec::new(),
        inner_fields,
        Vec::new(),
        None,
        struct_node.span(),
    ));
}

/// If `type_node` is an anonymous `struct { ... }` or `*struct { ... }` (optionally
/// parenthesized), synthesizes `__anon_<start_byte>` into `out` and returns `Some` of its
/// type spelling (`__anon_<byte>` or `*__anon_<byte>`).
pub(crate) fn anon_struct_type_text(
    type_node: AstNode<'_>,
    source: &str,
    out: &mut Vec<TypeDecl>,
) -> Option<String> {
    let ks = kinds();
    let mut node = type_node;
    while node.kind_id() == ks.parenthesized_type {
        node = node.named_child(0)?;
    }
    let (struct_node, pointer) = if node.kind_id() == ks.struct_type {
        (node, "")
    } else if node.kind_id() == ks.pointer_type {
        let inner = node.named_child(0)?;
        if inner.kind_id() != ks.struct_type {
            return None;
        }
        (inner, "*")
    } else {
        return None;
    };
    let synth_name = format!("__anon_{}", struct_node.start_byte());
    synthesize_anon_struct(struct_node, source, synth_name.clone(), out);
    Some(format!("{pointer}{synth_name}"))
}

/// Extracts named and embedded fields from a `struct_type`.
///
/// A named field whose type is an anonymous struct (`mu struct { sync.Mutex; n int }`, or a
/// pointer to one) gets a synthetic [`TypeDecl`] named `Owner__field` pushed onto `synth`, and
/// the field's type refers to it, so receiver chains like `d.mu.versions.Apply()` stay typed.
fn extract_struct_fields(
    struct_node: AstNode<'_>,
    source: &str,
    owner: &str,
    synth: &mut Vec<TypeDecl>,
) -> Vec<Field> {
    let ks = kinds();
    let fs = fields();
    let mut fields_out = Vec::new();
    let Some(list) = struct_node.named_child(0) else {
        return fields_out;
    };

    for_each_named_child(list, |decl| {
        if decl.kind_id() != ks.field_declaration {
            return;
        }
        let Some(type_node) = decl.child_by_field_id(fs.type_) else {
            return;
        };
        let type_name = type_node.text(source).to_owned();
        let mut names = Vec::new();

        for_each_named_child(decl, |child| {
            if child.kind_id() == ks.field_identifier {
                names.push(child.text(source).to_owned());
            }
        });

        let decl_span = decl.span();
        if names.is_empty() {
            // Generic arguments of an embedded type (`BlobAccess[chunk.Mapping]`) are type refs
            // too. The base name keeps the synthetic `Base#k` names apart from named fields.
            let base = type_name
                .split('[')
                .next()
                .unwrap_or(&type_name)
                .rsplit(['.', '*'])
                .next()
                .unwrap_or_default()
                .trim()
                .to_owned();
            fields_out.push(Field::new(None, type_name, decl_span));
            push_component_fields(type_node, source, &base, decl_span, &mut fields_out);
        } else {
            let type_kind = type_node.kind_id();
            let (anon_struct, pointer) = if type_kind == ks.struct_type {
                (Some(type_node), "")
            } else if type_kind == ks.pointer_type {
                (
                    type_node
                        .named_child(0)
                        .filter(|inner| inner.kind_id() == ks.struct_type),
                    "*",
                )
            } else {
                (None, "")
            };
            for field_name in names {
                let field_type = anon_struct.map_or_else(
                    || type_name.clone(),
                    |inner| {
                        let synth_name = anon_struct_name(owner, &field_name);
                        synthesize_anon_struct(inner, source, synth_name.clone(), synth);
                        format!("{pointer}{synth_name}")
                    },
                );
                fields_out.push(Field::new(Some(field_name.clone()), field_type, decl_span));
                if anon_struct.is_none() {
                    push_component_fields(
                        type_node,
                        source,
                        &field_name,
                        decl_span,
                        &mut fields_out,
                    );
                    push_nested_structs(
                        type_node,
                        source,
                        owner,
                        &field_name,
                        decl_span,
                        synth,
                        &mut fields_out,
                    );
                }
            }
        }
    });

    fields_out
}

/// Gives each non-empty anonymous struct nested in a field's composite type
/// (`Tables []struct{ TableInfo; Level int }`, `map[K]struct{ ... }`) a synthetic struct, as a
/// struct-typed field gets one, referenced by an unaddressable `field#struct<k>` field.
fn push_nested_structs(
    type_node: AstNode<'_>,
    source: &str,
    owner: &str,
    field_name: &str,
    span: Span,
    synth: &mut Vec<TypeDecl>,
    fields: &mut Vec<Field>,
) {
    let mut nested = Vec::new();
    nested_struct_types(type_node, &mut nested);
    for (ordinal, inner) in nested.into_iter().enumerate() {
        let base = anon_struct_name(owner, field_name);
        let synth_name = if ordinal == 0 {
            base
        } else {
            format!("{base}{ordinal}")
        };
        synthesize_anon_struct(inner, source, synth_name.clone(), synth);
        fields.push(Field::new(
            Some(format!("{field_name}#struct{ordinal}")),
            synth_name,
            span,
        ));
    }
}

/// The non-empty `struct_type` nodes inside a composite type, outermost first, not looking
/// inside function types (whose parameters are not part of the value).
fn nested_struct_types<'tree>(node: AstNode<'tree>, out: &mut Vec<AstNode<'tree>>) {
    let ks = kinds();
    let kind_id = node.kind_id();
    if kind_id == ks.struct_type {
        let has_fields = node.named_child(0).is_some_and(|list| {
            any_named_child(list, |decl| decl.kind_id() == ks.field_declaration)
        });
        if has_fields {
            out.push(node);
        }
    } else if kind_id == ks.function_type || kind_id == ks.interface_type {
        // Skip function and interface types.
    } else {
        for_each_named_child(node, |child| nested_struct_types(child, out));
    }
}

/// Collects the named types (`type_identifier` / `qualified_type`) mentioned anywhere inside
/// a composite type expression (map keys and values, func params and results, channel and
/// array elements, generic arguments).
fn component_types(node: AstNode<'_>, source: &str, out: &mut Vec<String>) {
    let ks = kinds();
    let kind_id = node.kind_id();
    if kind_id == ks.type_identifier || kind_id == ks.qualified_type {
        out.push(node.text(source).to_owned());
    } else if kind_id == ks.struct_type || kind_id == ks.interface_type {
        // Skip nested struct and interface types.
    } else {
        for_each_named_child(node, |child| component_types(child, source, out));
    }
}

/// Appends one unaddressable field (`name#k`) per named type nested inside `type_node` other
/// than its primary type, so the type DAG sees `map[K]V`, `func(A) B` and `chan T` references.
///
/// The `#` keeps these fields out of receiver-chain lookups: no Go selector can name them.
fn push_component_fields(
    type_node: AstNode<'_>,
    source: &str,
    name: &str,
    span: Span,
    fields: &mut Vec<Field>,
) {
    let primary = (type_node.kind_id() != kinds().map_type)
        .then(|| primary_type_name(type_node, source))
        .flatten();
    let mut components = Vec::new();
    component_types(type_node, source, &mut components);
    components.dedup();
    let mut ordinal = 0_usize;
    for component in components {
        if primary.as_deref() == Some(component.as_str()) {
            continue;
        }
        ordinal = ordinal.saturating_add(1);
        fields.push(Field::new(
            Some(format!("{name}#{ordinal}")),
            component,
            span,
        ));
    }
}

/// Appends one unaddressable field (`#constraint#k`) per named type in the type-parameter
/// constraints of a generic type (`type FlagBase[T any, V ValueCreator[T]] struct`), so the
/// type DAG sees the interfaces a generic type is built on.
fn push_constraint_fields(list: AstNode<'_>, source: &str, span: Span, out: &mut Vec<Field>) {
    let ks = kinds();
    let fs = fields();
    let mut components = Vec::new();
    for_each_named_child(list, |decl| {
        if decl.kind_id() == ks.type_parameter_declaration
            && let Some(constraint) = decl.child_by_field_id(fs.type_)
        {
            component_types(constraint, source, &mut components);
        }
    });
    let mut seen = Vec::new();
    for component in components {
        if matches!(component.as_str(), "any" | "comparable") || seen.contains(&component) {
            continue;
        }
        seen.push(component.clone());
        out.push(Field::new(
            Some(format!("#constraint#{}", seen.len())),
            component,
            span,
        ));
    }
}

/// Appends one unaddressable field (`method#k`) per named type in the parameters and results
/// of the interface method `method_elem`, so the type DAG sees the types an interface's
/// contract mentions (`Get(ctx context.Context, d digest.Digest) (Buffer, error)`).
fn push_signature_fields(
    params_opt: Option<AstNode<'_>>,
    result_opt: Option<AstNode<'_>>,
    elem_span: Span,
    source: &str,
    method: &str,
    fields: &mut Vec<Field>,
) {
    let mut components = Vec::new();
    if let Some(node) = params_opt {
        component_types(node, source, &mut components);
    }
    if let Some(node) = result_opt {
        component_types(node, source, &mut components);
    }
    let mut seen: Vec<&str> = Vec::new();
    let mut ordinal = 0_usize;
    for component in &components {
        if seen.contains(&component.as_str()) {
            continue;
        }
        seen.push(component);
        ordinal = ordinal.saturating_add(1);
        fields.push(Field::new(
            Some(format!("{method}#{ordinal}")),
            component.clone(),
            elem_span,
        ));
    }
}

/// Returns the named type that the core's normalization already reads from `type_node`
/// (through pointers, slices and generic arguments), if any.
fn primary_type_name(type_node: AstNode<'_>, source: &str) -> Option<String> {
    let ks = kinds();
    let kind_id = type_node.kind_id();
    if kind_id == ks.type_identifier || kind_id == ks.qualified_type {
        Some(type_node.text(source).to_owned())
    } else if kind_id == ks.pointer_type
        || kind_id == ks.slice_type
        || kind_id == ks.parenthesized_type
    {
        primary_type_name(type_node.named_child(0)?, source)
    } else if kind_id == ks.generic_type {
        primary_type_name(type_node.child_by_field_id(fields().type_)?, source)
    } else {
        None
    }
}

/// Extracts embedded interface types, method names, and method parameter signatures from an `interface_type`.
fn extract_interface_members(
    interface_node: AstNode<'_>,
    source: &str,
) -> (Vec<Field>, Vec<String>, Vec<MethodSig>) {
    let ks = kinds();
    let fs = fields();
    let mut embedded = Vec::new();
    let mut methods = Vec::new();
    let mut method_sigs = Vec::new();

    for_each_named_child(interface_node, |child| {
        let kind_id = child.kind_id();
        if kind_id == ks.method_elem {
            let (name_opt, params_opt, result_opt) =
                three_fields(child, fs.name, fs.parameters, fs.result);
            if let Some(name) = name_opt {
                let method_name = name.text(source).to_owned();
                let param_types = params_opt.map_or_else(Vec::new, |list| {
                    extract_params(list, source)
                        .into_iter()
                        .map(|param| param.type_name)
                        .collect()
                });
                let return_types =
                    result_opt.map_or_else(Vec::new, |res| extract_return_types(res, source));
                push_signature_fields(
                    params_opt,
                    result_opt,
                    child.span(),
                    source,
                    &method_name,
                    &mut embedded,
                );
                methods.push(method_name.clone());
                method_sigs
                    .push(MethodSig::new(method_name, param_types).with_return_types(return_types));
            }
        } else if kind_id == ks.type_elem {
            embedded.push(Field::new(
                None,
                child.text(source).to_owned(),
                child.span(),
            ));
        } else {
            // Comment or other child.
        }
    });

    (embedded, methods, method_sigs)
}

/// Returns the package name implied by an import path when it differs from the last path
/// segment: major-version suffixes (`math/rand/v2` -> `rand`), `gopkg.in` versions
/// (`gopkg.in/yaml.v3` -> `yaml`), and the `go-` / `-go` / `.go` repository-name conventions
/// (`example.com/acme/go-hclog` -> `hclog`, `example.com/acme/nats.go` -> `nats`).
/// A segment that is still not an identifier after that names no package by convention.
fn implied_package_name(path: &str) -> Option<String> {
    let mut segments = path.rsplit('/');
    let mut last = segments.next()?;
    let is_major_version = last.len() > 1
        && last.starts_with('v')
        && last.chars().skip(1).all(|ch| ch.is_ascii_digit());
    if is_major_version {
        last = segments.next()?;
    } else if path.starts_with("gopkg.in/")
        && let Some((name, version)) = last.split_once(".v")
        && !version.is_empty()
        && version.chars().all(|ch| ch.is_ascii_digit())
    {
        last = name;
    } else {
        // The last segment already names the package directory.
    }
    let name = last
        .strip_prefix("go-")
        .or_else(|| last.strip_suffix("-go"))
        .or_else(|| last.strip_suffix(".go"))
        .unwrap_or(last);
    let is_identifier = name
        .chars()
        .next()
        .is_some_and(|first| first.is_ascii_alphabetic() || first == '_')
        && name
            .chars()
            .all(|ch| ch.is_ascii_alphanumeric() || ch == '_');
    (is_identifier && (is_major_version || name != path.rsplit('/').next().unwrap_or(path)))
        .then(|| name.to_owned())
}

/// Extracts a `function_declaration`, its parameter bindings, and body calls/bindings.
fn extract_function(node: AstNode<'_>, source: &str, hir: &mut hir::File) {
    let parts = func_parts(node);
    let Some(name_node) = parts.name else {
        return;
    };

    let type_params = parts
        .type_parameters
        .map_or_else(Vec::new, |list| extract_type_params(list, source));
    let params = parts.parameters.map_or_else(Vec::new, |list| {
        extract_params_with_types(list, source, &mut hir.types)
    });
    let return_types = parts.result.map_or_else(Vec::new, |res| {
        extract_return_types_with_types(res, source, &mut hir.types)
    });
    let named_results = named_results_with_types(parts.result, source, &mut hir.types);

    let callable_idx = hir.callables.len();
    let generic_names = param_names(&type_params);
    let name = name_node.text(source).to_owned();
    let shape = signature_shape(&name, &params);
    let decl_span = node.span();
    hir.callables.push(
        Callable::new(
            name,
            CallableKind::Function,
            None,
            type_params,
            params.clone(),
            return_types,
            decl_span,
        )
        .with_visibility(shape.0)
        .with_arity(shape.1, 0),
    );

    if let Some(body_node) = parts.body {
        let scope_span = body_node.span();
        bind_params(&params, callable_idx, scope_span, decl_span, hir);
        bind_params(&named_results, callable_idx, scope_span, decl_span, hir);
        body::walk_node(body_node, source, Some(callable_idx), scope_span, hir);
        let flow_res = flow::run(body_node, source, callable_idx, hir);
        extract_returned_values(
            body_node,
            source,
            callable_idx,
            &named_results,
            &flow_res,
            hir,
        );
        drop_type_param_conversions(hir, callable_idx, &generic_names);
        retype_called_locals(hir, callable_idx);
    }
}

/// Retypes local variables and parameters that are invoked directly (`handler(ctx, req)`)
/// as function values.
///
/// In Go, calling a variable means its underlying type is a function type, even when it is
/// declared as a named type the workspace cannot see (`handler grpc.UnaryHandler`) or a range
/// element (`for _, opt := range opts`). Recording it as `func()` lets the core treat the call
/// as an indirect call through a function value instead of an unresolved call to a missing
/// function. `CallReturn` bindings keep their call expression so `returned_functions` can
/// resolve higher-order factories (`Maybe(mw, f)(h)`), and a field or method value (`cmp :=
/// c.comparer.Compare`) keeps its member read.
fn retype_called_locals(hir: &mut hir::File, callable_idx: usize) {
    let called: Vec<(&str, Span)> = hir
        .calls
        .iter()
        .filter(|call| {
            call.enclosing_callable == Some(callable_idx)
                && call.qualifier.is_none()
                && !call.function_reference
        })
        .map(|call| (call.callee.as_str(), call.span))
        .collect();
    if called.is_empty() {
        return;
    }
    let mut retyped = Vec::new();
    for (idx, binding) in hir.bindings.iter().enumerate() {
        if binding.enclosing_callable != Some(callable_idx) {
            continue;
        }
        let needs_func_type = if let BindingSource::ExplicitType { type_name } = &binding.source {
            !type_name.trim_start().starts_with("func(")
        } else {
            matches!(
                binding.source,
                BindingSource::CollectionElem { collection: _ }
            )
        };
        let is_called = called.iter().any(|&(name, span)| {
            name == binding.name
                && span.start_byte >= binding.scope_span.start_byte
                && span.end_byte <= binding.scope_span.end_byte
        });
        if needs_func_type && is_called {
            retyped.push(idx);
        }
    }
    for idx in retyped {
        if let Some(binding) = hir.bindings.get_mut(idx) {
            binding.source = BindingSource::ExplicitType {
                type_name: "func()".to_owned(),
            };
        }
    }
}

/// Removes bare "calls" whose callee is a generic type parameter of the enclosing callable.
///
/// `PI(&i.index)` inside `func (i *iter[I, PI]) ...` is a type conversion to the type
/// parameter `PI`, not a call to a function named `PI`.
fn drop_type_param_conversions(hir: &mut hir::File, callable_idx: usize, generic_names: &[String]) {
    if generic_names.is_empty() {
        return;
    }
    hir.calls.retain(|call| {
        call.enclosing_callable != Some(callable_idx)
            || call.qualifier.is_some()
            || !generic_names.contains(&call.callee)
    });
}

/// Returns the type parameter names of a method receiver (`*Set[K, V]` -> `["K", "V"]`).
pub(crate) fn receiver_type_params(receiver_list: AstNode<'_>, source: &str) -> Vec<String> {
    let Some(raw) = receiver_list
        .named_child(0)
        .and_then(|param| param.child_by_field_id(fields().type_))
        .map(|ty| ty.text(source))
    else {
        return Vec::new();
    };
    let Some((_, rest)) = raw.split_once('[') else {
        return Vec::new();
    };
    rest.trim_end()
        .trim_end_matches(']')
        .split(',')
        .map(str::trim)
        .filter(|name| !name.is_empty() && name.chars().all(|ch| ch.is_alphanumeric() || ch == '_'))
        .map(str::to_owned)
        .collect()
}

/// Extracts a `method_declaration`, its receiver/parameter bindings, and body calls/bindings.
fn extract_method(node: AstNode<'_>, source: &str, hir: &mut hir::File) {
    let parts = func_parts(node);
    let Some(name_node) = parts.name else {
        return;
    };

    let receiver_node = parts.receiver;
    let receiver = receiver_node.and_then(|recv| extract_receiver(recv, source));
    let owner_type = receiver.as_ref().map(|pair| pair.1.clone());
    let params = parts.parameters.map_or_else(Vec::new, |list| {
        extract_params_with_types(list, source, &mut hir.types)
    });
    let return_types = parts.result.map_or_else(Vec::new, |res| {
        extract_return_types_with_types(res, source, &mut hir.types)
    });
    let named_results = named_results_with_types(parts.result, source, &mut hir.types);

    let callable_idx = hir.callables.len();
    let name = name_node.text(source).to_owned();
    let shape = signature_shape(&name, &params);
    let receiver_params =
        receiver_node.map_or_else(Vec::new, |recv| receiver_type_params(recv, source));
    let body_opt = parts.body;
    let generic_names = if body_opt.is_some() {
        receiver_params.clone()
    } else {
        Vec::new()
    };
    let decl_span = node.span();
    hir.callables.push(
        Callable::new(
            name,
            CallableKind::Method,
            owner_type,
            receiver_params,
            params.clone(),
            return_types,
            decl_span,
        )
        .with_visibility(shape.0)
        .with_arity(shape.1, 0),
    );

    if let Some(body_node) = body_opt {
        let scope_span = body_node.span();
        if let Some((Some(recv_name), recv_type)) = receiver {
            hir.bindings.push(Binding::new(
                recv_name,
                BindingSource::ExplicitType {
                    type_name: recv_type,
                },
                Some(callable_idx),
                scope_span,
                decl_span,
            ));
        }
        bind_params(&params, callable_idx, scope_span, decl_span, hir);
        bind_params(&named_results, callable_idx, scope_span, decl_span, hir);
        body::walk_node(body_node, source, Some(callable_idx), scope_span, hir);
        let flow_res = flow::run(body_node, source, callable_idx, hir);
        extract_returned_values(
            body_node,
            source,
            callable_idx,
            &named_results,
            &flow_res,
            hir,
        );
        drop_type_param_conversions(hir, callable_idx, &generic_names);
        retype_called_locals(hir, callable_idx);
    }
}

/// Returns the visibility a Go identifier's spelling gives it (exported names start with an
/// upper-case letter; every other name is package-private) and whether the parameter list is
/// variadic.
fn signature_shape(name: &str, params: &[Param]) -> (Visibility, bool) {
    let visibility = if name.chars().next().is_some_and(char::is_uppercase) {
        Visibility::Public
    } else {
        Visibility::Module
    };
    let is_variadic = params
        .last()
        .is_some_and(|param| param.type_name.starts_with("..."));
    (visibility, is_variadic)
}

/// Emits `ExplicitType` bindings for all named parameters of a callable.
fn bind_params(
    params: &[Param],
    callable_idx: usize,
    scope_span: Span,
    decl_span: Span,
    hir: &mut hir::File,
) {
    for param in params {
        if let Some(name) = param.name.as_deref()
            && name != "_"
        {
            // Inside the body a variadic `args ...T` is a `[]T`.
            let type_name = param
                .type_name
                .strip_prefix("...")
                .map_or_else(|| param.type_name.clone(), |elem| format!("[]{elem}"));
            hir.bindings.push(Binding::new(
                name.to_owned(),
                BindingSource::ExplicitType { type_name },
                Some(callable_idx),
                scope_span,
                decl_span,
            ));
        }
    }
}

/// Returns the named result parameters of a function or method (`(kv *InternalKV, err error)`),
/// which are ordinary local variables inside the body, synthesizing any anonymous struct types.
pub(crate) fn named_results_with_types(
    result: Option<AstNode<'_>>,
    source: &str,
    types: &mut Vec<TypeDecl>,
) -> Vec<Param> {
    result
        .filter(|res| res.kind_id() == kinds().parameter_list)
        .map_or_else(Vec::new, |res| {
            extract_params_with_types(res, source, types)
                .into_iter()
                .filter(|param| param.name.is_some())
                .collect()
        })
}

/// Extracts `(receiver_var_name, normalized_owner_type)` from a method receiver `parameter_list`.
///
/// For example, `(s *Server[T])` returns `(Some("s"), "Server")`.
fn extract_receiver(receiver_list: AstNode<'_>, source: &str) -> Option<(Option<String>, String)> {
    let fs = fields();
    let param = receiver_list.named_child(0)?;
    let (name_opt, type_opt) = two_fields(param, fs.name, fs.type_);
    let var_name = name_opt.map(|id| id.text(source).to_owned());
    let raw = type_opt?.text(source).trim();
    let without_ptr = raw.trim_start_matches('*').trim();
    let base = without_ptr.split('[').next().unwrap_or(without_ptr).trim();
    if base.is_empty() {
        None
    } else {
        Some((var_name, base.to_owned()))
    }
}

/// Extracts generic type parameters from a `type_parameter_list`, each with its constraint
/// when that names a type (`[K comparable, V Item]` -> `["K", "V Item"]`).
///
/// Universal constraints (`any`, `comparable`) and type sets (`~int | ~string`,
/// `interface{ ... }`) are left off: no method set can be read from them.
pub(crate) fn extract_type_params(list: AstNode<'_>, source: &str) -> Vec<String> {
    let ks = kinds();
    let fs = fields();
    let mut params = Vec::new();
    for_each_named_child(list, |decl| {
        if decl.kind_id() != ks.type_parameter_declaration {
            return;
        }
        let constraint = decl
            .child_by_field_id(fs.type_)
            .map(|ty| {
                ty.text(source)
                    .split_whitespace()
                    .collect::<Vec<_>>()
                    .join(" ")
            })
            .filter(|text| {
                !text.is_empty()
                    && !matches!(text.as_str(), "any" | "comparable" | "interface{}")
                    && !text.contains(['|', '~', '{', '('])
            });
        for_each_named_child(decl, |child| {
            if child.kind_id() == ks.identifier {
                let name = child.text(source);
                params.push(
                    constraint
                        .as_deref()
                        .map_or_else(|| name.to_owned(), |bound| format!("{name} {bound}")),
                );
            }
        });
    });
    params
}

/// Extracts parameters from a `parameter_list` node.
pub(crate) fn extract_params(param_list: AstNode<'_>, source: &str) -> Vec<Param> {
    let mut ignored = Vec::new();
    extract_params_with_types(param_list, source, &mut ignored)
}

/// Extracts parameters from a `parameter_list` node, synthesizing any anonymous struct
/// parameter types into `types`.
pub(crate) fn extract_params_with_types(
    param_list: AstNode<'_>,
    source: &str,
    types: &mut Vec<TypeDecl>,
) -> Vec<Param> {
    let ks = kinds();
    let fs = fields();
    let mut params = Vec::new();

    for_each_named_child(param_list, |decl| {
        let kind_id = decl.kind_id();
        if kind_id == ks.parameter_declaration {
            let Some(type_node) = decl.child_by_field_id(fs.type_) else {
                return;
            };
            let type_name = anon_struct_type_text(type_node, source, types)
                .unwrap_or_else(|| type_node.text(source).to_owned());
            let mut names = Vec::new();
            for_each_named_child(decl, |child| {
                if child.kind_id() == ks.identifier {
                    names.push(child.text(source));
                }
            });
            if names.is_empty() {
                params.push(Param::new(None, type_name));
            } else {
                for param_name in names {
                    params.push(Param::new(Some(param_name.to_owned()), type_name.clone()));
                }
            }
        } else if kind_id == ks.variadic_parameter_declaration {
            let (name_opt, type_opt) = two_fields(decl, fs.name, fs.type_);
            let Some(type_node) = type_opt else {
                return;
            };
            let name = name_opt.map(|id| id.text(source).to_owned());
            let inner = anon_struct_type_text(type_node, source, types)
                .unwrap_or_else(|| type_node.text(source).to_owned());
            let type_name = format!("...{inner}");
            params.push(Param::new(name, type_name));
        } else {
            // Comment or other child.
        }
    });

    params
}

/// Extracts return type strings from a function/method `result` node.
pub(crate) fn extract_return_types(result_node: AstNode<'_>, source: &str) -> Vec<String> {
    let mut ignored = Vec::new();
    extract_return_types_with_types(result_node, source, &mut ignored)
}

/// Extracts return type strings from a function/method `result` node, synthesizing any anonymous
/// struct result types into `types`.
pub(crate) fn extract_return_types_with_types(
    result_node: AstNode<'_>,
    source: &str,
    types: &mut Vec<TypeDecl>,
) -> Vec<String> {
    if result_node.kind_id() == kinds().parameter_list {
        return extract_params_with_types(result_node, source, types)
            .into_iter()
            .map(|param| param.type_name)
            .collect();
    }
    vec![
        anon_struct_type_text(result_node, source, types)
            .unwrap_or_else(|| result_node.text(source).to_owned()),
    ]
}

/// Extracts [`Callable::returned_values`] for `callable_idx` and hoists any directly or
/// indirectly returned `func_literal`s into synthetic `#ret<byte>` callables.
fn extract_returned_values(
    body_node: AstNode<'_>,
    source: &str,
    callable_idx: usize,
    named_results: &[Param],
    flow_res: &flow::FlowResult,
    hir: &mut hir::File,
) {
    let mut returns = Vec::new();
    collect_return_stmts(body_node, &mut returns);
    if returns.is_empty() {
        return;
    }

    let ks = kinds();
    let mut collected = Vec::new();
    let mut has_known = false;

    for ret_stmt in returns {
        if let Some(list) = ret_stmt.named_child(0) {
            let mut exprs = Vec::new();
            for_each_named_child(list, |child| {
                if child.kind_id() != ks.comment {
                    exprs.push(child);
                }
            });
            let multi = exprs.len() > 1;
            for (slot_idx, raw_expr) in exprs.into_iter().enumerate() {
                if !return_slot_can_be_function(hir, callable_idx, slot_idx) {
                    continue;
                }
                let return_index = multi.then(|| u32::try_from(slot_idx).unwrap_or(u32::MAX));
                has_known |= extract_returned_expr(
                    raw_expr,
                    body_node,
                    source,
                    callable_idx,
                    return_index,
                    flow_res,
                    hir,
                    &mut collected,
                );
            }
        } else {
            has_known |= extract_bare_return(
                ret_stmt.span(),
                callable_idx,
                named_results,
                hir,
                &mut collected,
            );
        }
    }

    if has_known && let Some(callable) = hir.callables.get_mut(callable_idx) {
        callable.returned_values = collected;
    }
}

/// Extracts [`ReturnedValue`] entries for one explicit returned expression `raw_expr`. Returns
/// `true` when at least one known function target was emitted.
#[expect(clippy::too_many_arguments, reason = "internal HIR extraction helper")]
fn extract_returned_expr(
    raw_expr: AstNode<'_>,
    body_node: AstNode<'_>,
    source: &str,
    callable_idx: usize,
    return_index: Option<u32>,
    flow_res: &flow::FlowResult,
    hir: &mut hir::File,
    collected: &mut Vec<ReturnedValue>,
) -> bool {
    let ks = kinds();
    let fs = fields();
    let mut expr = raw_expr;
    while expr.kind_id() == ks.parenthesized_expression {
        let Some(inner) = expr.named_child(0) else {
            break;
        };
        expr = inner;
    }
    let kind_id = expr.kind_id();
    let expr_span = expr.span();
    let mut has_known = false;
    if kind_id == ks.func_literal {
        let synth_name = hoist_returned_literal(expr, source, callable_idx, hir);
        collected
            .push(ReturnedValue::new(Some(synth_name), expr_span).with_return_index(return_index));
        return true;
    }
    if kind_id == ks.identifier {
        let name = expr.text(source);
        if name == "nil" {
            collected.push(ReturnedValue::new(None, expr_span).with_return_index(return_index));
        } else if let Some((targets, has_unknown)) = flow_res.return_targets(expr_span) {
            for target in targets {
                if let Some((lit_start, lit_end)) = target.func_literal_range()
                    && let Some(lit_node) =
                        find_func_literal_by_range(body_node, lit_start, lit_end)
                {
                    let synth_name = hoist_returned_literal(lit_node, source, callable_idx, hir);
                    collected.push(
                        ReturnedValue::new(Some(synth_name), expr_span)
                            .with_return_index(return_index),
                    );
                    has_known = true;
                } else if let Some(src) = target.source()
                    && let Some(rv) = binding_source_to_returned(src, expr_span, return_index)
                {
                    collected.push(rv);
                    has_known = true;
                } else {
                    // Closure or unknown source.
                }
            }
            if has_unknown || targets.is_empty() {
                collected.push(ReturnedValue::new(None, expr_span).with_return_index(return_index));
            }
        } else if is_local_or_param(hir, callable_idx, name, expr_span) {
            collected.push(ReturnedValue::new(None, expr_span).with_return_index(return_index));
        } else {
            collected.push(
                ReturnedValue::new(Some(name.to_owned()), expr_span)
                    .with_return_index(return_index),
            );
            has_known = true;
        }
        return has_known;
    }
    if kind_id == ks.selector_expression
        && let (Some(op), Some(field)) = two_fields(expr, fs.operand, fs.field)
    {
        let op_text = body::receiver_text(op, source, &mut hir.types)
            .unwrap_or_else(|| op.text(source).to_owned());
        collected.push(
            ReturnedValue::new(Some(field.text(source).to_owned()), expr_span)
                .with_qualifier(Some(op_text))
                .with_return_index(return_index),
        );
        return true;
    }
    collected.push(ReturnedValue::new(None, expr_span).with_return_index(return_index));
    false
}

/// Extracts [`ReturnedValue`] entries for a bare `return` using `named_results`.
fn extract_bare_return(
    ret_span: Span,
    callable_idx: usize,
    named_results: &[Param],
    hir: &hir::File,
    collected: &mut Vec<ReturnedValue>,
) -> bool {
    let mut has_known = false;
    let multi = named_results.len() > 1;
    for (slot_idx, param) in named_results.iter().enumerate() {
        if !return_slot_can_be_function(hir, callable_idx, slot_idx) {
            continue;
        }
        let Some(name) = param.name.as_deref() else {
            continue;
        };
        if name == "_" {
            continue;
        }
        let return_index = multi.then(|| u32::try_from(slot_idx).unwrap_or(u32::MAX));
        let mut found_for_slot = false;
        let mut matching_indices: Vec<usize> = hir
            .bindings
            .iter()
            .enumerate()
            .filter(|(_, binding)| {
                binding.enclosing_callable == Some(callable_idx)
                    && binding.name == name
                    && binding.scope_span.start_byte <= ret_span.start_byte
                    && ret_span.end_byte <= binding.scope_span.end_byte
            })
            .map(|(idx, _)| idx)
            .collect();
        matching_indices.sort_by_key(|&idx| {
            hir.bindings
                .get(idx)
                .map_or(u32::MAX, |binding| binding.scope_span.end_byte)
        });
        let min_end = matching_indices
            .first()
            .and_then(|&idx| hir.bindings.get(idx))
            .map(|binding| binding.scope_span.end_byte);
        for idx in matching_indices {
            let Some(binding) = hir.bindings.get(idx) else {
                continue;
            };
            if Some(binding.scope_span.end_byte) != min_end {
                continue;
            }
            if let Some(rv) = binding_source_to_returned(&binding.source, ret_span, return_index) {
                collected.push(rv);
                has_known = true;
                found_for_slot = true;
            }
        }
        if !found_for_slot {
            collected.push(ReturnedValue::new(None, ret_span).with_return_index(return_index));
        }
    }
    has_known
}

/// Collects `return_statement` nodes inside `node`, stopping before nested `func_literal`s.
fn collect_return_stmts<'tree>(node: AstNode<'tree>, out: &mut Vec<AstNode<'tree>>) {
    let ks = kinds();
    let kind_id = node.kind_id();
    if kind_id == ks.func_literal || ks.is_walk_leaf(kind_id) {
        return;
    }
    if kind_id == ks.return_statement {
        out.push(node);
        return;
    }
    for_each_named_child(node, |child| collect_return_stmts(child, out));
}

/// Finds a `func_literal` node inside `node` matching byte range `(start, end)`.
fn find_func_literal_by_range(node: AstNode<'_>, start: u32, end: u32) -> Option<AstNode<'_>> {
    let ks = kinds();
    let (n_start, n_end) = node.byte_range();
    if n_end < start || n_start > end {
        return None;
    }
    if node.kind_id() == ks.func_literal && n_start == start && n_end == end {
        return Some(node);
    }
    let mut found = None;
    for_each_named_child(node, |child| {
        if found.is_none() {
            found = find_func_literal_by_range(child, start, end);
        }
    });
    found
}

/// Returns whether return slot `slot_idx` of `callable_idx` could plausibly hold a function.
fn return_slot_can_be_function(hir: &hir::File, callable_idx: usize, slot_idx: usize) -> bool {
    let Some(callable) = hir.callables.get(callable_idx) else {
        return false;
    };
    let Some(raw) = callable.return_types.get(slot_idx) else {
        return false;
    };
    let ty = raw.trim();
    if ty.starts_with("func(") || ty == "any" || ty == "interface{}" {
        return true;
    }
    if ty.starts_with(['*', '[', '<']) || ty.starts_with("map[") || ty.starts_with("chan ") {
        return false;
    }
    !matches!(
        ty,
        "bool"
            | "byte"
            | "complex64"
            | "complex128"
            | "error"
            | "float32"
            | "float64"
            | "int"
            | "int8"
            | "int16"
            | "int32"
            | "int64"
            | "rune"
            | "string"
            | "uint"
            | "uint8"
            | "uint16"
            | "uint32"
            | "uint64"
            | "uintptr"
    )
}

/// Converts a concrete [`BindingSource`] of a returned local variable into a [`ReturnedValue`].
fn binding_source_to_returned(
    source: &BindingSource,
    span: Span,
    return_index: Option<u32>,
) -> Option<ReturnedValue> {
    match source {
        BindingSource::FunctionValue { target } | BindingSource::Alias { target }
            if target != "<closure>" =>
        {
            Some(ReturnedValue::new(Some(target.clone()), span).with_return_index(return_index))
        }
        BindingSource::FieldAccess { expr } => {
            if let Some((qualifier, field)) = expr.rsplit_once('.') {
                Some(
                    ReturnedValue::new(Some(field.trim().to_owned()), span)
                        .with_qualifier(Some(qualifier.trim().to_owned()))
                        .with_return_index(return_index),
                )
            } else {
                Some(ReturnedValue::new(Some(expr.clone()), span).with_return_index(return_index))
            }
        }
        BindingSource::FunctionValue { target: _ }
        | BindingSource::Alias { target: _ }
        | BindingSource::ExplicitType { type_name: _ }
        | BindingSource::CallReturn {
            expr: _,
            return_index: _,
        }
        | BindingSource::CollectionElem { collection: _ }
        | BindingSource::CollectionKey { collection: _ }
        | BindingSource::Merged { targets: _ }
        | BindingSource::OrFallback {
            declared: _,
            fallback: _,
        }
        | BindingSource::LambdaParam {
            call: _,
            arg_index: _,
            param_index: _,
            declared: _,
        } => None,
    }
}

/// Returns `true` if `name` is bound as a local variable or parameter in `callable_idx` at `at`.
fn is_local_or_param(hir: &hir::File, callable_idx: usize, name: &str, at: Span) -> bool {
    hir.bindings.iter().any(|binding| {
        binding.enclosing_callable == Some(callable_idx)
            && binding.name == name
            && binding.scope_span.start_byte <= at.start_byte
            && at.end_byte <= binding.scope_span.end_byte
    }) || hir.callables.get(callable_idx).is_some_and(|callable| {
        callable
            .params
            .iter()
            .any(|param| param.name.as_deref() == Some(name))
    })
}

/// Hoists a returned `func_literal` into a synthetic `#ret<byte>` callable, reparenting its
/// inner calls and bindings and propagating captured outer locals/parameters.
fn hoist_returned_literal(
    lit_node: AstNode<'_>,
    source: &str,
    parent_idx: usize,
    hir: &mut hir::File,
) -> String {
    let (owner_prefix, parent_vis) = hir.callables.get(parent_idx).map_or_else(
        || ("_".to_owned(), Visibility::Module),
        |parent| {
            let prefix = parent.owner_type.as_deref().map_or_else(
                || parent.name.clone(),
                |owner| format!("{owner}.{}", parent.name),
            );
            let vis = if parent.visibility == Visibility::Public {
                Visibility::Public
            } else {
                Visibility::Module
            };
            (prefix, vis)
        },
    );
    let synth_name = format!("{owner_prefix}#ret{}", lit_node.start_byte());
    if hir
        .callables
        .iter()
        .any(|callable| callable.name == synth_name)
    {
        return synth_name;
    }

    let parts = func_parts(lit_node);
    let params = parts.parameters.map_or_else(Vec::new, |list| {
        extract_params_with_types(list, source, &mut hir.types)
    });
    let return_types = parts.result.map_or_else(Vec::new, |res| {
        extract_return_types_with_types(res, source, &mut hir.types)
    });
    let named_res = named_results_with_types(parts.result, source, &mut hir.types);
    let is_variadic = params
        .last()
        .is_some_and(|param| param.type_name.starts_with("..."));
    let lit_span = lit_node.span();
    let hoisted_idx = hir.callables.len();
    hir.callables.push(
        Callable::new(
            synth_name.clone(),
            CallableKind::Function,
            None,
            Vec::new(),
            params.clone(),
            return_types,
            lit_span,
        )
        .with_visibility(parent_vis)
        .with_arity(is_variadic, 0),
    );

    for call in &mut hir.calls {
        if call.enclosing_callable == Some(parent_idx) && within(call.span, lit_span) {
            call.enclosing_callable = Some(hoisted_idx);
        }
    }

    let mut inner_names: Vec<String> = params
        .iter()
        .filter_map(|param| param.name.clone())
        .collect();
    for binding in &mut hir.bindings {
        if binding.enclosing_callable == Some(parent_idx) && within(binding.scope_span, lit_span) {
            binding.enclosing_callable = Some(hoisted_idx);
            inner_names.push(binding.name.clone());
        }
    }

    // Propagate captured outer locals/parameters into the hoisted closure so member/function
    // value calls on captured variables resolve inside the hoisted callable.
    let captured: Vec<Binding> = hir
        .bindings
        .iter()
        .filter(|binding| {
            binding.enclosing_callable == Some(parent_idx)
                && !binding.name.starts_with('{')
                && !inner_names.contains(&binding.name)
                && binding.scope_span.start_byte <= lit_span.start_byte
                && lit_span.end_byte <= binding.scope_span.end_byte
                && binding.span.start_byte < lit_span.end_byte
        })
        .cloned()
        .map(|mut binding| {
            binding.enclosing_callable = Some(hoisted_idx);
            binding.scope_span = lit_span;
            binding
        })
        .collect();
    hir.bindings.extend(captured);

    if let Some(body_node) = parts.body {
        let flow_res = flow::run(body_node, source, hoisted_idx, hir);
        extract_returned_values(body_node, source, hoisted_idx, &named_res, &flow_res, hir);
    }
    retype_called_locals(hir, hoisted_idx);
    synth_name
}

#[cfg(test)]
mod tests {
    use uhdiff_hir::hir::{
        BindingSource, CallableKind, GO_PKG_VAR_SET_IN_PREFIX, GO_PKG_VAR_SET_PREFIX, TypeKind,
        Visibility,
    };

    use super::file;

    #[test]
    fn function_types_drop_parameter_names() {
        let cases = [
            ("func(rpc RPC)", "func(RPC)"),
            ("func(RPC)", "func(RPC)"),
            (
                "func(a, b int) (n int, err error)",
                "func(int, int) (int, error)",
            ),
            (
                "func(chan int, map[string]int) error",
                "func(chan int, map[string]int) error",
            ),
            (
                "map[string]func(ctx context.Context, f func(x T))",
                "map[string]func(context.Context, func(T))",
            ),
            ("func()", "func()"),
        ];
        for (raw, want) in cases {
            assert_eq!(super::unnamed_func_types(raw), want, "{raw}");
        }
    }

    #[test]
    fn implied_package_names_follow_go_repository_conventions() {
        let cases = [
            ("math/rand/v2", Some("rand")),
            ("gopkg.in/yaml.v3", Some("yaml")),
            ("example.com/acme/go-hclog", Some("hclog")),
            ("example.com/acme/opentracing-go", Some("opentracing")),
            ("example.com/acme/zipkin-go/v2", Some("zipkin")),
            ("example.com/acme/nats.go", Some("nats")),
            ("example.com/acme/amqp091-go", Some("amqp091")),
            ("example.com/acme/kit/v2", Some("kit")),
            ("github.com/foo/bar-baz", None),
            ("net/http", None),
        ];
        for (path, want) in cases {
            assert_eq!(super::implied_package_name(path).as_deref(), want, "{path}");
        }
    }

    #[test]
    fn extracts_package_imports_functions_and_calls() {
        let source = concat!(
            "package main\n",
            "\n",
            "import (\n",
            "    \"fmt\"\n",
            "    u \"example.com/app/util\"\n",
            ")\n",
            "\n",
            "func helper() string {\n",
            "    return u.Format()\n",
            "}\n",
            "\n",
            "func main() {\n",
            "    fmt.Println(helper())\n",
            "}\n",
        );

        let hir = file(source).expect("valid Go should extract");

        assert_eq!(hir.package.as_deref(), Some("main"));
        assert_eq!(hir.imports.len(), 2);
        assert_eq!(hir.imports[0].path, "fmt");
        assert_eq!(hir.imports[1].alias.as_deref(), Some("u"));
        assert_eq!(hir.callables.len(), 2);
        assert_eq!(hir.callables[0].kind, CallableKind::Function);
        assert_eq!(hir.callables[0].return_types, ["string"]);
        assert_eq!(hir.calls.len(), 3);
        assert_eq!(hir.calls[0].callee, "Format");
        assert_eq!(hir.calls[1].callee, "Println");
        assert_eq!(hir.calls[2].callee, "helper");
    }

    #[test]
    fn extracts_structs_interfaces_and_aliases() {
        let source = concat!(
            "package app\n",
            "\n",
            "type Runner interface {\n",
            "    Closer\n",
            "    Run(ctx Context) error\n",
            "}\n",
            "\n",
            "type Server[T any] struct {\n",
            "    *Base\n",
            "    host, port string\n",
            "    store *Store\n",
            "}\n",
            "\n",
            "type UserID = string\n",
        );

        let hir = file(source).expect("valid Go should extract");
        assert_eq!(hir.types.len(), 3);

        let runner = &hir.types[0];
        assert_eq!(runner.kind, TypeKind::Interface);
        assert_eq!(runner.fields[0].type_name, "Closer");
        assert_eq!(runner.methods, ["Run"]);

        let server = &hir.types[1];
        assert_eq!(server.kind, TypeKind::Struct);
        assert_eq!(server.type_params, ["T"]);
        assert_eq!(server.fields.len(), 4);
        assert_eq!(server.fields[0].name, None);
        assert_eq!(server.fields[0].type_name, "Base");

        let user_id = &hir.types[2];
        assert_eq!(user_id.kind, TypeKind::Alias);
        assert_eq!(user_id.alias_target.as_deref(), Some("string"));
    }

    #[test]
    fn extracts_methods_with_receivers_and_signatures() {
        let source = concat!(
            "package app\n",
            "\n",
            "func (s *Server) Run(ctx Context) (int, error) {\n",
            "    return s.store.Save(ctx)\n",
            "}\n",
        );

        let hir = file(source).expect("valid Go should extract");
        assert_eq!(hir.callables.len(), 1);

        let run = &hir.callables[0];
        assert_eq!(run.kind, CallableKind::Method);
        assert_eq!(run.owner_type.as_deref(), Some("Server"));
        assert_eq!(run.return_types, ["int", "error"]);

        // Receiver `s` and parameter `ctx` are both bound inside `Run`.
        assert_eq!(hir.bindings.len(), 2);
        assert_eq!(hir.bindings[0].name, "s");
        assert_eq!(
            hir.bindings[0].source,
            BindingSource::ExplicitType {
                type_name: "Server".to_owned()
            }
        );
        assert_eq!(hir.bindings[1].name, "ctx");
    }

    #[test]
    fn extracts_local_bindings_range_and_type_switch() {
        let source = concat!(
            "package app\n",
            "\n",
            "func Process(v any) {\n",
            "    srv := &Server{}\n",
            "    items, err := srv.Fetch()\n",
            "    for _, item := range items {\n",
            "        item.Handle()\n",
            "    }\n",
            "    switch x := v.(type) {\n",
            "    case *Server:\n",
            "        x.Start()\n",
            "    }\n",
            "    fn := func() { srv.Close() }\n",
            "    fn()\n",
            "}\n",
        );

        let hir = file(source).expect("valid Go should extract");
        let find = |name: &str| hir.bindings.iter().find(|binding| binding.name == name);

        assert_eq!(
            find("srv").expect("srv").source,
            BindingSource::ExplicitType {
                type_name: "Server".to_owned()
            }
        );
        assert_eq!(
            find("items").expect("items").source,
            BindingSource::CallReturn {
                expr: "srv.Fetch()".to_owned(),
                return_index: 0,
            }
        );
        assert_eq!(
            find("err").expect("err").source,
            BindingSource::CallReturn {
                expr: "srv.Fetch()".to_owned(),
                return_index: 1,
            }
        );
        assert_eq!(
            find("item").expect("item").source,
            BindingSource::CollectionElem {
                collection: "items".to_owned(),
            }
        );
        assert_eq!(
            find("x").expect("x").source,
            BindingSource::ExplicitType {
                type_name: "*Server".to_owned(),
            }
        );
        assert_eq!(
            find("fn").expect("fn").source,
            BindingSource::FunctionValue {
                target: "<closure>".to_owned(),
            }
        );
    }

    #[test]
    fn extracts_globals_function_tables_and_generic_calls() {
        let source = concat!(
            "package app\n",
            "\n",
            "var defaultSrv = NewServer()\n",
            "var routes = map[string]func(){\n",
            "    \"a\": handleA,\n",
            "}\n",
            "\n",
            "func NewSet[T any](seed T) *Set[T] {\n",
            "    return pkg.Build[T](seed)\n",
            "}\n",
            "\n",
            "func Use() {\n",
            "    _ = NewSet[int](1)\n",
            "}\n",
        );

        let hir = file(source).expect("valid Go should extract");

        assert!(hir.bindings.iter().any(|binding| {
            binding.enclosing_callable.is_none()
                && binding.name == "defaultSrv"
                && binding.source
                    == BindingSource::CallReturn {
                        expr: "NewServer()".to_owned(),
                        return_index: 0,
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.enclosing_callable.is_none()
                && binding.name == "routes"
                && binding.source
                    == BindingSource::FunctionValue {
                        target: "handleA".to_owned(),
                    }
        }));

        assert_eq!(hir.callables[0].type_params, ["T"]);

        let build_call = hir
            .calls
            .iter()
            .find(|call| call.callee == "Build")
            .expect("generic qualified call");
        assert_eq!(build_call.qualifier.as_deref(), Some("pkg"));
        assert_eq!(build_call.type_args, ["T"]);

        let new_set_call = hir
            .calls
            .iter()
            .find(|call| call.callee == "NewSet")
            .expect("1-arg generic call");
        assert_eq!(new_set_call.type_args, ["int"]);
    }

    #[test]
    fn synthesizes_anonymous_struct_fields() {
        let source = concat!(
            "package app\n",
            "\n",
            "type DB struct {\n",
            "    mu struct {\n",
            "        sync.Mutex\n",
            "        versions *VersionSet\n",
            "    }\n",
            "    opts *struct{ timeNow func() time.Time }\n",
            "}\n",
        );

        let hir = file(source).expect("valid Go should extract");
        let names: Vec<&str> = hir.types.iter().map(|ty| ty.name.as_str()).collect();
        assert_eq!(names, ["DB__mu", "DB__opts", "DB"]);

        let db = &hir.types[2];
        assert_eq!(db.fields[0].type_name, "DB__mu");
        assert_eq!(db.fields[1].type_name, "*DB__opts");

        let mu = &hir.types[0];
        assert_eq!(mu.kind, TypeKind::Struct);
        assert_eq!(mu.fields[0].name, None);
        assert_eq!(mu.fields[0].type_name, "sync.Mutex");
        assert_eq!(mu.fields[1].name.as_deref(), Some("versions"));
        assert_eq!(hir.types[1].fields[0].type_name, "func() time.Time");
    }

    #[test]
    fn synthesizes_anonymous_structs_inside_composite_fields() {
        let source = concat!(
            "package app\n",
            "\n",
            "type Info struct {\n",
            "    Tables []struct {\n",
            "        TableInfo\n",
            "        Level int\n",
            "    }\n",
            "    seen map[string]struct{}\n",
            "}\n",
        );

        let hir = file(source).expect("valid Go should extract");
        let names: Vec<&str> = hir.types.iter().map(|ty| ty.name.as_str()).collect();
        assert_eq!(names, ["Info__Tables", "Info"]);
        let tables = &hir.types[0];
        assert_eq!(tables.fields[0].type_name, "TableInfo");
        let refs: Vec<(Option<&str>, &str)> = hir.types[1]
            .fields
            .iter()
            .map(|field| (field.name.as_deref(), field.type_name.as_str()))
            .filter(|(name, _)| name.is_some_and(|text| text.contains("#struct")))
            .collect();
        assert_eq!(refs, [(Some("Tables#struct0"), "Info__Tables")]);
    }

    #[test]
    fn records_component_types_of_composite_fields() {
        let source = concat!(
            "package app\n",
            "\n",
            "type Table[K any] struct {\n",
            "    rows map[digest.Digest]*Row\n",
            "    load func(k K, n Name) (Result, error)\n",
            "    next *Table[K]\n",
            "}\n",
            "type Handler func(req *Request) Response\n",
        );

        let hir = file(source).expect("valid Go should extract");
        let fields: Vec<(Option<&str>, &str)> = hir.types[0]
            .fields
            .iter()
            .map(|field| (field.name.as_deref(), field.type_name.as_str()))
            .collect();
        assert_eq!(
            fields,
            [
                (Some("rows"), "map[digest.Digest]*Row"),
                (Some("rows#1"), "digest.Digest"),
                (Some("rows#2"), "Row"),
                (Some("load"), "func(K, Name) (Result, error)"),
                (Some("load#2"), "Name"),
                (Some("load#3"), "Result"),
                (Some("load#4"), "error"),
                (Some("next"), "*Table[K]"),
            ]
        );
        let handler: Vec<&str> = hir.types[1]
            .fields
            .iter()
            .map(|field| field.type_name.as_str())
            .collect();
        assert_eq!(handler, ["Request", "Response"]);
    }

    #[test]
    fn records_interface_signature_and_embedded_generic_types() {
        let source = concat!(
            "package app\n",
            "\n",
            "import \"io\"\n",
            "\n",
            "type Store interface {\n",
            "    io.ReaderAt\n",
            "    Get(ctx context.Context, d Digest) (Buffer, error)\n",
            "}\n",
            "type Wrapper struct {\n",
            "    *Base[chunk.Mapping]\n",
            "}\n",
        );

        let hir = file(source).expect("valid Go should extract");
        let fields = |idx: usize| -> Vec<(Option<String>, String)> {
            hir.types[idx]
                .fields
                .iter()
                .map(|field| (field.name.clone(), field.type_name.clone()))
                .collect()
        };
        let named = |name: &str, ty: &str| (Some(name.to_owned()), ty.to_owned());
        assert_eq!(
            fields(0),
            [
                (None, "io.ReaderAt".to_owned()),
                named("Get#1", "context.Context"),
                named("Get#2", "Digest"),
                named("Get#3", "Buffer"),
                named("Get#4", "error"),
            ]
        );
        assert_eq!(hir.types[0].methods, ["Get", "ReadAt"]);
        assert_eq!(
            fields(1),
            [
                (None, "Base[chunk.Mapping]".to_owned()),
                named("Base#1", "chunk.Mapping"),
            ]
        );
    }

    #[test]
    fn unknown_stdlib_embeds_add_an_unsatisfiable_requirement() {
        let source = concat!(
            "package app\n",
            "\n",
            "import \"hash\"\n",
            "\n",
            "type Hasher interface {\n",
            "    hash.Hash\n",
            "    Close() error\n",
            "}\n",
        );

        let hir = file(source).expect("valid Go should extract");
        assert_eq!(hir.types[0].methods, ["Close", "hash.Hash"]);
    }

    #[test]
    fn flattens_embedded_interfaces_and_keeps_generic_signatures() {
        let source = concat!(
            "package coder\n",
            "\n",
            "type Decoder[T any, U any] interface {\n",
            "    Decode(in U) (T, error)\n",
            "}\n",
            "type Encoder[T any, U any] interface {\n",
            "    Encode(in T) (U, error)\n",
            "}\n",
            "type Coder[T any, U any] interface {\n",
            "    Decoder[T, U]\n",
            "    Encoder[T, U]\n",
            "}\n",
            "type Closer interface {\n",
            "    Close(force bool) error\n",
            "}\n",
            "type File interface {\n",
            "    Closer\n",
            "    io.Reader\n",
            "    Name() string\n",
            "}\n",
            "type Bytes interface {\n",
            "    Decoder[string, map[string][]byte]\n",
            "}\n",
        );

        let hir = file(source).expect("valid Go should extract");
        let coder = &hir.types[2];
        assert_eq!(coder.methods, ["Decode", "Encode"]);
        let coder_sigs: Vec<(&str, usize, &[String])> = coder
            .method_sigs
            .iter()
            .map(|sig| {
                (
                    sig.name.as_str(),
                    sig.param_types.len(),
                    sig.return_types.as_slice(),
                )
            })
            .collect();
        assert_eq!(
            coder_sigs,
            [
                ("Decode", 1, ["T".to_owned(), "error".to_owned()].as_slice()),
                ("Encode", 1, ["U".to_owned(), "error".to_owned()].as_slice()),
            ]
        );
        assert_eq!(coder.method_sigs[0].param_types, ["U"]);
        assert_eq!(hir.types[0].method_sigs[0].param_types, ["U"]);
        assert_eq!(
            hir.types[5].method_sigs[0].param_types,
            ["map[string][]byte"]
        );

        let closer = &hir.types[3];
        assert_eq!(closer.method_sigs[0].param_types, ["bool"]);

        let file_iface = &hir.types[4];
        assert_eq!(file_iface.methods, ["Name", "Close"]);
        let sig_names: Vec<&str> = file_iface
            .method_sigs
            .iter()
            .map(|sig| sig.name.as_str())
            .collect();
        assert_eq!(sig_names, ["Name", "Close"]);
    }

    #[test]
    fn records_constraints_visibility_arity_and_arg_counts() {
        let source = concat!(
            "package set\n",
            "\n",
            "type Item interface {\n",
            "    Key() string\n",
            "}\n",
            "type Set[T Item, K comparable] struct {\n",
            "    items map[K]T\n",
            "}\n",
            "type Pair[A, B any] struct{}\n",
            "func (s *Set[E, _]) Add(item E) { s.helper(item.Key(), 1) }\n",
            "func (p Pair[A, B]) swap() {}\n",
            "func Sum[N ~int | ~float64](xs ...N) N { return Sum(xs...) }\n",
            "func Keys[S fmt.Stringer](s S) { log(two()) }\n",
        );

        let hir = file(source).expect("valid Go should extract");
        assert_eq!(hir.types[1].type_params, ["T Item", "K"]);
        assert_eq!(hir.types[2].type_params, ["A", "B"]);

        // The interface's method is a bodyless declaration owned by the interface.
        let key = &hir.callables[0];
        assert_eq!(
            (key.name.as_str(), key.owner_type.as_deref(), key.has_body),
            ("Key", Some("Item"), false)
        );
        assert_eq!(key.return_types, ["string"]);
        let add = &hir.callables[1];
        assert_eq!(add.type_params, ["E Item", "_"]);
        assert_eq!(add.visibility, Visibility::Public);
        let swap = &hir.callables[2];
        assert_eq!(swap.type_params, Vec::<String>::new());
        assert_eq!(swap.visibility, Visibility::Module);
        let sum = &hir.callables[3];
        assert_eq!(sum.type_params, ["N"]);
        assert!(sum.is_variadic);
        assert!(!add.is_variadic);
        assert_eq!(hir.callables[4].type_params, ["S fmt.Stringer"]);

        let counts: Vec<(&str, Option<u32>)> = hir
            .calls
            .iter()
            .map(|call| (call.callee.as_str(), call.arg_count))
            .collect();
        assert_eq!(
            counts,
            [
                ("helper", Some(2)),
                ("Key", Some(0)),
                ("Sum", None),
                ("log", None),
                ("two", Some(0)),
            ]
        );
    }

    #[test]
    fn types_function_values_named_results_and_conversions() {
        let source = concat!(
            "package app\n",
            "\n",
            "import (\n",
            "    \"math/rand/v2\"\n",
            "    \"gopkg.in/yaml.v3\"\n",
            ")\n",
            "\n",
            "func (i *iter[I, PI]) Next(handler grpc.UnaryHandler, args ...Arg) (kv *KV) {\n",
            "    ctx, cancel := context.WithTimeout(ctx, d)\n",
            "    defer cancel()\n",
            "    put := i.backend.Put(ctx)\n",
            "    put(kv)\n",
            "    handler(ctx)\n",
            "    PI(&i.index).Close()\n",
            "    return kv\n",
            "}\n",
        );

        let hir = file(source).expect("valid Go should extract");
        assert_eq!(hir.imports[0].alias.as_deref(), Some("rand"));
        assert_eq!(hir.imports[1].alias.as_deref(), Some("yaml"));

        let binding_type = |name: &str| {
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
        assert_eq!(binding_type("cancel"), explicit("func()"));
        assert_eq!(
            binding_type("put"),
            Some(BindingSource::CallReturn {
                expr: "i.backend.Put(ctx)".to_owned(),
                return_index: 0,
            })
        );
        assert_eq!(binding_type("handler"), explicit("func()"));
        assert_eq!(binding_type("args"), explicit("[]Arg"));
        assert_eq!(binding_type("kv"), explicit("*KV"));

        let callees: Vec<&str> = hir.calls.iter().map(|call| call.callee.as_str()).collect();
        assert!(!callees.contains(&"PI"));
        assert!(callees.contains(&"Close"));

        let ctx = hir
            .bindings
            .iter()
            .find(|binding| binding.name == "ctx")
            .expect("ctx binding");
        let with_timeout = hir
            .calls
            .iter()
            .find(|call| call.callee == "WithTimeout")
            .expect("WithTimeout call");
        assert!(with_timeout.span.start_byte < ctx.scope_span.start_byte);
    }

    #[test]
    fn normalizes_literal_and_dereferenced_receivers() {
        let source = concat!(
            "package app\n",
            "\n",
            "func (c *cats) Less(i, j int) bool {\n",
            "    value{}.Other()\n",
            "    (&value{n: 1}).Other()\n",
            "    new(list[K, V]).Init()\n",
            "    (h).run()\n",
            "    h.kids.items.Get()\n",
            "    (&h.data).Seek()\n",
            "    return (*c)[i].Name() < (*c)[j].Name()\n",
            "}\n",
        );

        let hir = file(source).expect("valid Go should extract");
        let qualifiers: Vec<(&str, &str)> = hir
            .calls
            .iter()
            .map(|call| {
                (
                    call.qualifier.as_deref().unwrap_or(""),
                    call.callee.as_str(),
                )
            })
            .collect();
        assert_eq!(
            qualifiers,
            [
                ("(value)(_)", "Other"),
                ("(*value)(_)", "Other"),
                ("(*list[K, V])(_)", "Init"),
                ("", "new"),
                ("h", "run"),
                ("h.kids.items", "Get"),
                ("h.data", "Seek"),
                ("c[i]", "Name"),
                ("c[j]", "Name"),
            ]
        );
    }

    #[test]
    fn records_uncalled_function_values_as_references() {
        let source = concat!(
            "package app\n",
            "\n",
            "func (w *worker) start(cw *CloudWatch, n int) func() {\n",
            "    time.AfterFunc(d, w.tick)\n",
            "    p.DefineFunc(\"Not\", parseNot[E])\n",
            "    runtime.SetFinalizer(d, (*localDirectory).Close)\n",
            "    _ = new(T)\n",
            "    c := &Command{Args: NoArgs, obs: cw.counters.Observe, n: 1}\n",
            "    cb = alwaysRetry\n",
            "    hits += v.Hits\n",
            "    get := c.Get\n",
            "    cmd := c.Cmd()\n",
            "    use(cmd)\n",
            "    return defaultUsageFunc\n",
            "}\n",
        );

        let hir = file(source).expect("valid Go should extract");
        let references: Vec<(&str, &str, &[String])> = hir
            .calls
            .iter()
            .filter(|call| call.function_reference)
            .map(|call| {
                (
                    call.qualifier.as_deref().unwrap_or(""),
                    call.callee.as_str(),
                    call.type_args.as_slice(),
                )
            })
            .collect();
        let none: &[String] = &[];
        let elem = ["E".to_owned()];
        assert_eq!(
            references,
            [
                ("", "d", none),
                ("w", "tick", none),
                ("", "parseNot", &elem[..]),
                ("", "d", none),
                ("localDirectory", "Close", none),
                ("", "NoArgs", none),
                ("cw.counters", "Observe", none),
                ("", "alwaysRetry", none),
                ("c", "Get", none),
                ("", "cmd", none),
                ("", "defaultUsageFunc", none),
            ]
        );
        // Passing `cmd` is not calling it, so it keeps the type `c.Cmd()` returns.
        let cmd = hir.bindings.iter().find(|binding| binding.name == "cmd");
        assert!(cmd.is_some_and(|binding| matches!(
            binding.source,
            BindingSource::CallReturn {
                expr: _,
                return_index: 0
            }
        )));
    }

    #[test]
    fn erases_array_lengths_and_records_constraints() {
        let source = concat!(
            "package app\n",
            "\n",
            "type node struct {\n",
            "    children [ntCatchAll + 1]nodes\n",
            "    index    map[[2]int]*[4]Set[T]\n",
            "}\n",
            "\n",
            "type FlagBase[T any, V ValueCreator[T]] struct {\n",
            "    value V\n",
            "}\n",
        );

        let hir = file(source).expect("valid Go should extract");
        let node = hir.types.iter().find(|ty| ty.name == "node").expect("node");
        let field_type = |name: &str| {
            node.fields
                .iter()
                .find(|field| field.name.as_deref() == Some(name))
                .map(|field| field.type_name.as_str())
        };
        assert_eq!(field_type("children"), Some("[]nodes"));
        assert_eq!(field_type("index"), Some("map[[]int]*[]Set[T]"));

        let flag = hir
            .types
            .iter()
            .find(|ty| ty.name == "FlagBase")
            .expect("FlagBase");
        let constraints: Vec<&str> = flag
            .fields
            .iter()
            .filter(|field| {
                field
                    .name
                    .as_deref()
                    .is_some_and(|name| name.starts_with("#constraint#"))
            })
            .map(|field| field.type_name.as_str())
            .collect();
        assert_eq!(constraints, ["ValueCreator"]);
    }

    #[test]
    fn aliases_of_same_file_functions_are_function_values() {
        let source = concat!(
            "package app\n",
            "\n",
            "var Show = DefaultShow\n",
            "var other = count\n",
            "\n",
            "func DefaultShow() {}\n",
            "\n",
            "func run(c *Comparer, opts []Opt) {\n",
            "    show := DefaultShow\n",
            "    cmp := c.Compare\n",
            "    for _, opt := range opts {\n",
            "        opt(any(c))\n",
            "    }\n",
            "    show()\n",
            "    cmp()\n",
            "}\n",
        );

        let hir = file(source).expect("valid Go should extract");
        for name in ["Show", "show"] {
            let binding = hir
                .bindings
                .iter()
                .find(|binding| binding.name == name)
                .expect(name);
            assert!(matches!(
                &binding.source,
                BindingSource::FunctionValue { target } if target == "DefaultShow"
            ));
        }
        let source_of = |name: &str| {
            &hir.bindings
                .iter()
                .find(|binding| binding.name == name)
                .expect(name)
                .source
        };
        assert!(matches!(
            source_of("opt"),
            BindingSource::ExplicitType { type_name } if type_name == "func()"
        ));
        // A called method value stays a member read: the core follows it to the method (or,
        // for a function-typed field, reports the call through the value).
        assert!(matches!(
            source_of("cmp"),
            BindingSource::FieldAccess { expr } if expr == "c.Compare"
        ));
        let other = hir
            .bindings
            .iter()
            .find(|binding| binding.name == "other")
            .expect("other");
        assert!(matches!(&other.source, BindingSource::Alias { target: _ }));
        assert!(hir.calls.iter().all(|call| call.callee != "any"));
    }

    #[test]
    fn pkg_var_set_bindings_and_never_builds_filtering() {
        let source = concat!(
            "package app\n",
            "import \"example.com/lib\"\n",
            "var localHook = helper\n",
            "func helper() {}\n",
            "func init() {\n",
            "    lib.Hook = helper\n",
            "    localHook = helper\n",
            "}\n",
        );
        let hir = file(source).expect("valid Go");
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "{set}Hook"
                && binding.enclosing_callable.is_none()
                && binding.source
                    == BindingSource::FunctionValue {
                        target: "helper".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "{set-in}Hook"
                && binding.enclosing_callable.is_none()
                && binding.source
                    == BindingSource::Alias {
                        target: "lib".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "{set}localHook" && binding.enclosing_callable.is_none()
        }));

        let ignored = format!("//go:build ignore\n\n{source}");
        let ignored_hir = file(&ignored).expect("valid ignored Go");
        assert!(ignored_hir.bindings.iter().all(|binding| {
            !binding.name.starts_with(GO_PKG_VAR_SET_PREFIX)
                && !binding.name.starts_with(GO_PKG_VAR_SET_IN_PREFIX)
        }));
    }

    #[test]
    fn method_values_expressions_and_multivar_literals_extract() {
        let source = concat!(
            "package p\n",
            "type T struct{}\n",
            "func (T) M() {}\n",
            "func (T) N() {}\n",
            "var mv = T{}.M\n",
            "var mv2 = (&T{}).M\n",
            "var me = T.N\n",
            "var x1, x2 = func() { a() }, func() { b() }\n",
            "func a() {}\n",
            "func b() {}\n",
            "func use() { me(T{}) }\n",
        );
        let hir = file(source).expect("valid Go");
        let mv = hir
            .bindings
            .iter()
            .find(|binding| binding.name == "mv")
            .expect("mv");
        assert_eq!(
            mv.source,
            BindingSource::FieldAccess {
                expr: "(T)(_).M".to_owned()
            }
        );
        let mv2 = hir
            .bindings
            .iter()
            .find(|binding| binding.name == "mv2")
            .expect("mv2");
        assert_eq!(
            mv2.source,
            BindingSource::FieldAccess {
                expr: "(*T)(_).M".to_owned()
            }
        );
        let me_call = hir
            .calls
            .iter()
            .find(|call| call.callee == "me")
            .expect("me(T{})");
        assert_eq!(me_call.arg_count, Some(0));
        assert!(hir.callables.iter().any(|callable| callable.name == "x1"));
        assert!(hir.callables.iter().any(|callable| callable.name == "x2"));
    }

    #[test]
    fn returned_values_hoist_closures_and_call_result_callees() {
        let source = concat!(
            "package p\n",
            "func helper() {}\n",
            "func fallback() {}\n",
            "func Maybe(ok bool) func() {\n",
            "    if ok { return helper }\n",
            "    return func() { fallback() }\n",
            "}\n",
            "func Id(x int) int { return x }\n",
            "func call() { Maybe(true)() }\n",
        );
        let hir = file(source).expect("valid Go");
        let maybe = hir
            .callables
            .iter()
            .find(|callable| callable.name == "Maybe")
            .expect("Maybe");
        assert_eq!(maybe.returned_values.len(), 2);
        assert!(
            hir.callables
                .iter()
                .any(|callable| callable.name.starts_with("Maybe#ret"))
        );
        let id = hir
            .callables
            .iter()
            .find(|callable| callable.name == "Id")
            .expect("Id");
        assert_eq!(id.returned_values.len(), 0);
        assert!(hir.calls.iter().any(|call| call.callee == "Maybe(true)"));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "Maybe(true)"
                && matches!(
                    &binding.source,
                    BindingSource::CallReturn {
                        expr,
                        return_index: 0
                    } if expr == "Maybe(true)"
                )
        }));
    }

    #[test]
    fn anonymous_struct_locals_params_and_receivers_synthesize() {
        let source = concat!(
            "package p\n",
            "type Inner struct{}\n",
            "func (Inner) Ping() {}\n",
            "var globalAnon = struct{ Inner }{}\n",
            "func take(x struct{ Inner }) { x.Ping() }\n",
            "func run() {\n",
            "    s := struct{ Inner }{}\n",
            "    s.Ping()\n",
            "    (struct{ *Inner }{}).Ping()\n",
            "}\n",
        );
        let hir = file(source).expect("valid Go");
        let anon_count = hir
            .types
            .iter()
            .filter(|decl| decl.name.starts_with("__anon_"))
            .count();
        assert_eq!(anon_count, 4, "{:?}", hir.types);
        let take = hir
            .callables
            .iter()
            .find(|callable| callable.name == "take")
            .expect("take");
        assert!(take.params[0].type_name.starts_with("__anon_"));
    }
}
