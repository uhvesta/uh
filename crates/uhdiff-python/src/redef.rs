//! Module-level facts read straight off the syntax tree after lowering: the module's
//! `__all__` export list ([`hir::File::glob_exports`]) and the definitions a later
//! definition of the same name supersedes ([`hir::Callable::superseded_at`]).

use uhdiff_hir::hir;

use crate::ast::{AstNode, fields, for_each_named_child, kinds};
use crate::fx::{FxHashMap, FxHashSet};

/// One `def` statement of a scope, in source order.
struct Def {
    /// The function's name.
    name: String,
    /// Start byte of the statement (the decorators included), matching its callable's span.
    start_byte: u32,
    /// Start line of the statement.
    start_line: u32,
    /// Whether the definition carries decorators.
    decorated: bool,
    /// Start bytes of the blocks enclosing the statement, outermost first, within its scope.
    blocks: Vec<u32>,
}

/// Sets [`hir::Callable::superseded_at`] on every callable whose `def` statement is followed,
/// in the same scope, by another `def` of the same name that runs whenever it ran: one in
/// the same block or in a block enclosing it (`def f` inside `if x:`, then `def f` after the
/// `if`). Decorated definitions are never superseded: the decorator may have registered the
/// function (`@app.route`, `@f.register`, `@x.setter`) before the name was rebound.
pub(crate) fn mark_superseded(root: AstNode<'_>, src: &str, callables: &mut [hir::Callable]) {
    let by_start: FxHashMap<u32, usize> = callables
        .iter()
        .enumerate()
        .filter(|(_, callable)| !callable.is_initializer)
        .map(|(idx, callable)| (callable.span.start_byte, idx))
        .collect();
    let mut scopes = vec![root];
    while let Some(scope) = scopes.pop() {
        let mut defs = Vec::new();
        let mut blocks = vec![scope.start_byte_u32()];
        collect_defs(scope, src, &mut blocks, &mut defs, &mut scopes);
        for (idx, def) in defs.iter().enumerate() {
            let Some(&callable_idx) = by_start.get(&def.start_byte) else {
                continue;
            };
            if def.decorated {
                continue;
            }
            let superseding = defs.iter().skip(idx.saturating_add(1)).find(|other| {
                other.name == def.name
                    && def.blocks.starts_with(&other.blocks)
                    && by_start.contains_key(&other.start_byte)
            });
            if let (Some(later), Some(callable)) = (superseding, callables.get_mut(callable_idx)) {
                callable.superseded_at = Some(later.start_line);
            }
        }
    }
}

/// Collects the `def` statements of the scope whose statement list (or one nested in its
/// compound statements) is `node`, queueing nested function and class bodies as scopes.
fn collect_defs<'tree>(
    node: AstNode<'tree>,
    src: &str,
    blocks: &mut Vec<u32>,
    defs: &mut Vec<Def>,
    scopes: &mut Vec<AstNode<'tree>>,
) {
    let ks = kinds();
    let fs = fields();
    for_each_named_child(node, |child| {
        let kind_id = child.kind_id();
        let (inner, decorated) = if kind_id == ks.decorated_definition {
            (child.child_by_field_id(fs.definition), true)
        } else {
            (Some(child), false)
        };
        let Some(def) = inner else {
            return;
        };
        let def_kind = def.kind_id();
        if def_kind == ks.function_definition {
            if let Some(name) = def.child_by_field_id(fs.name) {
                let (start_line, start_byte) = child.start_line_and_byte();
                defs.push(Def {
                    name: name.text(src).to_owned(),
                    start_byte,
                    start_line,
                    decorated,
                    blocks: blocks.clone(),
                });
            }
            scopes.extend(def.child_by_field_id(fs.body));
        } else if def_kind == ks.class_definition {
            scopes.extend(def.child_by_field_id(fs.body));
        } else if kind_id == ks.block {
            blocks.push(child.start_byte_u32());
            collect_defs(child, src, blocks, defs, scopes);
            let _: Option<u32> = blocks.pop();
        } else if ks.is_nested_def_container(child) {
            collect_defs(child, src, blocks, defs, scopes);
        } else {
            // A simple statement or an expression: no definition in it.
        }
    });
}

/// What the module's `__all__` holds so far.
enum Exports {
    /// No `__all__` assignment seen.
    Unset,
    /// A list of literal names.
    Known(Vec<String>),
    /// Computed, or changed in a way the extractor does not follow.
    Dynamic,
}

/// The module's `__all__` when it is a list or tuple of string literals, assigned at module
/// level (also inside module-level `if`/`try` blocks) and extended only by `+=` of such a
/// list, `__all__.extend([...])`, `__all__.append("x")` or `__all__.remove("x")`. `None`
/// when the module has no `__all__` or computes it (`__all__ = a.__all__ + b.__all__`).
pub(crate) fn glob_exports(root: AstNode<'_>, src: &str) -> Option<Vec<String>> {
    let mut state = Exports::Unset;
    module_exports(root, src, &mut state);
    match state {
        Exports::Known(mut names) => {
            let mut seen = FxHashSet::default();
            names.retain(|name| seen.insert(name.clone()));
            Some(names)
        }
        Exports::Unset | Exports::Dynamic => None,
    }
}

/// Folds the `__all__` statements of a module-level statement list into `state`.
fn module_exports(node: AstNode<'_>, src: &str, state: &mut Exports) {
    let ks = kinds();
    for_each_named_child(node, |child| {
        let kind_id = child.kind_id();
        if kind_id == ks.expression_statement {
            if let Some(expr) = child.named_child(0) {
                export_statement(expr, src, state);
            }
        } else if kind_id == ks.function_definition
            || kind_id == ks.class_definition
            || kind_id == ks.decorated_definition
        {
            // Another scope.
        } else if ks.is_nested_def_container(child) {
            module_exports(child, src, state);
        } else {
            // Other statement.
        }
    });
}

/// Applies one module-level expression statement to the `__all__` state.
fn export_statement(expr: AstNode<'_>, src: &str, state: &mut Exports) {
    let ks = kinds();
    let fs = fields();
    let is_all = |node: Option<AstNode<'_>>| {
        node.is_some_and(|target| {
            target.kind_id() == ks.identifier && target.text(src) == "__all__"
        })
    };
    let kind_id = expr.kind_id();
    if kind_id == ks.assignment {
        if !is_all(expr.child_by_field_id(fs.left)) {
            return;
        }
        *state = expr
            .child_by_field_id(fs.right)
            .and_then(|right| literal_names(right, src))
            .map_or(Exports::Dynamic, Exports::Known);
    } else if kind_id == ks.augmented_assignment {
        if !is_all(expr.child_by_field_id(fs.left)) {
            return;
        }
        let plus = expr
            .child_by_field_id(fs.operator)
            .is_some_and(|op| op.text(src) == "+=");
        let added = expr
            .child_by_field_id(fs.right)
            .and_then(|right| literal_names(right, src))
            .filter(|_| plus);
        extend(state, added);
    } else if kind_id == ks.call {
        let Some(function) = expr.child_by_field_id(fs.function) else {
            return;
        };
        if function.kind_id() != ks.attribute || !is_all(function.child_by_field_id(fs.object)) {
            return;
        }
        let method = function
            .child_by_field_id(fs.attribute)
            .map_or("", |attr| attr.text(src));
        let arg = expr
            .child_by_field_id(fs.arguments)
            .filter(|args| args.named_child_count() == 1)
            .and_then(|args| args.named_child(0));
        match method {
            "extend" => extend(state, arg.and_then(|list| literal_names(list, src))),
            "append" => extend(
                state,
                arg.and_then(|name| string_value(name, src))
                    .map(|name| vec![name]),
            ),
            "remove" => match (arg.and_then(|name| string_value(name, src)), &mut *state) {
                (Some(name), Exports::Known(names)) => names.retain(|listed| *listed != name),
                _ => *state = Exports::Dynamic,
            },
            "sort" | "index" | "count" | "copy" => {}
            _ => *state = Exports::Dynamic,
        }
    } else {
        // Another expression statement.
    }
}

/// Appends `added` to a known list; anything else makes the list unknown.
fn extend(state: &mut Exports, added: Option<Vec<String>>) {
    match (added, &mut *state) {
        (Some(names), Exports::Known(listed)) => listed.extend(names),
        _ => *state = Exports::Dynamic,
    }
}

/// The names of a list or tuple of string literals (or a `+` of such lists).
fn literal_names(node: AstNode<'_>, src: &str) -> Option<Vec<String>> {
    let ks = kinds();
    let fs = fields();
    let kind_id = node.kind_id();
    if kind_id == ks.parenthesized_expression {
        return literal_names(node.named_child(0)?, src);
    }
    if kind_id == ks.binary_operator {
        if node.child_by_field_id(fs.operator)?.text(src) != "+" {
            return None;
        }
        let mut names = literal_names(node.child_by_field_id(fs.left)?, src)?;
        names.extend(literal_names(node.child_by_field_id(fs.right)?, src)?);
        return Some(names);
    }
    if kind_id != ks.list && kind_id != ks.tuple {
        return None;
    }
    let mut names = Vec::new();
    let mut ok = true;
    for_each_named_child(node, |item| {
        if item.kind_id() == ks.comment {
            return;
        }
        match string_value(item, src) {
            Some(name) => names.push(name),
            None => ok = false,
        }
    });
    ok.then_some(names)
}

/// The value of a plain one-line string literal (`"name"` / `'name'`) holding no escape.
fn string_value(node: AstNode<'_>, src: &str) -> Option<String> {
    let ks = kinds();
    if !ks.is_plain_string(node, node.kind_id(), src) {
        return None;
    }
    let text = node.text(src);
    let quote = text.chars().next()?;
    let inner = text.strip_prefix(quote)?.strip_suffix(quote)?;
    (!inner.is_empty() && !inner.contains(['\\', '"', '\'', '\n', '{'])).then(|| inner.to_owned())
}
