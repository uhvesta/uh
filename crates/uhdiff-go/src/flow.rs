//! Intraprocedural reaching-assignments flow pass for Go local function values.
//!
//! Replaces ad-hoc local reassignment handling with a per-callable forward dataflow analysis
//! tracking each function-valued local variable's reaching assignments across blocks,
//! conditionals, loops (fixed-point iteration), switches/selects (including `fallthrough`),
//! labeled `break`/`continue`, `defer`, `goto` fallback, and closure captures.

use alloc::collections::{BTreeMap, BTreeSet};

use uhdiff_hir::edge::PossibleReason;
use uhdiff_hir::hir::{self, Binding, BindingSource};
use uhdiff_hir::parse::treesitter::Span;

use crate::ast::{AstNode, fields, for_each_named_child, kinds, three_fields, two_fields};
use crate::body;

/// Maximum concrete reaching assignments tracked per variable before widening to unknown.
const MAX_REACHING_VALUES: usize = 32;
/// Maximum fixed-point iterations for a single loop before widening.
const MAX_LOOP_ITERS: usize = 16;

/// One value returned at a `return` identifier expression, as resolved by flow analysis.
#[derive(Debug, Clone)]
pub(crate) struct ReturnTarget {
    /// Concrete binding source for the reaching assignment, or `None` when unknown.
    source: Option<BindingSource>,
    /// Byte range `(start_byte, end_byte)` of a `func_literal` RHS, if this assignment came
    /// directly from a function literal.
    func_literal_range: Option<(u32, u32)>,
}

impl ReturnTarget {
    /// Returns the concrete binding source for this reaching assignment, if any.
    pub(crate) const fn source(&self) -> Option<&BindingSource> {
        self.source.as_ref()
    }

    /// Returns the byte range `(start_byte, end_byte)` of a `func_literal` RHS, if any.
    pub(crate) const fn func_literal_range(&self) -> Option<(u32, u32)> {
        self.func_literal_range
    }
}

/// Flow-analysis summary for a single callable, used by `extract_returned_values`.
#[derive(Debug, Default)]
pub(crate) struct FlowResult {
    /// Reaching targets recorded for `identifier` expressions directly inside `return` statements,
    /// keyed by `(start_byte, end_byte)` of the returned identifier.
    return_uses: BTreeMap<(u32, u32), (Vec<ReturnTarget>, bool)>,
}

impl FlowResult {
    /// Returns `(targets, has_unknown)` for the returned identifier at `span`, if tracked by flow.
    pub(crate) fn return_targets(&self, span: Span) -> Option<(&[ReturnTarget], bool)> {
        self.return_uses
            .get(&(span.start_byte, span.end_byte))
            .map(|(targets, has_unknown)| (targets.as_slice(), *has_unknown))
    }
}

/// One declaration or assignment value for a tracked local variable.
#[derive(Debug, Clone)]
struct AssignVal {
    /// Concrete function/alias/field-access source, or `None` for `Unknown`.
    source: Option<BindingSource>,
    /// Source span of the declaration or assignment statement.
    span: Span,
    /// Byte range of a `func_literal` RHS, if this value came from one.
    func_literal_range: Option<(u32, u32)>,
}

/// A tracked local variable or parameter in a callable.
#[derive(Debug)]
struct VarInfo {
    /// Variable identifier name.
    name: String,
    /// Scope span covering uses of this variable (`min(start_byte)..end_byte`).
    decl_scope: Span,
    /// Declaration span of the earliest binding for this variable.
    decl_span: Span,
    /// Indices in `hir.bindings` belonging to this variable before flow rewriting.
    initial_binding_indices: Vec<usize>,
    /// Initial declarations `(decl_start_byte, assign_indices)` in source order.
    decl_entries: Vec<(u32, Vec<usize>)>,
    /// Whether this variable originally had a non-concrete base binding (`ExplicitType`,
    /// `CallReturn`, `CollectionElem`, etc.).
    has_base_non_func_binding: bool,
    /// Whether this variable was reassigned (`=`, `<-`, or same-block `:=` redeclaration).
    reassigned: bool,
    /// All assignment/declaration values for this variable.
    assignments: Vec<AssignVal>,
}

/// Lattice element for a single variable: a set of `AssignIdx`s plus an `unknown` flag.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct ReachingSet {
    /// Indices into [`VarInfo::assignments`].
    values: BTreeSet<usize>,
    /// Whether an unmodelled / unknown value path may reach this point.
    has_unknown: bool,
}

impl ReachingSet {
    /// Returns a singleton reaching set for assignment `idx`.
    fn single(idx: usize, is_unknown: bool) -> Self {
        let mut values = BTreeSet::new();
        if !is_unknown {
            let _inserted: bool = values.insert(idx);
        }
        Self {
            values,
            has_unknown: is_unknown,
        }
    }

    /// Joins `other` into `self`.
    fn join_from(&mut self, other: &Self) {
        self.has_unknown |= other.has_unknown;
        for &idx in &other.values {
            if self.values.len() >= MAX_REACHING_VALUES {
                self.has_unknown = true;
                break;
            }
            let _inserted: bool = self.values.insert(idx);
        }
    }
}

/// Per-variable flow state vector.
type State = Vec<ReachingSet>;

/// Normal/abrupt exit summary from transferring a statement or block.
#[derive(Debug)]
struct FlowOut {
    /// State falling through normally, or `None` when every path terminates abruptly.
    fallthrough_state: Option<State>,
    /// `(optional_label, state)` at `break` statements escaping this node.
    breaks: Vec<(Option<String>, State)>,
    /// `(optional_label, state)` at `continue` statements escaping this node.
    continues: Vec<(Option<String>, State)>,
    /// States exiting via `fallthrough` in a `switch` case.
    fallthroughs: Vec<State>,
}

impl FlowOut {
    /// Normal completion with `state`.
    const fn normal(state: State) -> Self {
        Self {
            fallthrough_state: Some(state),
            breaks: Vec::new(),
            continues: Vec::new(),
            fallthroughs: Vec::new(),
        }
    }

    /// Abrupt termination with no fallthrough state.
    const fn terminated() -> Self {
        Self {
            fallthrough_state: None,
            breaks: Vec::new(),
            continues: Vec::new(),
            fallthroughs: Vec::new(),
        }
    }
}

/// Runs intraprocedural reaching-assignments analysis over `body_node` for `callable_idx`,
/// rewriting local function-value bindings in `hir.bindings` with exact `scope_span`,
/// `exclusive_with`, and `possible` metadata.
pub(crate) fn run(
    body_node: AstNode<'_>,
    source: &str,
    callable_idx: usize,
    hir: &mut hir::File,
) -> FlowResult {
    let mut vars = collect_vars(body_node, callable_idx, hir);
    if vars.is_empty() {
        return FlowResult::default();
    }

    let assign_sites = collect_assignments(body_node, source, &mut vars, hir);
    let any_reassigned = vars.iter().any(|var| var.reassigned);
    let any_return_id = has_return_identifiers(body_node);
    if !any_reassigned && !any_return_id {
        return FlowResult::default();
    }

    let use_sites = collect_use_sites(callable_idx, &vars, hir);
    let return_id_sites = collect_return_identifier_sites(body_node, source, &vars);

    let all_scope_assignments: Vec<ReachingSet> = vars
        .iter()
        .map(|var| {
            let mut set = ReachingSet::default();
            for (idx, assign) in var.assignments.iter().enumerate() {
                if assign.source.is_some() {
                    if set.values.len() >= MAX_REACHING_VALUES {
                        set.has_unknown = true;
                        break;
                    }
                    let _inserted: bool = set.values.insert(idx);
                } else {
                    set.has_unknown = true;
                }
            }
            set
        })
        .collect();

    let mut runner = Runner {
        source,
        vars: &vars,
        assign_sites: &assign_sites,
        use_sites: &use_sites,
        return_id_sites: &return_id_sites,
        all_scope_assignments: &all_scope_assignments,
        active_closure_writes: vec![ReachingSet::default(); vars.len()],
        recorded_uses: BTreeMap::new(),
        recorded_returns: BTreeMap::new(),
        record_uses: true,
        in_closure: false,
    };

    let init_state = vec![ReachingSet::default(); vars.len()];
    let _out = runner.transfer_stmt(body_node, init_state, None);

    // If `body_node` contains a `goto_statement` (outside nested `func_literal`s), union all
    // assignments in scope for every reassigned variable at every use of that variable.
    if contains_goto(body_node) {
        for (var_id, var) in vars.iter().enumerate() {
            if !var.reassigned {
                continue;
            }
            let Some(union_set) = all_scope_assignments.get(var_id) else {
                continue;
            };
            for &(span, use_var) in &use_sites {
                if use_var == var_id {
                    let _prev = runner
                        .recorded_uses
                        .insert((span.start_byte, span.end_byte, var_id), union_set.clone());
                }
            }
            for &(span, ret_var) in &return_id_sites {
                if ret_var == var_id {
                    let _prev = runner.recorded_returns.insert(
                        (span.start_byte, span.end_byte),
                        (var_id, union_set.clone()),
                    );
                }
            }
        }
    }

    let result = build_flow_result(&vars, &runner.recorded_returns);
    if any_reassigned {
        rewrite_bindings(callable_idx, &vars, &use_sites, &runner.recorded_uses, hir);
    }
    result
}

/// Groups initial local bindings of `callable_idx` into [`VarInfo`] entries.
fn collect_vars(body_node: AstNode<'_>, callable_idx: usize, hir: &hir::File) -> Vec<VarInfo> {
    let mut lit_ranges: Vec<(u32, (u32, u32))> = Vec::new();
    collect_func_literal_decl_ranges(body_node, &mut lit_ranges);

    let mut groups: BTreeMap<(String, u32), Vec<usize>> = BTreeMap::new();
    for (idx, binding) in hir.bindings.iter().enumerate() {
        if binding.enclosing_callable != Some(callable_idx) || binding.name.starts_with('{') {
            continue;
        }
        groups
            .entry((binding.name.clone(), binding.scope_span.end_byte))
            .or_default()
            .push(idx);
    }

    let mut vars = Vec::new();
    for ((name, _end_byte), mut indices) in groups {
        indices.sort_by_key(|&idx| {
            hir.bindings.get(idx).map_or((0, 0), |binding| {
                (binding.span.start_byte, binding.scope_span.start_byte)
            })
        });
        let Some(first) = indices.first().and_then(|&idx| hir.bindings.get(idx)) else {
            continue;
        };
        let mut min_scope_start = first.scope_span;
        for &idx in &indices {
            if let Some(binding) = hir.bindings.get(idx)
                && binding.scope_span.start_byte < min_scope_start.start_byte
            {
                min_scope_start = binding.scope_span;
            }
        }
        let decl_span = first.span;
        let mut assignments = Vec::new();
        let mut decl_entries: Vec<(u32, Vec<usize>)> = Vec::new();
        let mut has_base_non_func_binding = false;
        for &idx in &indices {
            let Some(binding) = hir.bindings.get(idx) else {
                continue;
            };
            let concrete = is_concrete_func_source(hir, &binding.source);
            if !concrete {
                has_base_non_func_binding = true;
            }
            let func_literal_range = if matches!(
                &binding.source,
                BindingSource::FunctionValue { target } if target == "<closure>"
            ) {
                lit_ranges
                    .iter()
                    .find(|&&(decl_start, _)| decl_start == binding.span.start_byte)
                    .map(|&(_, range)| range)
            } else {
                None
            };
            let assign_idx = assignments.len();
            assignments.push(AssignVal {
                source: concrete.then(|| binding.source.clone()),
                span: binding.span,
                func_literal_range,
            });
            // A single function-table declaration emits multiple bindings (the table's
            // ExplicitType plus one FunctionValue per entry) sharing `binding.span.start_byte`.
            if let Some((_, group)) = decl_entries
                .last_mut()
                .filter(|(start, _)| *start == binding.span.start_byte)
            {
                group.push(assign_idx);
            } else {
                decl_entries.push((binding.span.start_byte, vec![assign_idx]));
            }
        }
        let reassigned = decl_entries.len() > 1;
        vars.push(VarInfo {
            name,
            decl_scope: min_scope_start,
            decl_span,
            initial_binding_indices: indices,
            decl_entries,
            has_base_non_func_binding,
            reassigned,
            assignments,
        });
    }
    vars
}

/// Records `(decl_start_byte, (lit_start_byte, lit_end_byte))` for `short_var_declaration` and
/// `var_spec` nodes whose RHS contains a `func_literal`.
fn collect_func_literal_decl_ranges(node: AstNode<'_>, out: &mut Vec<(u32, (u32, u32))>) {
    let ks = kinds();
    let fs = fields();
    let kind_id = node.kind_id();
    if ks.is_walk_leaf(kind_id) {
        return;
    }
    if kind_id == ks.short_var_declaration {
        if let Some(right) = node.child_by_field_id(fs.right) {
            for_each_named_child(right, |rhs| {
                if rhs.kind_id() == ks.func_literal {
                    out.push((node.byte_range().0, rhs.byte_range()));
                }
            });
        }
    } else if kind_id == ks.var_spec {
        if let Some(value) = node.child_by_field_id(fs.value) {
            for_each_named_child(value, |rhs| {
                if rhs.kind_id() == ks.func_literal {
                    out.push((node.byte_range().0, rhs.byte_range()));
                }
            });
        }
    } else {
        // Recurse below.
    }
    for_each_named_child(node, |child| collect_func_literal_decl_ranges(child, out));
}

/// Returns `true` for concrete function-value [`BindingSource`] variants tracked as known targets.
const fn is_concrete_func_source(_hir: &hir::File, source: &BindingSource) -> bool {
    matches!(
        source,
        BindingSource::FunctionValue { target: _ }
            | BindingSource::Alias { target: _ }
            | BindingSource::FieldAccess { expr: _ }
    )
}

/// Pre-collects all `=` assignments and `receive_statement` (`case f = <-ch:`) assignments
/// inside `body_node`, mapping `(target_start, target_end, var_id)` -> `assign_idx`.
fn collect_assignments(
    body_node: AstNode<'_>,
    source: &str,
    vars: &mut [VarInfo],
    hir: &mut hir::File,
) -> BTreeMap<(u32, u32, usize), usize> {
    let mut map = BTreeMap::new();
    collect_assignments_walk(body_node, source, vars, hir, &mut map);
    map
}

/// Recursive walker for [`collect_assignments`].
fn collect_assignments_walk(
    node: AstNode<'_>,
    source: &str,
    vars: &mut [VarInfo],
    hir: &mut hir::File,
    map: &mut BTreeMap<(u32, u32, usize), usize>,
) {
    let ks = kinds();
    let kind_id = node.kind_id();
    if ks.is_walk_leaf(kind_id) {
        return;
    }
    if kind_id == ks.assignment_statement {
        record_assignment_stmt(node, source, vars, &mut hir.types, map);
    } else if kind_id == ks.communication_case {
        record_non_decl_receive(node, source, vars, map);
    } else if kind_id == ks.range_clause {
        record_non_decl_range(node, source, vars, map);
    } else {
        // Recurse below.
    }

    for_each_named_child(node, |child| {
        collect_assignments_walk(child, source, vars, hir, map);
    });
}

/// Records `=` assignments from an `assignment_statement` into `vars` and `map`.
fn record_assignment_stmt(
    node: AstNode<'_>,
    source: &str,
    vars: &mut [VarInfo],
    types: &mut Vec<hir::TypeDecl>,
    map: &mut BTreeMap<(u32, u32, usize), usize>,
) {
    let ks = kinds();
    let fs = fields();
    let (op_opt, left_opt, right_opt) = three_fields(node, fs.operator, fs.left, fs.right);
    if op_opt.is_none_or(|op| op.text(source) != "=") {
        return;
    }
    let (Some(left), Some(right)) = (left_opt, right_opt) else {
        return;
    };
    let mut targets = Vec::new();
    for_each_named_child(left, |child| targets.push(child));
    let mut values = Vec::new();
    for_each_named_child(right, |child| values.push(child));
    let same_count = targets.len() == values.len();
    let stmt_span = node.span();
    for (idx, target) in targets.into_iter().enumerate() {
        if target.kind_id() != ks.identifier {
            continue;
        }
        let name = target.text(source);
        let Some(var_id) = resolve_innermost_var(vars, name, target.span()) else {
            continue;
        };
        let rhs_opt = same_count.then(|| values.get(idx).copied()).flatten();
        let (rhs_source, func_literal_range) = rhs_opt.map_or((None, None), |rhs| {
            classify_assignment_rhs(rhs, source, vars, types)
        });
        let Some(var) = vars.get_mut(var_id) else {
            continue;
        };
        var.reassigned = true;
        let assign_idx = var.assignments.len();
        var.assignments.push(AssignVal {
            source: rhs_source,
            span: stmt_span,
            func_literal_range,
        });
        let (start, end) = target.byte_range();
        let _prev = map.insert((start, end, var_id), assign_idx);
    }
}

/// Records non-`:=` `case f = <-ch:` assignments inside a `communication_case`.
fn record_non_decl_receive(
    node: AstNode<'_>,
    source: &str,
    vars: &mut [VarInfo],
    map: &mut BTreeMap<(u32, u32, usize), usize>,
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
    if source
        .get(left.end_byte()..right.start_byte())
        .is_none_or(|between| between.contains(":="))
    {
        return;
    }
    mark_targets_unknown(left, receive.span(), source, vars, map);
}

/// Records non-`:=` `for k, v = range ...` assignments inside a `range_clause`.
fn record_non_decl_range(
    node: AstNode<'_>,
    source: &str,
    vars: &mut [VarInfo],
    map: &mut BTreeMap<(u32, u32, usize), usize>,
) {
    let fs = fields();
    let (Some(left), Some(right)) = two_fields(node, fs.left, fs.right) else {
        return;
    };
    if source
        .get(left.end_byte()..right.start_byte())
        .is_none_or(|between| between.contains(":="))
    {
        return;
    }
    mark_targets_unknown(left, node.span(), source, vars, map);
}

/// Records unknown assignments for every identifier target in `left`.
fn mark_targets_unknown(
    left: AstNode<'_>,
    stmt_span: Span,
    source: &str,
    vars: &mut [VarInfo],
    map: &mut BTreeMap<(u32, u32, usize), usize>,
) {
    let ks = kinds();
    for_each_named_child(left, |target| {
        if target.kind_id() != ks.identifier {
            return;
        }
        let Some(var_id) = resolve_innermost_var(vars, target.text(source), target.span()) else {
            return;
        };
        if let Some(var) = vars.get_mut(var_id) {
            var.reassigned = true;
            let assign_idx = var.assignments.len();
            var.assignments.push(AssignVal {
                source: None,
                span: stmt_span,
                func_literal_range: None,
            });
            let (start, end) = target.byte_range();
            let _prev = map.insert((start, end, var_id), assign_idx);
        }
    });
}

/// Classifies the RHS of an `=` assignment for flow analysis.
fn classify_assignment_rhs(
    rhs: AstNode<'_>,
    source: &str,
    vars: &[VarInfo],
    types: &mut Vec<hir::TypeDecl>,
) -> (Option<BindingSource>, Option<(u32, u32)>) {
    let ks = kinds();
    let mut inner = rhs;
    while inner.kind_id() == ks.parenthesized_expression {
        let Some(child) = inner.named_child(0) else {
            break;
        };
        inner = child;
    }
    let kind_id = inner.kind_id();
    if kind_id == ks.func_literal {
        return (
            Some(BindingSource::FunctionValue {
                target: "<closure>".to_owned(),
            }),
            Some(inner.byte_range()),
        );
    }
    if kind_id == ks.identifier {
        let name = inner.text(source);
        // If `rhs` names an in-scope local variable or parameter, treat it as unknown static
        // target unless resolved through that local (prevents matching a same-named package fn).
        if resolve_innermost_var(vars, name, inner.span()).is_some() {
            return (None, None);
        }
        return (
            Some(BindingSource::Alias {
                target: name.to_owned(),
            }),
            None,
        );
    }
    if kind_id == ks.selector_expression {
        return (body::classify_expr(inner, source, 0, types), None);
    }
    (None, None)
}

/// Resolves `name` at `at` to the innermost [`VarInfo`] whose `decl_scope` covers `at`.
fn resolve_innermost_var(vars: &[VarInfo], name: &str, at: Span) -> Option<usize> {
    vars.iter()
        .enumerate()
        .filter(|(_, var)| {
            var.name == name
                && var.decl_scope.start_byte <= at.start_byte
                && at.end_byte <= var.decl_scope.end_byte
        })
        .min_by_key(|(_, var)| var.decl_scope.end_byte)
        .map(|(idx, _)| idx)
}

/// Collects `(call.span, var_id)` for every bare [`hir::CallSite`] of `callable_idx` inside a
/// tracked variable's `decl_scope`.
fn collect_use_sites(callable_idx: usize, vars: &[VarInfo], hir: &hir::File) -> Vec<(Span, usize)> {
    let mut uses = Vec::new();
    for call in &hir.calls {
        if call.enclosing_callable != Some(callable_idx) || call.qualifier.is_some() {
            continue;
        }
        if let Some(var_id) = resolve_innermost_var(vars, &call.callee, call.span) {
            uses.push((call.span, var_id));
        }
    }
    uses.sort_by_key(|(span, _)| (span.start_byte, span.end_byte));
    uses
}

/// Returns `true` if `body_node` contains any `return_statement` with an identifier expression
/// (outside nested `func_literal`s).
fn has_return_identifiers(node: AstNode<'_>) -> bool {
    let ks = kinds();
    let kind_id = node.kind_id();
    if kind_id == ks.func_literal || ks.is_walk_leaf(kind_id) {
        return false;
    }
    if kind_id == ks.return_statement {
        return true;
    }
    let mut found = false;
    for_each_named_child(node, |child| {
        if !found {
            found = has_return_identifiers(child);
        }
    });
    found
}

/// Collects `(expr_span, var_id)` for identifier expressions directly returned by `return`
/// statements in the outer callable body (not inside nested `func_literal`s).
fn collect_return_identifier_sites(
    node: AstNode<'_>,
    source: &str,
    vars: &[VarInfo],
) -> Vec<(Span, usize)> {
    let mut out = Vec::new();
    collect_return_ids_walk(node, source, vars, &mut out);
    out.sort_by_key(|(span, _)| (span.start_byte, span.end_byte));
    out
}

/// Recursive walker for [`collect_return_identifier_sites`].
fn collect_return_ids_walk(
    node: AstNode<'_>,
    source: &str,
    vars: &[VarInfo],
    out: &mut Vec<(Span, usize)>,
) {
    let ks = kinds();
    let kind_id = node.kind_id();
    if kind_id == ks.func_literal || ks.is_walk_leaf(kind_id) {
        return;
    }
    if kind_id == ks.return_statement {
        if let Some(list) = node.named_child(0) {
            for_each_named_child(list, |mut expr| {
                while expr.kind_id() == ks.parenthesized_expression {
                    let Some(inner) = expr.named_child(0) else {
                        break;
                    };
                    expr = inner;
                }
                if expr.kind_id() == ks.identifier
                    && let Some(var_id) =
                        resolve_innermost_var(vars, expr.text(source), expr.span())
                {
                    out.push((expr.span(), var_id));
                }
            });
        }
        return;
    }
    for_each_named_child(node, |child| {
        collect_return_ids_walk(child, source, vars, out);
    });
}

/// Returns `true` if `node` contains a `goto_statement` (outside nested `func_literal`s).
fn contains_goto(node: AstNode<'_>) -> bool {
    let ks = kinds();
    let kind_id = node.kind_id();
    if kind_id == ks.goto_statement {
        return true;
    }
    if kind_id == ks.func_literal || ks.is_walk_leaf(kind_id) {
        return false;
    }
    let mut found = false;
    for_each_named_child(node, |child| {
        if !found {
            found = contains_goto(child);
        }
    });
    found
}

/// Parsed header components of a `for_statement`.
#[derive(Debug)]
struct ForHeader<'tree> {
    /// Loop body block.
    body: Option<AstNode<'tree>>,
    /// Condition expression, if any.
    cond_expr: Option<AstNode<'tree>>,
    /// `range_clause`, if this is a `for ... range` loop.
    range_clause: Option<AstNode<'tree>>,
    /// Post-statement (`update`) of a `for_clause`, if any.
    update: Option<AstNode<'tree>>,
    /// Whether the loop header may exit via a falsy condition / exhausted range.
    has_cond: bool,
}

/// Stateful AST control-flow runner.
struct Runner<'ctx> {
    /// Go source text.
    source: &'ctx str,
    /// Tracked local variables.
    vars: &'ctx [VarInfo],
    /// Pre-collected `(target_start, target_end, var_id) -> assign_idx`.
    assign_sites: &'ctx BTreeMap<(u32, u32, usize), usize>,
    /// Sorted `(call_span, var_id)` call/reference sites.
    use_sites: &'ctx [(Span, usize)],
    /// Sorted `(ret_expr_span, var_id)` return identifier sites.
    return_id_sites: &'ctx [(Span, usize)],
    /// Union of all assignments in scope per `var_id` (for closure captures and `goto`).
    all_scope_assignments: &'ctx [ReachingSet],
    /// Writes made to outer variables by closures created so far.
    active_closure_writes: Vec<ReachingSet>,
    /// Recorded reaching sets per `(use_start, use_end, var_id)`.
    recorded_uses: BTreeMap<(u32, u32, usize), ReachingSet>,
    /// Recorded reaching sets per `(ret_start, ret_end)`.
    recorded_returns: BTreeMap<(u32, u32), (usize, ReachingSet)>,
    /// Whether to record uses into [`Self::recorded_uses`] / [`Self::recorded_returns`].
    record_uses: bool,
    /// Whether currently walking inside a `func_literal`.
    in_closure: bool,
}

impl Runner<'_> {
    /// Transfers a statement (or block / statement list) with optional enclosing `label`.
    fn transfer_stmt(
        &mut self,
        node: AstNode<'_>,
        mut state: State,
        label: Option<&str>,
    ) -> FlowOut {
        let ks = kinds();
        let kind_id = node.kind_id();
        if kind_id == ks.comment || kind_id == ks.empty_statement {
            return FlowOut::normal(state);
        }
        if kind_id == ks.block || kind_id == ks.statement_list {
            return self.transfer_stmt_seq(node, state);
        }
        if kind_id == ks.labeled_statement {
            return self.transfer_labeled(node, state);
        }
        if kind_id == ks.if_statement {
            return self.transfer_if(node, state);
        }
        if kind_id == ks.for_statement {
            return self.transfer_for(node, state, label);
        }
        if kind_id == ks.expression_switch_statement
            || kind_id == ks.type_switch_statement
            || kind_id == ks.select_statement
        {
            return self.transfer_switch_or_select(node, state, label);
        }
        if kind_id == ks.return_statement {
            if let Some(list) = node.named_child(0) {
                self.eval_expr(list, &mut state);
            }
            return FlowOut::terminated();
        }
        if kind_id == ks.break_statement || kind_id == ks.continue_statement {
            return self.transfer_jump(node, state, kind_id == ks.break_statement);
        }
        if kind_id == ks.fallthrough_statement {
            return FlowOut {
                fallthrough_state: None,
                breaks: Vec::new(),
                continues: Vec::new(),
                fallthroughs: vec![state],
            };
        }
        if kind_id == ks.short_var_declaration {
            self.transfer_short_var_decl(node, &mut state);
            return FlowOut::normal(state);
        }
        if kind_id == ks.var_declaration {
            self.transfer_var_decl(node, &mut state);
            return FlowOut::normal(state);
        }
        if kind_id == ks.assignment_statement {
            self.transfer_assignment(node, &mut state);
            return FlowOut::normal(state);
        }
        // `defer_statement`, `go_statement`, `expression_statement`, `send_statement`,
        // `inc_dec_statement`, `const_declaration`, etc.: evaluate expressions in source order.
        self.eval_expr(node, &mut state);
        FlowOut::normal(state)
    }

    /// Transfers a `labeled_statement`, consuming `break <label>` exits targeting it.
    fn transfer_labeled(&mut self, node: AstNode<'_>, state: State) -> FlowOut {
        let ks = kinds();
        let fs = fields();
        let lbl_text = node
            .child_by_field_id(fs.label)
            .map(|lbl| lbl.text(self.source));
        let mut inner_stmt = None;
        for_each_named_child(node, |child| {
            if child.kind_id() != ks.label_name && inner_stmt.is_none() {
                inner_stmt = Some(child);
            }
        });
        let Some(stmt) = inner_stmt else {
            return FlowOut::normal(state);
        };
        let mut out = self.transfer_stmt(stmt, state, lbl_text);
        let mut consumed_breaks = Vec::new();
        let mut remaining_breaks = Vec::new();
        for (brk_lbl, brk_st) in out.breaks {
            if brk_lbl.as_deref() == lbl_text {
                consumed_breaks.push(brk_st);
            } else {
                remaining_breaks.push((brk_lbl, brk_st));
            }
        }
        out.breaks = remaining_breaks;
        for brk_st in consumed_breaks {
            join_opt_state(&mut out.fallthrough_state, brk_st);
        }
        out
    }

    /// Transfers a `break_statement` or `continue_statement`.
    fn transfer_jump(&self, node: AstNode<'_>, state: State, is_break: bool) -> FlowOut {
        let ks = kinds();
        let target = node
            .named_child(0)
            .filter(|child| child.kind_id() == ks.label_name)
            .map(|child| child.text(self.source).to_owned());
        if is_break {
            FlowOut {
                fallthrough_state: None,
                breaks: vec![(target, state)],
                continues: Vec::new(),
                fallthroughs: Vec::new(),
            }
        } else {
            FlowOut {
                fallthrough_state: None,
                breaks: Vec::new(),
                continues: vec![(target, state)],
                fallthroughs: Vec::new(),
            }
        }
    }

    /// Transfers a sequence of statements (`block` or `statement_list`).
    fn transfer_stmt_seq(&mut self, container: AstNode<'_>, state: State) -> FlowOut {
        let mut cur = Some(state);
        let mut breaks = Vec::new();
        let mut continues = Vec::new();
        let mut fallthroughs = Vec::new();
        for_each_named_child(container, |stmt| {
            let st = match cur.take() {
                Some(active) => active,
                None => vec![ReachingSet::default(); self.vars.len()],
            };
            let out = self.transfer_stmt(stmt, st, None);
            cur = out.fallthrough_state;
            breaks.extend(out.breaks);
            continues.extend(out.continues);
            fallthroughs.extend(out.fallthroughs);
        });
        FlowOut {
            fallthrough_state: cur,
            breaks,
            continues,
            fallthroughs,
        }
    }

    /// Transfers an `if_statement`.
    fn transfer_if(&mut self, node: AstNode<'_>, mut state: State) -> FlowOut {
        let fs = fields();
        if let Some(init) = node.child_by_field_id(fs.initializer) {
            let init_out = self.transfer_stmt(init, state, None);
            state = init_out
                .fallthrough_state
                .unwrap_or_else(|| vec![ReachingSet::default(); self.vars.len()]);
        }
        if let Some(cond) = node.child_by_field_id(fs.condition) {
            self.eval_expr(cond, &mut state);
        }
        let then_out = node.child_by_field_id(fs.consequence).map_or_else(
            || FlowOut::normal(state.clone()),
            |block| self.transfer_stmt(block, state.clone(), None),
        );
        let else_out = match node.child_by_field_id(fs.alternative) {
            Some(alt) => self.transfer_stmt(alt, state, None),
            None => FlowOut::normal(state),
        };

        let mut fallthrough_state = then_out.fallthrough_state;
        if let Some(else_st) = else_out.fallthrough_state {
            join_opt_state(&mut fallthrough_state, else_st);
        }
        let mut breaks = then_out.breaks;
        breaks.extend(else_out.breaks);
        let mut continues = then_out.continues;
        continues.extend(else_out.continues);
        let mut fallthroughs = then_out.fallthroughs;
        fallthroughs.extend(else_out.fallthroughs);
        FlowOut {
            fallthrough_state,
            breaks,
            continues,
            fallthroughs,
        }
    }

    /// Transfers a `for_statement` using fixed-point iteration over loop back-edges.
    fn transfer_for(
        &mut self,
        node: AstNode<'_>,
        mut entry_state: State,
        label: Option<&str>,
    ) -> FlowOut {
        let header = self.parse_for_header(node, &mut entry_state);
        let prev_record = self.record_uses;
        self.record_uses = false;
        let mut header_in = entry_state.clone();
        let mut loop_breaks: Vec<State> = Vec::new();

        for _ in 0..MAX_LOOP_ITERS {
            let (body_out, next_breaks) = self.run_for_iteration(&header, header_in.clone(), label);
            let mut back_edge = body_out.fallthrough_state;
            for (cont_lbl, cont_st) in body_out.continues {
                if cont_lbl.is_none() || cont_lbl.as_deref() == label {
                    join_opt_state(&mut back_edge, cont_st);
                }
            }
            if let Some(post) = header.update
                && let Some(st) = back_edge.take()
            {
                back_edge = self.transfer_stmt(post, st, None).fallthrough_state;
            }
            let mut next_header = entry_state.clone();
            if let Some(back) = back_edge {
                join_states(&mut next_header, &back);
            }
            let converged = next_header == header_in && next_breaks.len() == loop_breaks.len();
            header_in = next_header;
            loop_breaks = next_breaks;
            if converged {
                break;
            }
        }

        // Final recording pass at the converged fixed point.
        self.record_uses = prev_record;
        let (final_out, consumed_breaks) =
            self.run_for_iteration(&header, header_in.clone(), label);
        if let Some(post) = header.update
            && let Some(st) = final_out.fallthrough_state
        {
            drop(self.transfer_stmt(post, st, None));
        }

        let mut exit_state: Option<State> = header.has_cond.then_some(header_in);
        for brk_st in consumed_breaks {
            join_opt_state(&mut exit_state, brk_st);
        }
        let outer_breaks: Vec<_> = final_out
            .breaks
            .into_iter()
            .filter(|(brk_lbl, _)| brk_lbl.is_some() && brk_lbl.as_deref() != label)
            .collect();
        let outer_continues: Vec<_> = final_out
            .continues
            .into_iter()
            .filter(|(cont_lbl, _)| cont_lbl.is_some() && cont_lbl.as_deref() != label)
            .collect();
        FlowOut {
            fallthrough_state: exit_state,
            breaks: outer_breaks,
            continues: outer_continues,
            fallthroughs: Vec::new(),
        }
    }

    /// Parses `for_statement` header parts and evaluates pre-loop initializer / range RHS.
    fn parse_for_header<'tree>(
        &mut self,
        node: AstNode<'tree>,
        entry_state: &mut State,
    ) -> ForHeader<'tree> {
        let ks = kinds();
        let fs = fields();
        let body = node.child_by_field_id(fs.body);
        let mut for_clause = None;
        let mut range_clause = None;
        let mut cond_expr = None;
        for_each_named_child(node, |child| {
            let ck = child.kind_id();
            if body.is_some_and(|blk| child.byte_range() == blk.byte_range()) || ck == ks.comment {
                return;
            }
            if ck == ks.for_clause {
                for_clause = Some(child);
            } else if ck == ks.range_clause {
                range_clause = Some(child);
            } else {
                cond_expr = Some(child);
            }
        });

        let mut has_cond = cond_expr.is_some() || range_clause.is_some();
        let update = for_clause.and_then(|fc| {
            if let Some(init) = fc.child_by_field_id(fs.initializer) {
                let init_out = self.transfer_stmt(init, entry_state.clone(), None);
                *entry_state = init_out
                    .fallthrough_state
                    .unwrap_or_else(|| vec![ReachingSet::default(); self.vars.len()]);
            }
            if let Some(cond) = fc.child_by_field_id(fs.condition) {
                cond_expr = Some(cond);
                has_cond = true;
            }
            fc.child_by_field_id(fs.update)
        });
        if let Some(rc) = range_clause
            && let Some(right) = rc.child_by_field_id(fs.right)
        {
            self.eval_expr(right, entry_state);
        }
        ForHeader {
            body,
            cond_expr,
            range_clause,
            update,
            has_cond,
        }
    }

    /// Evaluates one iteration of `header` starting from `state`, returning `(body_out,
    /// consumed_breaks)`.
    fn run_for_iteration(
        &mut self,
        header: &ForHeader<'_>,
        mut state: State,
        label: Option<&str>,
    ) -> (FlowOut, Vec<State>) {
        if let Some(cond) = header.cond_expr {
            self.eval_expr(cond, &mut state);
        }
        if let Some(rc) = header.range_clause {
            self.apply_range_lhs(rc, &mut state);
        }
        let body_out = match header.body {
            Some(blk) => self.transfer_stmt(blk, state, None),
            None => FlowOut::normal(state),
        };
        let consumed_breaks = body_out
            .breaks
            .iter()
            .filter(|(brk_lbl, _)| brk_lbl.is_none() || brk_lbl.as_deref() == label)
            .map(|(_, st)| st.clone())
            .collect();
        (body_out, consumed_breaks)
    }

    /// Applies `=` assignment of range variables (`for k, v = range ...`) to `state`.
    fn apply_range_lhs(&self, range_clause: AstNode<'_>, state: &mut State) {
        let ks = kinds();
        let fs = fields();
        if let Some(left) = range_clause.child_by_field_id(fs.left) {
            for_each_named_child(left, |target| {
                let (t_start, t_end) = target.byte_range();
                if target.kind_id() == ks.identifier
                    && let Some(var_id) =
                        resolve_innermost_var(self.vars, target.text(self.source), target.span())
                    && let Some(&assign_idx) = self.assign_sites.get(&(t_start, t_end, var_id))
                    && let Some(slot) = state.get_mut(var_id)
                {
                    *slot = ReachingSet::single(assign_idx, true);
                }
            });
        }
    }

    /// Transfers `expression_switch_statement`, `type_switch_statement`, or `select_statement`.
    fn transfer_switch_or_select(
        &mut self,
        node: AstNode<'_>,
        mut state: State,
        label: Option<&str>,
    ) -> FlowOut {
        let ks = kinds();
        let fs = fields();
        let kind_id = node.kind_id();
        if let Some(init) = node.child_by_field_id(fs.initializer) {
            let init_out = self.transfer_stmt(init, state, None);
            state = init_out
                .fallthrough_state
                .unwrap_or_else(|| vec![ReachingSet::default(); self.vars.len()]);
        }
        if let Some(tag) = node.child_by_field_id(fs.value) {
            self.eval_expr(tag, &mut state);
        }

        let mut cases = Vec::new();
        for_each_named_child(node, |child| {
            let ck = child.kind_id();
            if ck == ks.expression_case
                || ck == ks.type_case
                || ck == ks.communication_case
                || ck == ks.default_case
            {
                cases.push(child);
            }
        });

        let mut has_default = false;
        let mut pending_fallthrough: Option<State> = None;
        let mut exit_state: Option<State> = None;
        let mut outer_breaks = Vec::new();
        let mut outer_continues = Vec::new();

        for case_node in cases {
            if case_node.kind_id() == ks.default_case {
                has_default = true;
            }
            let mut case_in = state.clone();
            if let Some(ft_in) = pending_fallthrough.take() {
                join_states(&mut case_in, &ft_in);
            }
            self.eval_case_header(case_node, &mut case_in);

            let mut case_out = FlowOut::normal(case_in);
            for_each_named_child(case_node, |child| {
                if child.kind_id() == ks.statement_list {
                    let cur = case_out
                        .fallthrough_state
                        .take()
                        .unwrap_or_else(|| vec![ReachingSet::default(); self.vars.len()]);
                    case_out = self.transfer_stmt_seq(child, cur);
                }
            });

            for ft in case_out.fallthroughs {
                join_opt_state(&mut pending_fallthrough, ft);
            }
            if let Some(ft) = case_out.fallthrough_state {
                join_opt_state(&mut exit_state, ft);
            }
            for (brk_lbl, brk_st) in case_out.breaks {
                if brk_lbl.is_none() || brk_lbl.as_deref() == label {
                    join_opt_state(&mut exit_state, brk_st);
                } else {
                    outer_breaks.push((brk_lbl, brk_st));
                }
            }
            outer_continues.extend(case_out.continues);
        }

        if let Some(dangling_ft) = pending_fallthrough {
            join_opt_state(&mut exit_state, dangling_ft);
        }
        if kind_id != ks.select_statement && !has_default {
            join_opt_state(&mut exit_state, state);
        }
        FlowOut {
            fallthrough_state: exit_state,
            breaks: outer_breaks,
            continues: outer_continues,
            fallthroughs: Vec::new(),
        }
    }

    /// Evaluates a switch/select case header expression or receive assignment.
    fn eval_case_header(&mut self, case_node: AstNode<'_>, case_in: &mut State) {
        let ks = kinds();
        let fs = fields();
        let ck = case_node.kind_id();
        if ck == ks.expression_case
            && let Some(val) = case_node.child_by_field_id(fs.value)
        {
            self.eval_expr(val, case_in);
        } else if ck == ks.communication_case
            && let Some(comm) = case_node.child_by_field_id(fs.communication)
        {
            self.eval_expr(comm, case_in);
            if comm.kind_id() == ks.receive_statement
                && let Some(left) = comm.child_by_field_id(fs.left)
            {
                for_each_named_child(left, |target| {
                    let (t_start, t_end) = target.byte_range();
                    if target.kind_id() == ks.identifier
                        && let Some(var_id) = resolve_innermost_var(
                            self.vars,
                            target.text(self.source),
                            target.span(),
                        )
                        && let Some(&assign_idx) = self.assign_sites.get(&(t_start, t_end, var_id))
                        && let Some(slot) = case_in.get_mut(var_id)
                    {
                        *slot = ReachingSet::single(assign_idx, true);
                    }
                });
            }
        } else {
            // `type_case` or `default_case`.
        }
    }

    /// Transfers a `short_var_declaration` (`a, b := expr`).
    fn transfer_short_var_decl(&mut self, node: AstNode<'_>, state: &mut State) {
        let ks = kinds();
        let fs = fields();
        let (Some(left), Some(right)) = two_fields(node, fs.left, fs.right) else {
            return;
        };
        self.eval_expr(right, state);
        let (decl_start, _) = node.byte_range();
        for_each_named_child(left, |target| {
            if target.kind_id() != ks.identifier {
                return;
            }
            let Some(var_id) =
                resolve_innermost_var(self.vars, target.text(self.source), target.span()).or_else(
                    || find_var_declared_at(self.vars, target.text(self.source), decl_start),
                )
            else {
                return;
            };
            self.apply_decl_entry(var_id, decl_start, state);
        });
    }

    /// Transfers a `var_declaration`.
    fn transfer_var_decl(&mut self, node: AstNode<'_>, state: &mut State) {
        let ks = kinds();
        let fs = fields();
        let mut handle_spec = |spec: AstNode<'_>| {
            if let Some(value) = spec.child_by_field_id(fs.value) {
                self.eval_expr(value, state);
            }
            let (decl_start, _) = spec.byte_range();
            for_each_named_child(spec, |child| {
                if child.kind_id() != ks.identifier {
                    return;
                }
                if let Some(var_id) =
                    find_var_declared_at(self.vars, child.text(self.source), decl_start)
                {
                    self.apply_decl_entry(var_id, decl_start, state);
                }
            });
        };
        for_each_named_child(node, |child| {
            let ck = child.kind_id();
            if ck == ks.var_spec {
                handle_spec(child);
            } else if ck == ks.var_spec_list {
                for_each_named_child(child, |spec| {
                    if spec.kind_id() == ks.var_spec {
                        handle_spec(spec);
                    }
                });
            } else {
                // Comment.
            }
        });
    }

    /// Initializes `state[var_id]` from the declaration entry at `decl_start`.
    fn apply_decl_entry(&self, var_id: usize, decl_start: u32, state: &mut State) {
        let Some(var) = self.vars.get(var_id) else {
            return;
        };
        let Some((_, assign_indices)) = var
            .decl_entries
            .iter()
            .find(|(start, _)| *start == decl_start)
        else {
            return;
        };
        let mut reaching = ReachingSet::default();
        let mut has_concrete = false;
        for &assign_idx in assign_indices {
            let is_unknown = var
                .assignments
                .get(assign_idx)
                .is_none_or(|assign| assign.source.is_none());
            if is_unknown {
                continue;
            }
            has_concrete = true;
            if reaching.values.len() >= MAX_REACHING_VALUES {
                reaching.has_unknown = true;
                break;
            }
            let _inserted: bool = reaching.values.insert(assign_idx);
        }
        if !has_concrete {
            reaching.has_unknown = true;
        }
        if let Some(slot) = state.get_mut(var_id) {
            *slot = reaching;
        }
    }

    /// Transfers an `assignment_statement`.
    fn transfer_assignment(&mut self, node: AstNode<'_>, state: &mut State) {
        let ks = kinds();
        let fs = fields();
        let (op_opt, left_opt, right_opt) = three_fields(node, fs.operator, fs.left, fs.right);
        if let Some(left) = left_opt {
            for_each_named_child(left, |target| {
                if target.kind_id() != ks.identifier {
                    self.eval_expr(target, state);
                }
            });
        }
        if let Some(right) = right_opt {
            self.eval_expr(right, state);
        }
        if op_opt.is_none_or(|op| op.text(self.source) != "=") {
            return;
        }
        let Some(left) = left_opt else {
            return;
        };
        for_each_named_child(left, |target| {
            if target.kind_id() != ks.identifier {
                return;
            }
            let Some(var_id) =
                resolve_innermost_var(self.vars, target.text(self.source), target.span())
            else {
                return;
            };
            let (t_start, t_end) = target.byte_range();
            let Some(&assign_idx) = self.assign_sites.get(&(t_start, t_end, var_id)) else {
                return;
            };
            let is_unknown = self
                .vars
                .get(var_id)
                .and_then(|var| var.assignments.get(assign_idx))
                .is_none_or(|assign| assign.source.is_none());
            if let Some(slot) = state.get_mut(var_id) {
                *slot = ReachingSet::single(assign_idx, is_unknown);
            }
        });
    }

    /// Evaluates an expression subtree, recording variable uses and handling nested
    /// `func_literal`s.
    fn eval_expr(&mut self, node: AstNode<'_>, state: &mut State) {
        let ks = kinds();
        let kind_id = node.kind_id();
        if kind_id == ks.func_literal {
            self.transfer_func_literal(node, state);
            return;
        }
        if self.record_uses {
            self.record_node_uses(node.span(), state);
        }
        if ks.is_walk_leaf(kind_id) {
            return;
        }
        for_each_named_child(node, |child| self.eval_expr(child, state));
    }

    /// Evaluates a `func_literal`, initializing captured outer variables to all assignments in
    /// their scope and recording any writes back onto `outer_state` / `active_closure_writes`.
    fn transfer_func_literal(&mut self, lit_node: AstNode<'_>, outer_state: &mut State) {
        let fs = fields();
        let Some(body) = lit_node.child_by_field_id(fs.body) else {
            return;
        };
        let lit_span = lit_node.span();
        let mut closure_state = outer_state.clone();
        for (var_id, var) in self.vars.iter().enumerate() {
            if var.decl_scope.start_byte <= lit_span.start_byte
                && lit_span.end_byte <= var.decl_scope.end_byte
                && let Some(all_set) = self.all_scope_assignments.get(var_id)
                && let Some(slot) = closure_state.get_mut(var_id)
            {
                *slot = all_set.clone();
            }
        }
        let prev_in_closure = self.in_closure;
        self.in_closure = true;
        drop(self.transfer_stmt(body, closure_state, None));
        self.in_closure = prev_in_closure;

        // If this closure assigns to an outer variable, record those written values as active
        // closure writes from this point forward in the outer function.
        for (&(_start, _end, var_id), &assign_idx) in self.assign_sites {
            let Some(var) = self.vars.get(var_id) else {
                continue;
            };
            let Some(assign) = var.assignments.get(assign_idx) else {
                continue;
            };
            if assign.span.start_byte >= lit_span.start_byte
                && assign.span.end_byte <= lit_span.end_byte
                && var.decl_scope.start_byte <= lit_span.start_byte
                && lit_span.end_byte <= var.decl_scope.end_byte
            {
                let written = ReachingSet::single(assign_idx, assign.source.is_none());
                if let Some(active) = self.active_closure_writes.get_mut(var_id) {
                    active.join_from(&written);
                }
                if let Some(outer_slot) = outer_state.get_mut(var_id) {
                    outer_slot.join_from(&written);
                }
            }
        }
    }

    /// Records reaching sets for any use site or return identifier whose span equals `span`.
    fn record_node_uses(&mut self, span: Span, state: &[ReachingSet]) {
        let key_start = span.start_byte;
        let key_end = span.end_byte;
        let first_use = self
            .use_sites
            .partition_point(|(site, _)| (site.start_byte, site.end_byte) < (key_start, key_end));
        for &(use_span, var_id) in self.use_sites.get(first_use..).unwrap_or_default() {
            if (use_span.start_byte, use_span.end_byte) != (key_start, key_end) {
                break;
            }
            if let Some(mut set) = state.get(var_id).cloned() {
                if !self.in_closure
                    && let Some(closure_writes) = self.active_closure_writes.get(var_id)
                {
                    set.join_from(closure_writes);
                }
                let entry = self
                    .recorded_uses
                    .entry((use_span.start_byte, use_span.end_byte, var_id))
                    .or_default();
                entry.join_from(&set);
            }
        }

        if !self.in_closure {
            let first_ret = self.return_id_sites.partition_point(|(site, _)| {
                (site.start_byte, site.end_byte) < (key_start, key_end)
            });
            for &(ret_span, var_id) in self.return_id_sites.get(first_ret..).unwrap_or_default() {
                if (ret_span.start_byte, ret_span.end_byte) != (key_start, key_end) {
                    break;
                }
                if let Some(mut set) = state.get(var_id).cloned() {
                    if let Some(closure_writes) = self.active_closure_writes.get(var_id) {
                        set.join_from(closure_writes);
                    }
                    let entry = self
                        .recorded_returns
                        .entry((ret_span.start_byte, ret_span.end_byte))
                        .or_insert_with(|| (var_id, ReachingSet::default()));
                    entry.1.join_from(&set);
                }
            }
        }
    }
}

/// Finds the [`VarInfo`] declared at `decl_start` with `name`.
fn find_var_declared_at(vars: &[VarInfo], name: &str, decl_start: u32) -> Option<usize> {
    vars.iter().position(|var| {
        var.name == name
            && var
                .decl_entries
                .iter()
                .any(|(start, _)| *start == decl_start)
    })
}

/// Joins `src` into `dst`.
fn join_states(dst: &mut State, src: &State) {
    for (dst_slot, src_slot) in dst.iter_mut().zip(src.iter()) {
        dst_slot.join_from(src_slot);
    }
}

/// Joins `src` into an optional `dst`.
fn join_opt_state(dst: &mut Option<State>, src: State) {
    match dst {
        Some(existing) => join_states(existing, &src),
        None => *dst = Some(src),
    }
}

/// Builds the [`FlowResult`] returned to `extract_returned_values`.
fn build_flow_result(
    vars: &[VarInfo],
    recorded_returns: &BTreeMap<(u32, u32), (usize, ReachingSet)>,
) -> FlowResult {
    let mut return_uses = BTreeMap::new();
    for (&key, (var_id, set)) in recorded_returns {
        let Some(var) = vars.get(*var_id) else {
            continue;
        };
        let mut targets = Vec::new();
        for &assign_idx in &set.values {
            if let Some(assign) = var.assignments.get(assign_idx) {
                targets.push(ReturnTarget {
                    source: assign.source.clone(),
                    func_literal_range: assign.func_literal_range,
                });
            }
        }
        let _prev = return_uses.insert(key, (targets, set.has_unknown));
    }
    FlowResult { return_uses }
}

/// Rewrites `hir.bindings` for every reassigned local variable using the computed reaching
/// sets, preserving `var.decl_scope` and emitting exact `exclusive_with` and `possible`.
fn rewrite_bindings(
    callable_idx: usize,
    vars: &[VarInfo],
    use_sites: &[(Span, usize)],
    recorded_uses: &BTreeMap<(u32, u32, usize), ReachingSet>,
    hir: &mut hir::File,
) {
    let mut drop_indices: BTreeSet<usize> = BTreeSet::new();
    let mut added: Vec<Binding> = Vec::new();

    for (var_id, var) in vars.iter().enumerate() {
        if !var.reassigned {
            continue;
        }
        for &idx in &var.initial_binding_indices {
            let keep_non_func = hir.bindings.get(idx).is_some_and(|binding| {
                !is_concrete_func_source(hir, &binding.source) && var.has_base_non_func_binding
            });
            if keep_non_func {
                if let Some(binding) = hir.bindings.get_mut(idx) {
                    binding.scope_span = var.decl_scope;
                }
            } else {
                let _inserted: bool = drop_indices.insert(idx);
            }
        }
        emit_var_bindings(
            callable_idx,
            var_id,
            var,
            use_sites,
            recorded_uses,
            &mut added,
        );
    }

    if !drop_indices.is_empty() {
        let mut at = 0_usize;
        hir.bindings.retain(|_| {
            let keep = !drop_indices.contains(&at);
            at = at.saturating_add(1);
            keep
        });
    }
    hir.bindings.extend(added);
}

/// Emits flow-precise [`Binding`]s for a single reassigned [`VarInfo`] into `added`.
fn emit_var_bindings(
    callable_idx: usize,
    var_id: usize,
    var: &VarInfo,
    use_sites: &[(Span, usize)],
    recorded_uses: &BTreeMap<(u32, u32, usize), ReachingSet>,
    added: &mut Vec<Binding>,
) {
    let var_uses: Vec<Span> = use_sites
        .iter()
        .filter_map(|&(span, uid)| (uid == var_id).then_some(span))
        .collect();

    if var_uses.is_empty() {
        if !var.has_base_non_func_binding
            && let Some(first_src) = var
                .assignments
                .iter()
                .find_map(|assign| assign.source.clone())
        {
            added.push(Binding::new(
                var.name.clone(),
                first_src,
                Some(callable_idx),
                var.decl_scope,
                var.decl_span,
            ));
        }
        return;
    }

    let mut any_use_empty = false;
    let mut non_empty_uses: Vec<Span> = Vec::new();
    for &use_span in &var_uses {
        let reaching = recorded_uses
            .get(&(use_span.start_byte, use_span.end_byte, var_id))
            .cloned()
            .unwrap_or_default();
        if reaching.values.is_empty() {
            any_use_empty = true;
        } else {
            non_empty_uses.push(use_span);
        }
    }

    if any_use_empty && !var.has_base_non_func_binding {
        let mut base = Binding::new(
            var.name.clone(),
            BindingSource::ExplicitType {
                type_name: "func()".to_owned(),
            },
            Some(callable_idx),
            var.decl_scope,
            var.decl_span,
        );
        base.exclusive_with = non_empty_uses;
        added.push(base);
    }

    for (assign_idx, assign) in var.assignments.iter().enumerate() {
        let Some(source) = assign.source.as_ref() else {
            continue;
        };
        let mut certain_uses = Vec::new();
        let mut possible_uses = Vec::new();
        for &use_span in &var_uses {
            let Some(reaching) =
                recorded_uses.get(&(use_span.start_byte, use_span.end_byte, var_id))
            else {
                continue;
            };
            if !reaching.values.contains(&assign_idx) {
                continue;
            }
            if reaching.values.len() == 1 && !reaching.has_unknown {
                certain_uses.push(use_span);
            } else {
                possible_uses.push(use_span);
            }
        }
        if !certain_uses.is_empty() {
            added.push(build_var_binding(
                var,
                assign,
                source.clone(),
                callable_idx,
                &var_uses,
                &certain_uses,
                None,
            ));
        }
        if !possible_uses.is_empty() {
            added.push(build_var_binding(
                var,
                assign,
                source.clone(),
                callable_idx,
                &var_uses,
                &possible_uses,
                Some(PossibleReason::ReassignableBinding),
            ));
        }
    }
}

/// Constructs a flow-precise [`Binding`] for one assignment reaching `reached_uses`.
fn build_var_binding(
    var: &VarInfo,
    assign: &AssignVal,
    source: BindingSource,
    callable_idx: usize,
    all_uses: &[Span],
    reached_uses: &[Span],
    possible: Option<PossibleReason>,
) -> Binding {
    let reaches_earlier = reached_uses
        .iter()
        .any(|span| span.start_byte < assign.span.start_byte);
    let span = if reaches_earlier {
        var.decl_span
    } else {
        assign.span
    };
    let mut binding = Binding::new(
        var.name.clone(),
        source,
        Some(callable_idx),
        var.decl_scope,
        span,
    );
    binding.possible = possible;
    binding.exclusive_with = all_uses
        .iter()
        .copied()
        .filter(|candidate| {
            !reached_uses.iter().any(|kept| {
                kept.start_byte == candidate.start_byte && kept.end_byte == candidate.end_byte
            })
        })
        .collect();
    binding
}

#[cfg(test)]
mod tests {
    use uhdiff_hir::edge::PossibleReason;
    use uhdiff_hir::hir::{BindingSource, File};
    use uhdiff_hir::parse::treesitter::Span;

    use crate::extract::file;

    fn visible_at(
        hir: &File,
        callable: usize,
        call_span: Span,
    ) -> Vec<(&str, Option<PossibleReason>)> {
        hir.bindings
            .iter()
            .filter(|binding| {
                binding.enclosing_callable == Some(callable)
                    && binding.name == "h"
                    && call_span.start_byte >= binding.scope_span.start_byte
                    && call_span.end_byte <= binding.scope_span.end_byte
                    && !binding.exclusive_with.iter().any(|reg| {
                        call_span.start_byte >= reg.start_byte && call_span.end_byte <= reg.end_byte
                    })
            })
            .filter_map(|binding| match &binding.source {
                BindingSource::FunctionValue { target } => {
                    Some((target.as_str(), binding.possible))
                }
                BindingSource::ExplicitType { type_name: _ }
                | BindingSource::CallReturn {
                    expr: _,
                    return_index: _,
                }
                | BindingSource::FieldAccess { expr: _ }
                | BindingSource::CollectionElem { collection: _ }
                | BindingSource::CollectionKey { collection: _ }
                | BindingSource::Alias { target: _ }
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
            })
            .collect()
    }

    #[test]
    fn flow_pass_tracks_strong_updates_unknown_joins_fallthrough_and_closures() {
        let source = concat!(
            "package p\n",
            "func a() {}\n",
            "func b() {}\n",
            "func c() {}\n",
            "func StraightLine() {\n",
            "    h := a\n",
            "    h()\n",
            "    h = b\n",
            "    h()\n",
            "    h = c\n",
            "    h()\n",
            "}\n",
            "func IfUnknown(cond bool) {\n",
            "    var h func()\n",
            "    if cond { h = a }\n",
            "    h()\n",
            "}\n",
            "func SwitchFallthrough(x int) {\n",
            "    var h func()\n",
            "    switch x {\n",
            "    case 1:\n",
            "        h = a\n",
            "        fallthrough\n",
            "    default:\n",
            "        h = b\n",
            "    }\n",
            "    h()\n",
            "}\n",
        );
        let hir = file(source).expect("valid Go should extract");
        let straight_idx = hir
            .callables
            .iter()
            .position(|callable| callable.name == "StraightLine")
            .expect("StraightLine");
        let straight_calls: Vec<_> = hir
            .calls
            .iter()
            .filter(|call| call.enclosing_callable == Some(straight_idx) && call.callee == "h")
            .collect();
        assert_eq!(straight_calls.len(), 3);
        assert_eq!(
            visible_at(&hir, straight_idx, straight_calls[0].span),
            [("a", None)]
        );
        assert_eq!(
            visible_at(&hir, straight_idx, straight_calls[1].span),
            [("b", None)]
        );
        assert_eq!(
            visible_at(&hir, straight_idx, straight_calls[2].span),
            [("c", None)]
        );

        let if_idx = hir
            .callables
            .iter()
            .position(|callable| callable.name == "IfUnknown")
            .expect("IfUnknown");
        let if_call = hir
            .calls
            .iter()
            .find(|call| call.enclosing_callable == Some(if_idx) && call.callee == "h")
            .expect("IfUnknown h()");
        assert_eq!(
            visible_at(&hir, if_idx, if_call.span),
            [("a", Some(PossibleReason::ReassignableBinding))]
        );

        let sw_idx = hir
            .callables
            .iter()
            .position(|callable| callable.name == "SwitchFallthrough")
            .expect("SwitchFallthrough");
        let sw_call = hir
            .calls
            .iter()
            .find(|call| call.enclosing_callable == Some(sw_idx) && call.callee == "h")
            .expect("SwitchFallthrough h()");
        assert_eq!(visible_at(&hir, sw_idx, sw_call.span), [("b", None)]);
    }
}
