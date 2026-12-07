//! Lowers a parsed Starlark CST into the language-agnostic [`hir::File`].
//!
//! Beyond plain `def`s and call sites this models the Starlark/build constructs the
//! core resolver needs to see as ordinary functions, types and imports:
//!
//! - `load()` labels become file imports: `//pkg:f.bzl` (and `@//`, `@@//`) as
//!   `//pkg:f.bzl`, package-relative labels as `:f.bzl` (both mapped to repo-relative
//!   files by [`crate::resolve_label`]), and `@repo//...` stays an external label.
//! - Loaded symbols are called as `<local>.<symbol>()`, so the core resolves them against
//!   the loaded file (or external label) by their original name, even when aliased.
//! - `name = rule(implementation = _impl, ...)` (and `aspect`, `repository_rule`,
//!   `module_extension`, `macro`, `subrule`, `transition`) is a callable that calls its
//!   implementation function, and a type when it declares `provides` / attr `providers`.
//! - `Info = provider(...)` and module-level `ns = struct(...)` are types; calls through a
//!   same-file struct namespace (`ns.member()`) are rewritten to the member's function.
//!   Each function-valued struct member is also a method `ns.member` that calls its
//!   function, so `ns.member()` from a file that loads `ns` reaches it.
//! - Nested `def`s are callables named `outer.inner`.

use alloc::collections::{BTreeMap, BTreeSet};
use core::mem;

use seated_tree::SeatedTree;
use uhdiff_hir::edge::PossibleReason;
use uhdiff_hir::hir::{
    self, Binding, BindingSource, CallSite, Callable, CallableKind, Field, GeneratedName, Import,
    Param, TypeDecl, TypeKind,
};
use uhdiff_hir::parse::treesitter::{ParseError, ParsedTree, Span};

use crate::ast::{
    AstNode, TreeCursor, def_parts, fields, first_child, for_each_child, for_each_child_cursor,
    kinds, parse_with, two_fields,
};

/// Bazel's `native` module, which holds the native rules (`native.cc_library`).
const NATIVE: &str = "native";

/// Callee of a call through a value (`f()` with `f` a parameter): `f.__call__()`, the
/// convention the Python adapter shares.
const CALL_DUNDER: &str = "__call__";

/// Marks a module-level lambda among [`FileTables::factory_candidates`] (not an identifier).
const LAMBDA: &str = "<lambda>";

/// How many module-level `a = b` aliases a struct member is followed through.
const MAX_ALIAS_HOPS: u8 = 4;

/// Top-level functions that define a rule-like callable from an implementation function.
const RULE_DEF_FNS: &[&str] = &[
    "aspect",
    "macro",
    "module_extension",
    "repository_rule",
    "rule",
    "subrule",
    "transition",
];

/// The [`CALLBACK_KWARGS`] whose function Bazel itself runs for the rule or attribute that
/// lists it, whatever call they are written in (`attr.label(cfg = _transition)`): a call.
/// Any other callback keyword of a plain call names a value (`sorted(xs, key = _key)`).
const BAZEL_RUN_KWARGS: &[&str] = &["aspects", "cfg", "implementation", "init", "subrules"];

/// Keyword arguments whose identifier value is a function reference invoked by the callee.
/// Bazel's `cfg` (a transition), `aspects`, `subrules` and `init` (a provider's initializer)
/// name rule-like callables Bazel runs for the rule or attribute that lists them.
const CALLBACK_KWARGS: &[&str] = &[
    "aspects",
    "callback",
    "cfg",
    "cmp",
    "comparator",
    "fn",
    "func",
    "handler",
    "implementation",
    "init",
    "initializer",
    "key",
    "mapper",
    "pred",
    "predicate",
    "subrules",
    "transform",
];

/// How a `load()` label maps onto the workspace.
#[derive(Debug, Clone, PartialEq, Eq)]
enum LabelKind {
    /// A main-repository label, normalized to `//pkg:f.bzl`.
    Workspace(String),
    /// A label in another repository (`@repo//pkg:f.bzl`), kept verbatim.
    External(String),
    /// A label relative to the loading package, normalized to `:f.bzl`.
    Relative(String),
}

/// One symbol bound by a `load()` statement.
#[derive(Debug, Clone)]
struct LoadedSym {
    /// Original exported symbol name in the loaded file.
    symbol: String,
    /// Where the loaded file lives.
    kind: LabelKind,
}

/// File-wide symbol tables collected before lowering function bodies.
#[derive(Debug, Default)]
struct FileTables {
    /// Names of top-level `def`s and rule-like callables.
    top_fns: BTreeSet<String>,
    /// Local name -> loaded symbol.
    loads: BTreeMap<String, LoadedSym>,
    /// Module-level `ns = struct(member = target)` tables.
    structs: BTreeMap<String, BTreeMap<String, String>>,
    /// Module-level struct, provider and rule type names declared in this file.
    type_names: BTreeSet<String>,
    /// Module-level `alias = name` assignments (`_a = _f`).
    aliases: BTreeMap<String, String>,
    /// How many module-level assignments bind each name.
    assignment_counts: BTreeMap<String, u32>,
    /// Module-level `name = factory(_impl, ...)` assignments that pass a function of this
    /// file to a non-builtin call: candidate rule factories, with the identifiers passed.
    factory_candidates: Vec<(String, Vec<String>)>,
    /// Module-level names bound to the result of a rule factory call
    /// (`add_test = unittest.make(_add_test_impl)`): callables that run the factory call
    /// and, through it, the functions it was handed.
    factories: BTreeSet<String>,
    /// Module-level `name = ns.member` assignments of a function-named member: candidate
    /// re-exports, with the namespace identifier.
    member_alias_candidates: Vec<(String, String)>,
    /// Module-level re-exports of a member of a loaded namespace or of a struct of this file
    /// (`join = paths.join`): callables that call the member.
    member_aliases: BTreeSet<String>,
    /// Implementation functions of rule-like definitions: function name -> (the Bazel
    /// context type it is handed, that parameter's position).
    impl_ctx: BTreeMap<String, (&'static str, usize)>,
    /// Module-level `NAME = {"k": f, ...}` / `NAME = [f, g]` literals with identifier
    /// values: candidate dispatch tables, with those identifiers.
    table_candidates: Vec<(String, Vec<String>)>,
    /// Module-level dispatch tables: a once-assigned dict or list literal -> the functions of
    /// this file, and the loaded function-named symbols, among its values. `TABLE[k]()`
    /// calls one of them.
    function_tables: BTreeMap<String, Vec<String>>,
}

/// The Bazel context type a definition function hands its implementation, and the
/// parameter that receives it (`aspect` implementations take `(target, ctx)`).
fn definer_ctx(definer: &str) -> Option<(&'static str, usize)> {
    match definer {
        "rule" | "subrule" => Some(("ctx", 0)),
        "aspect" => Some(("ctx", 1)),
        "repository_rule" => Some(("repository_ctx", 0)),
        "module_extension" => Some(("module_ctx", 0)),
        _ => None,
    }
}

/// The Bazel context type conventionally held by a parameter named `name`.
fn conventional_ctx(name: &str) -> Option<&'static str> {
    match name {
        "ctx" => Some("ctx"),
        "rctx" | "repo_ctx" | "repository_ctx" => Some("repository_ctx"),
        "mctx" | "module_ctx" => Some("module_ctx"),
        _ => None,
    }
}

/// The module under which calls on Bazel's context objects are named
/// (`ext::bazel.ctx.actions.run`, `ext::bazel.repository_ctx.execute`).
const BAZEL_API: &str = "bazel";

/// One lexical function scope while walking bodies.
#[derive(Debug)]
struct Scope {
    /// Index into [`hir::File::callables`].
    callable: usize,
    /// Nested `def`s visible in this scope: short name -> qualified name.
    nested: BTreeMap<String, String>,
    /// Parameters and local variables (shadow file-level names).
    locals: BTreeSet<String>,
    /// Names assigned in the body (a subset of `locals`; parameters are not listed).
    assigned: BTreeSet<String>,
    /// Parameters holding one of Bazel's context objects, with its type (`ctx`,
    /// `repository_ctx`, `module_ctx`).
    ctx_params: BTreeMap<String, &'static str>,
    /// Span of the whole function (binding visibility scope).
    span: Span,
}

impl Scope {
    /// A scope for the callable at `callable` with the given locals.
    const fn new(callable: usize, nested: BTreeMap<String, String>, span: Span) -> Self {
        Self {
            callable,
            nested,
            locals: BTreeSet::new(),
            assigned: BTreeSet::new(),
            ctx_params: BTreeMap::new(),
            span,
        }
    }
}

/// Mutable lowering state for one file.
#[derive(Debug)]
struct Lowerer<'src> {
    /// Source text.
    source: &'src str,
    /// File-wide symbol tables.
    tables: FileTables,
    /// Active function scopes, innermost last.
    scopes: Vec<Scope>,
    /// Output HIR.
    hir: hir::File,
    /// Index of the file's `module_init` initializer ([`Callable::is_initializer`]), which
    /// owns the call sites of module-level code (BUILD targets, `MODULE.bazel` directives,
    /// `.bzl` top-level initializers), once one was needed.
    module_init: Option<usize>,
    /// Span of the module-level statement being lowered, outside any function scope.
    init_stmt: Option<Span>,
    /// First through last module-level statement holding a call `module_init` owns.
    init_span: Option<Span>,
    /// Loop variables of the comprehensions being walked, innermost last: local to the
    /// comprehension, they shadow every outer name only inside it.
    comp_locals: Vec<BTreeSet<String>>,
    /// Set while lowering a rule-like definition or a rule factory call
    /// (`x = rule(implementation = _impl)`, `x_test = unittest.make(_impl)`): the functions
    /// it is handed run when the defined callable does, so they are its calls, not
    /// references.
    defining: bool,
    /// `proto_library` targets of the file: name -> `srcs` literals.
    proto_srcs: BTreeMap<String, Vec<String>>,
    /// `go_proto_library` targets of the file: `(importpath, proto target labels)`.
    go_protos: Vec<(String, Vec<String>)>,
}

/// Parses Starlark source text and lowers it directly into a [`hir::File`].
///
/// # Errors
///
/// Returns [`ParseError`] if the Starlark parser cannot be initialized or fails to parse.
pub fn file(source: &str) -> Result<hir::File, ParseError> {
    parse_with(source, |parsed| tree_raw(parsed, source))
}

/// Lowers an already-parsed Starlark [`ParsedTree`] into a [`hir::File`].
#[must_use]
pub fn tree(_parsed: &ParsedTree, source: &str) -> hir::File {
    parse_with(source, |parsed| tree_raw(parsed, source)).unwrap_or_default()
}

/// Lowers a [`SeatedTree`] into a [`hir::File`] using cached integer kind/field IDs
/// and reusable cursor traversals.
fn tree_raw(parsed: &SeatedTree<'_>, source: &str) -> hir::File {
    let root = AstNode::new(parsed.root_node());
    let mut lowerer = Lowerer {
        source,
        tables: collect_tables(root, source),
        scopes: Vec::new(),
        hir: hir::File::default(),
        module_init: None,
        init_stmt: None,
        init_span: None,
        comp_locals: Vec::new(),
        defining: false,
        proto_srcs: BTreeMap::new(),
        go_protos: Vec::new(),
    };
    lowerer.lower_module(root);
    if let (Some(idx), Some(span)) = (lowerer.module_init, lowerer.init_span)
        && let Some(init) = lowerer.hir.callables.get_mut(idx)
    {
        init.span = span;
    }
    lowerer.hir
}

/// Returns the expression of a top-level `expression_statement`.
fn statement_expr(stmt: AstNode<'_>) -> Option<AstNode<'_>> {
    if stmt.kind_id() == kinds().expression_statement {
        first_child(stmt)
    } else {
        None
    }
}

/// Returns the callee identifier text of a `call` node whose function is a bare identifier.
fn simple_callee<'src>(call: AstNode<'_>, source: &'src str) -> Option<&'src str> {
    let func = call.child_by_field_id(fields().function)?;
    (func.kind_id() == kinds().identifier).then(|| func.text(source))
}

/// What a call to a definition function declares.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Definer {
    /// `rule`, `aspect`, `repository_rule`, ...: the first positional argument is the implementation.
    Rule,
    /// `provider(...)`: arguments are documentation and fields, never functions.
    Provider,
    /// Any other call.
    None,
}

/// Returns the value node of keyword argument `key` in a call's argument list.
fn kwarg<'tree>(call: AstNode<'tree>, source: &str, key: &str) -> Option<AstNode<'tree>> {
    let ks = kinds();
    let fs = fields();
    let args = call.child_by_field_id(fs.arguments)?;
    let mut found = None;
    let mut cursor = args.walk();
    if cursor.goto_first_child() {
        loop {
            let raw = cursor.node();
            if raw.is_named() && raw.kind_id() == ks.keyword_argument {
                let (name, value) = two_fields(AstNode::new(raw), fs.name, fs.value);
                if name.is_some_and(|n| n.text(source) == key) {
                    found = value;
                    break;
                }
            }
            if !cursor.goto_next_sibling() {
                break;
            }
        }
    }
    found
}

/// Pre-scans the module for top-level functions, loads, structs, providers and rules.
fn collect_tables(root: AstNode<'_>, source: &str) -> FileTables {
    let ks = kinds();
    let fs = fields();
    let mut tables = FileTables::default();
    for_each_child(root, |child| {
        if child.kind_id() == ks.function_definition {
            if let Some(name) = child.child_by_field_id(fs.name) {
                let _: bool = tables.top_fns.insert(name.text(source).to_owned());
            }
            return;
        }
        let Some(expr) = statement_expr(child) else {
            return;
        };
        let expr_kind = expr.kind_id();
        let use_call = if expr_kind == ks.assignment {
            expr.child_by_field_id(fs.right)
        } else {
            Some(expr)
        };
        if let Some((label, symbol)) = use_call.and_then(|call_node| symbol_use(call_node, source))
        {
            let _: &mut LoadedSym =
                tables
                    .loads
                    .entry(symbol.clone())
                    .or_insert_with(|| LoadedSym {
                        symbol,
                        kind: classify_label(&label),
                    });
        }
        if expr_kind == ks.call {
            let (func, args) = two_fields(expr, fs.function, fs.arguments);
            if func.is_some_and(|func_node| {
                func_node.kind_id() == ks.identifier && func_node.text(source) == "load"
            }) && let Some(arg_list) = args
            {
                collect_load_args(arg_list, source, &mut tables.loads);
            }
        } else if expr_kind == ks.assignment {
            collect_assignment(expr, source, &mut tables);
        } else {
            // Other top-level expressions declare nothing.
        }
    });
    let defs: BTreeSet<String> = tables.top_fns.clone();
    for (name, idents) in mem::take(&mut tables.factory_candidates) {
        if tables.assignment_counts.get(&name) == Some(&1)
            && !defs.contains(&name)
            && idents
                .iter()
                .any(|ident| ident == LAMBDA || defs.contains(ident))
        {
            let _: bool = tables.top_fns.insert(name.clone());
            let _: bool = tables.factories.insert(name);
        }
    }
    for (name, object) in mem::take(&mut tables.member_alias_candidates) {
        if tables.assignment_counts.get(&name) == Some(&1)
            && !tables.top_fns.contains(&name)
            && (tables.loads.contains_key(&object) || tables.structs.contains_key(&object))
        {
            let _: bool = tables.top_fns.insert(name.clone());
            let _: bool = tables.member_aliases.insert(name);
        }
    }
    for (name, idents) in mem::take(&mut tables.table_candidates) {
        if tables.assignment_counts.get(&name) != Some(&1) || tables.top_fns.contains(&name) {
            continue;
        }
        let mut entries: Vec<String> = Vec::new();
        for ident in idents {
            let is_function = tables.top_fns.contains(&ident)
                || (is_function_name(&ident) && tables.loads.contains_key(&ident));
            if is_function && !entries.contains(&ident) {
                entries.push(ident);
            }
        }
        if !entries.is_empty() {
            drop(tables.function_tables.insert(name, entries));
        }
    }
    tables
}

/// The identifiers among the values of a dict literal or the elements of a list or tuple
/// literal, with their nodes, in source order; empty for any other expression.
fn literal_value_idents(literal: AstNode<'_>) -> Vec<AstNode<'_>> {
    let ks = kinds();
    let fs = fields();
    let kind = literal.kind_id();
    let mut out = Vec::new();
    if kind == ks.dictionary {
        for_each_child(literal, |pair| {
            if pair.kind_id() == ks.pair
                && let Some(value) = pair.child_by_field_id(fs.value)
                && value.kind_id() == ks.identifier
            {
                out.push(value);
            }
        });
    } else if kind == ks.list || kind == ks.tuple {
        for_each_child(literal, |elem| {
            if elem.kind_id() == ks.identifier {
                out.push(elem);
            }
        });
    } else {
        // No literal table.
    }
    out
}

/// Whether a namespace member named `name` may be a function: Starlark spells functions
/// in `snake_case`, constants in `UPPER_CASE` and providers in `CamelCase`.
fn is_function_name(name: &str) -> bool {
    name.trim_start_matches('_')
        .chars()
        .next()
        .is_some_and(|first| first.is_ascii_lowercase())
}

/// `MODULE.bazel` directives that name a `.bzl` symbol by label: `use_extension(label, name)`
/// and `use_repo_rule(label, name)` load `name` from `label` like `load()` does.
const SYMBOL_USE_FNS: &[&str] = &["use_extension", "use_repo_rule"];

/// Returns `(label, symbol)` for a `use_extension("//pkg:f.bzl", "ext")` /
/// `use_repo_rule(...)` call whose label and symbol are string literals.
fn symbol_use(call: AstNode<'_>, source: &str) -> Option<(String, String)> {
    let ks = kinds();
    if !simple_callee(call, source).is_some_and(|callee| SYMBOL_USE_FNS.contains(&callee)) {
        return None;
    }
    let args = call.child_by_field_id(fields().arguments)?;
    let mut strings = Vec::new();
    for_each_child(args, |arg| {
        if arg.kind_id() == ks.string && strings.len() < 2 {
            strings.push(strip_quotes(arg.text(source)));
        }
    });
    let mut it = strings.into_iter();
    let (label, symbol) = (it.next()?, it.next()?);
    (!symbol.is_empty()).then_some((label, symbol))
}

/// The builtin type of a literal expression (`"x"` is a `str`, `[...]` a `list`).
fn literal_type(node: AstNode<'_>, source: &str) -> Option<&'static str> {
    let ks = kinds();
    let kind = node.kind_id();
    if ks.is_plain_string(node, kind, source) || kind == ks.string {
        Some("str")
    } else if kind == ks.list || kind == ks.list_comprehension {
        Some("list")
    } else if kind == ks.dictionary || kind == ks.dictionary_comprehension {
        Some("dict")
    } else if kind == ks.tuple {
        Some("tuple")
    } else if kind == ks.integer {
        Some("int")
    } else if kind == ks.float {
        Some("float")
    } else if kind == ks.true_kw || kind == ks.false_kw {
        Some("bool")
    } else {
        None
    }
}

/// Collects the names an assignment or loop target binds (`a`, `a, (b, c)`, `[a, b]`).
fn collect_target_names(target: AstNode<'_>, source: &str, out: &mut Vec<String>) {
    let ks = kinds();
    let kind = target.kind_id();
    if kind == ks.identifier {
        out.push(target.text(source).to_owned());
    } else if kind == ks.pattern_list
        || kind == ks.tuple_pattern
        || kind == ks.list_pattern
        || kind == ks.tuple
        || kind == ks.list
    {
        for_each_child(target, |child| collect_target_names(child, source, out));
    } else {
        // Subscripts and attributes (`d[k] = v`, `s.x = v`) bind no name.
    }
}

/// Returns the identifiers passed as arguments of `call` (positionally or by keyword).
fn ident_args(call: AstNode<'_>, source: &str) -> Vec<String> {
    let ks = kinds();
    let fs = fields();
    let mut out = Vec::new();
    if let Some(args) = call.child_by_field_id(fs.arguments) {
        for_each_child(args, |arg| {
            let value = if arg.kind_id() == ks.keyword_argument {
                arg.child_by_field_id(fs.value)
            } else {
                Some(arg)
            };
            if let Some(val) = value
                && val.kind_id() == ks.identifier
            {
                out.push(val.text(source).to_owned());
            }
        });
    }
    out
}

/// Records the symbols bound by one `load(label, "sym", alias = "sym")` argument list.
fn collect_load_args(args: AstNode<'_>, source: &str, loads: &mut BTreeMap<String, LoadedSym>) {
    let ks = kinds();
    let fs = fields();
    let mut cursor = args.walk();
    if !cursor.goto_first_child() {
        return;
    }
    let mut kind: Option<LabelKind> = None;
    loop {
        let raw = cursor.node();
        if raw.is_named() {
            let raw_kind = raw.kind_id();
            if raw_kind != ks.comment {
                let arg = AstNode::new(raw);
                if let Some(label_kind) = &kind {
                    let entry = if raw_kind == ks.string {
                        let sym = strip_quotes(arg.text(source));
                        Some((sym.clone(), sym))
                    } else if raw_kind == ks.keyword_argument {
                        let (name, value) = two_fields(arg, fs.name, fs.value);
                        match (name, value) {
                            (Some(name_node), Some(value_node)) => Some((
                                name_node.text(source).to_owned(),
                                strip_quotes(value_node.text(source)),
                            )),
                            _ => None,
                        }
                    } else {
                        None
                    };
                    if let Some((local, symbol)) = entry {
                        drop(loads.insert(
                            local,
                            LoadedSym {
                                symbol,
                                kind: label_kind.clone(),
                            },
                        ));
                    }
                } else {
                    let label = strip_quotes(arg.text(source));
                    kind = Some(classify_label(&label));
                }
            }
        }
        if !cursor.goto_next_sibling() {
            break;
        }
    }
}

/// Records what a module-level `name = <value>` may make a callable of: a re-export of a
/// namespace member (`join = paths.join`), a lambda, a function alias (`_a = _f`) or a rule
/// factory call passing a function (`x_test = unittest.make(_impl)`). Returns `true` when the
/// value is not a call, so there is nothing more to record.
fn collect_value_candidates(
    name: &str,
    right: AstNode<'_>,
    source: &str,
    tables: &mut FileTables,
) -> bool {
    let ks = kinds();
    let fs = fields();
    let right_kind = right.kind_id();
    if right_kind == ks.attribute {
        // `join = paths.join`: a re-export of a namespace member, a function when the
        // namespace is loaded or a struct of this file (`tables.structs`, known only once the
        // whole file was scanned; see `collect_tables`).
        if let (Some(object), Some(member)) = two_fields(right, fs.object, fs.attribute)
            && object.kind_id() == ks.identifier
            && is_function_name(member.text(source))
        {
            tables
                .member_alias_candidates
                .push((name.to_owned(), object.text(source).to_owned()));
        }
        return true;
    }
    if right_kind == ks.lambda {
        // `f = lambda x: g(x)` is a function `f` whose body runs when `f` is called.
        tables
            .factory_candidates
            .push((name.to_owned(), vec![LAMBDA.to_owned()]));
        return true;
    }
    if right_kind == ks.identifier {
        drop(
            tables
                .aliases
                .insert(name.to_owned(), right.text(source).to_owned()),
        );
        return true;
    }
    if right_kind != ks.call {
        let idents: Vec<String> = literal_value_idents(right)
            .into_iter()
            .map(|value| value.text(source).to_owned())
            .collect();
        if !idents.is_empty() {
            tables.table_candidates.push((name.to_owned(), idents));
        }
        return true;
    }
    if let Some(func_node) = right.child_by_field_id(fs.function) {
        let func_kind = func_node.kind_id();
        let callee = func_node.text(source);
        let builtin = func_kind == ks.identifier
            && (crate::is_global_function(callee)
                || RULE_DEF_FNS.contains(&callee)
                || callee == "provider");
        if (func_kind == ks.identifier || func_kind == ks.attribute) && !builtin {
            let idents = ident_args(right, source);
            if !idents.is_empty() {
                tables.factory_candidates.push((name.to_owned(), idents));
            }
        }
    }
    false
}

/// Records module-level rule callables, struct tables, providers and rule types.
fn collect_assignment(assign: AstNode<'_>, source: &str, tables: &mut FileTables) {
    let ks = kinds();
    let fs = fields();
    let (Some(left), Some(right)) = two_fields(assign, fs.left, fs.right) else {
        return;
    };
    let left_kind = left.kind_id();
    let first_name: Option<String> = if left_kind == ks.identifier {
        let name = left.text(source).to_owned();
        let count = tables.assignment_counts.entry(name.clone()).or_insert(0);
        *count = count.saturating_add(1);
        Some(name)
    } else if left_kind == ks.pattern_list || left_kind == ks.tuple_pattern {
        let mut first = None;
        for_each_child(left, |child| {
            if child.kind_id() == ks.identifier {
                let name = child.text(source).to_owned();
                let count = tables.assignment_counts.entry(name.clone()).or_insert(0);
                *count = count.saturating_add(1);
                if first.is_none() {
                    first = Some(name);
                }
            }
        });
        first
    } else {
        None
    };

    if left_kind == ks.identifier
        && let Some(name) = first_name.as_deref()
        && collect_value_candidates(name, right, source, tables)
    {
        return;
    }
    if right.kind_id() != ks.call {
        return;
    }
    let (func, args) = two_fields(right, fs.function, fs.arguments);
    let Some(callee) = func
        .filter(|func_node| func_node.kind_id() == ks.identifier)
        .map(|func_node| func_node.text(source))
    else {
        return;
    };
    let Some(name) = first_name else {
        return;
    };
    if RULE_DEF_FNS.contains(&callee) && left_kind == ks.identifier {
        let positional = args
            .and_then(first_child)
            .filter(|arg| arg.kind_id() == ks.identifier);
        if let Some(ctx) = definer_ctx(callee)
            && let Some(implementation) = kwarg(right, source, "implementation").or(positional)
            && implementation.kind_id() == ks.identifier
        {
            let _: Option<(&str, usize)> = tables
                .impl_ctx
                .insert(implementation.text(source).to_owned(), ctx);
        }
        if rule_provider_refs(right, source).is_some() {
            let _: bool = tables.type_names.insert(name.clone());
        }
        let _: bool = tables.top_fns.insert(name);
    } else if callee == "provider" {
        // `Info, _new_info = provider(init = _init)`: calling `Info` runs `_init`.
        if kwarg(right, source, "init").is_some() {
            let _: bool = tables.top_fns.insert(name.clone());
        }
        let _: bool = tables.type_names.insert(name);
    } else if callee == "struct" && left_kind == ks.identifier {
        let mut members = BTreeMap::new();
        if let Some(arg_list) = args {
            for_each_child(arg_list, |arg| {
                if arg.kind_id() == ks.keyword_argument {
                    let (key, value) = two_fields(arg, fs.name, fs.value);
                    if let (Some(key_node), Some(val_node)) = (key, value)
                        && val_node.kind_id() == ks.identifier
                    {
                        drop(members.insert(
                            key_node.text(source).to_owned(),
                            val_node.text(source).to_owned(),
                        ));
                    }
                }
            });
        }
        let _: bool = tables.type_names.insert(name.clone());
        drop(tables.structs.insert(name, members));
    } else {
        // Plain module-level assignment: nothing to pre-record.
    }
}

/// Classifies a `load()` label as a workspace package, external repo or relative label.
fn classify_label(label: &str) -> LabelKind {
    let unprefixed = label.trim_start_matches('@');
    if label.starts_with('@') {
        let Some((repo, rest)) = unprefixed.split_once("//") else {
            return LabelKind::External(label.to_owned());
        };
        if !repo.is_empty() {
            return LabelKind::External(label.to_owned());
        }
        // `@//` and `@@//`: the main repository, which for a file of a nested repository
        // may be an enclosing one; the index tells them from the file's own `//`.
        return LabelKind::Workspace(format!("@//{rest}"));
    }
    if label.starts_with("//") {
        return LabelKind::Workspace(label.to_owned());
    }
    LabelKind::Relative(format!(":{}", label.trim_start_matches(':')))
}

/// Returns the provider identifiers a rule declares via `provides = [...]` and attr
/// `providers = [...]`, or `None` if it declares neither.
fn rule_provider_refs(call: AstNode<'_>, source: &str) -> Option<Vec<(String, String)>> {
    let ks = kinds();
    let fs = fields();
    let provides = kwarg(call, source, "provides");
    let mut refs = Vec::new();
    if let Some(list) = provides {
        collect_idents(list, source, "provides", &mut refs);
    }
    if let Some(attrs) = kwarg(call, source, "attrs")
        && attrs.kind_id() == ks.dictionary
    {
        for_each_child(attrs, |pair| {
            if pair.kind_id() != ks.pair {
                return;
            }
            let (Some(key), Some(value)) = two_fields(pair, fs.key, fs.value) else {
                return;
            };
            if value.kind_id() == ks.call
                && let Some(list) = kwarg(value, source, "providers")
            {
                collect_idents(list, source, &strip_quotes(key.text(source)), &mut refs);
            }
        });
    }
    (provides.is_some() || !refs.is_empty()).then_some(refs)
}

/// Collects `(label, ident)` for every identifier inside a (possibly nested) list literal.
fn collect_idents(node: AstNode<'_>, source: &str, label: &str, out: &mut Vec<(String, String)>) {
    let ks = kinds();
    let kind = node.kind_id();
    if kind == ks.identifier {
        out.push((label.to_owned(), node.text(source).to_owned()));
    } else if kind == ks.list || kind == ks.tuple {
        for_each_child(node, |child| collect_idents(child, source, label, out));
    } else {
        // Other expression kinds do not name providers.
    }
}

/// Strips surrounding single or double quotes from a Starlark string literal.
fn strip_quotes(text: &str) -> String {
    text.trim_matches(|ch| ch == '"' || ch == '\'').to_owned()
}

/// Collects parameter names (including `*args` / `**kwargs`) and default-value nodes.
fn parameters<'tree>(
    params_node: Option<AstNode<'tree>>,
    source: &str,
) -> (Vec<String>, Vec<AstNode<'tree>>) {
    let ks = kinds();
    let fs = fields();
    let mut names = Vec::new();
    let mut defaults = Vec::new();
    let Some(list) = params_node else {
        return (names, defaults);
    };
    for_each_child(list, |param| {
        let kind = param.kind_id();
        let name = if kind == ks.identifier {
            Some(param.text(source).to_owned())
        } else if kind == ks.default_parameter || kind == ks.typed_default_parameter {
            let (name_node, value_node) = two_fields(param, fs.name, fs.value);
            if let Some(value) = value_node {
                defaults.push(value);
            }
            name_node.map(|id| id.text(source).to_owned())
        } else if kind == ks.list_splat_pattern
            || kind == ks.dictionary_splat_pattern
            || kind == ks.typed_parameter
        {
            let mut found = None;
            let mut cursor = param.walk();
            if cursor.goto_first_child() {
                loop {
                    let raw = cursor.node();
                    if raw.is_named() && raw.kind_id() == ks.identifier {
                        found = Some(AstNode::new(raw).text(source).to_owned());
                        break;
                    }
                    if !cursor.goto_next_sibling() {
                        break;
                    }
                }
            }
            found
        } else {
            None
        };
        if let Some(param_name) = name {
            names.push(param_name);
        }
    });
    (names, defaults)
}

/// Collects `def`s nested directly in `body` (not inside deeper nested `def`s).
fn nested_defs<'tree>(cursor: &mut TreeCursor<'tree>, source: &str, out: &mut Vec<AstNode<'tree>>) {
    let ks = kinds();
    for_each_child_cursor(cursor, |child_cursor| {
        let child = AstNode::new(child_cursor.node());
        let kind = child.kind_id();
        if kind == ks.function_definition {
            out.push(child);
        } else if kind == ks.lambda
            || ks.is_walk_leaf(kind)
            || ks.is_plain_string(child, kind, source)
        {
            // Lambdas and leaves cannot contain `def`s.
        } else {
            nested_defs(child_cursor, source, out);
        }
    });
}

impl Lowerer<'_> {
    /// Lowers every top-level statement.
    fn lower_module(&mut self, root: AstNode<'_>) {
        let ks = kinds();
        self.emit_imports();
        let file_span = root.span();
        for_each_child(root, |child| {
            if child.kind_id() == ks.function_definition {
                self.init_stmt = None;
                self.lower_def(child, None);
                return;
            }
            self.init_stmt = Some(child.span());
            let Some(expr) = statement_expr(child) else {
                self.walk(child);
                return;
            };
            let expr_kind = expr.kind_id();
            if expr_kind == ks.call && simple_callee(expr, self.source) == Some("load") {
                // Already recorded in `emit_imports`.
            } else if expr_kind == ks.assignment {
                self.lower_top_assignment(expr, file_span);
            } else {
                if expr_kind == ks.call {
                    self.record_build_fact(expr);
                }
                self.walk(expr);
            }
        });
        self.init_stmt = None;
        self.emit_proto_bindings();
    }

    /// Records what a module-level call of a build or root file states about the workspace
    /// layout, for the index:
    /// - `module(name =, repo_name =)` and `workspace(name =)`: the repository's names for
    ///   itself; `local_path_override(module_name =, path =)` and
    ///   `local_repository(name =, path =)`: another repository kept in a workspace
    ///   directory ([`hir::GENERATED_REPO_BINDING`]);
    /// - `proto_library(name =, srcs = [...])` and `go_proto_library(importpath =, proto =)`
    ///   (also `go_grpc_library`, `protos = [...]`): the Go import path of a `.proto` file's
    ///   generated code ([`Self::emit_proto_bindings`]).
    fn record_build_fact(&mut self, call: AstNode<'_>) {
        let Some(callee) = simple_callee(call, self.source) else {
            return;
        };
        let text = |key: &str| {
            kwarg(call, self.source, key)
                .filter(|value| kinds().is_plain_string(*value, value.kind_id(), self.source))
                .map(|value| strip_quotes(value.text(self.source)))
                .filter(|value| !value.is_empty())
        };
        let texts = |key: &str| {
            let mut out = Vec::new();
            if let Some(list) = kwarg(call, self.source, key) {
                for_each_child(list, |item| {
                    if kinds().is_plain_string(item, item.kind_id(), self.source) {
                        out.push(strip_quotes(item.text(self.source)));
                    }
                });
            }
            out
        };
        let mut repos: Vec<(String, String)> = Vec::new();
        match callee {
            "module" => {
                repos.extend(text("name").map(|name| (name, String::new())));
                repos.extend(text("repo_name").map(|name| (name, String::new())));
            }
            "workspace" => repos.extend(text("name").map(|name| (name, String::new()))),
            "local_path_override" => repos.extend(text("module_name").zip(text("path"))),
            "local_repository" | "new_local_repository" => {
                repos.extend(text("name").zip(text("path")));
            }
            "proto_library" => {
                if let Some(name) = text("name") {
                    drop(self.proto_srcs.insert(name, texts("srcs")));
                }
            }
            "go_proto_library" | "go_grpc_library" => {
                if let Some(importpath) = text("importpath") {
                    let mut protos = texts("protos");
                    protos.extend(text("proto"));
                    self.go_protos.push((importpath, protos));
                }
            }
            _ => {}
        }
        for (name, dir) in repos {
            self.hir.generated.push(GeneratedName::new(
                "starlark".to_owned(),
                Some(dir),
                name,
                hir::GENERATED_REPO_BINDING.to_owned(),
            ));
        }
    }

    /// Emits a module binding ([`hir::GENERATED_MODULE_BINDING`]) per `.proto` source of each
    /// `go_proto_library` of the file: the library's `importpath` is how Go code imports
    /// what those files generate. Only `proto_library` targets of the same package are
    /// followed (`proto = ":x_proto"`), and only their sources in the package directory.
    fn emit_proto_bindings(&mut self) {
        for (importpath, protos) in mem::take(&mut self.go_protos) {
            for label in protos {
                let Some(target) = label.strip_prefix(':') else {
                    continue;
                };
                for src in self.proto_srcs.get(target).into_iter().flatten() {
                    let file = src.trim_start_matches(':');
                    let is_proto = file
                        .rsplit_once('.')
                        .is_some_and(|(_, extension)| extension == "proto");
                    if !is_proto || file.contains(['/', ':', '@']) {
                        continue;
                    }
                    self.hir.generated.push(GeneratedName::new(
                        "go".to_owned(),
                        Some(importpath.clone()),
                        String::new(),
                        format!("{}{file}", hir::GENERATED_MODULE_BINDING),
                    ));
                }
            }
        }
    }

    /// Emits one [`Import`] per loaded symbol with a workspace or external label.
    fn emit_imports(&mut self) {
        for (local, loaded) in &self.tables.loads {
            let (LabelKind::Workspace(path)
            | LabelKind::External(path)
            | LabelKind::Relative(path)) = loaded.kind.clone();
            let alias = (*local != loaded.symbol).then(|| local.clone());
            self.hir.imports.push(Import::new(
                path,
                Some(loaded.symbol.clone()),
                alias,
                false,
                Span::new(0, 0, 0, 0),
            ));
        }
    }

    /// A dispatch table (the top-level `name = {..}` or `[..]` literal `literal`, whose
    /// entries [`FileTables::function_tables`] lists) names its functions as values:
    /// a reference site for each.
    fn reference_table_entries(&mut self, name: &str, literal: AstNode<'_>) {
        let Some(table) = self.tables.function_tables.get(name).cloned() else {
            return;
        };
        for value in literal_value_idents(literal) {
            let ident = value.text(self.source);
            if !table.iter().any(|entry| entry == ident) {
                continue;
            }
            let resolved = self
                .local_function(ident)
                .map(|function| (None, function))
                .or_else(|| self.loaded_ref(ident));
            if let Some((qualifier, function)) = resolved {
                self.push_site(function, qualifier, value.span(), true);
            }
        }
    }

    /// Lowers a top-level assignment: rule callables, types and global bindings.
    fn lower_top_assignment(&mut self, assign: AstNode<'_>, file_span: Span) {
        let ks = kinds();
        let fs = fields();
        let (Some(left), Some(right)) = two_fields(assign, fs.left, fs.right) else {
            return;
        };
        let left_kind = left.kind_id();
        let first_name = if left_kind == ks.identifier {
            Some(left.text(self.source))
        } else if left_kind == ks.pattern_list || left_kind == ks.tuple_pattern {
            let mut found = None;
            let mut cursor = left.walk();
            if cursor.goto_first_child() {
                loop {
                    let raw = cursor.node();
                    if raw.is_named() && raw.kind_id() == ks.identifier {
                        found = Some(AstNode::new(raw).text(self.source));
                        break;
                    }
                    if !cursor.goto_next_sibling() {
                        break;
                    }
                }
            }
            found
        } else {
            None
        };
        let callee = (right.kind_id() == ks.call)
            .then(|| simple_callee(right, self.source))
            .flatten();

        if left_kind == ks.identifier
            && let Some(name) = first_name
            && (callee.is_some_and(|rule_fn| RULE_DEF_FNS.contains(&rule_fn))
                || self.tables.factories.contains(name))
        {
            self.lower_rule_def(name, assign, right);
            return;
        }
        if left_kind == ks.identifier
            && let Some(name) = first_name
            && self.tables.member_aliases.contains(name)
        {
            self.lower_member_alias(name, assign, right);
            return;
        }
        let mut cached_span = None;
        if callee == Some("provider")
            && let Some(name) = first_name
        {
            // A provider is a type: calling it constructs an instance (no binding, so the
            // call reaches the type). With `init = _init` it is also a callable that runs
            // `_init`; the raw constructor of `Info, _new_info = provider(init = ...)`
            // constructs without it.
            let span = assign.span();
            self.push_provider(name, right, span);
            if left_kind != ks.identifier {
                let mut names = Vec::new();
                collect_target_names(left, self.source, &mut names);
                if let Some(raw) = names.get(1) {
                    self.push_provider(raw, right, span);
                }
            }
            if self.tables.top_fns.contains(name) {
                self.lower_rule_def(name, assign, right);
            } else {
                self.walk(right);
            }
            return;
        } else if callee == Some("struct") && left_kind == ks.identifier {
            if let Some(name) = first_name {
                let span = *cached_span.get_or_insert_with(|| assign.span());
                self.push_struct_type(name, right, span);
                self.push_struct_members(name, right);
            }
        } else {
            // Other assignments only contribute a global binding.
        }
        if left_kind == ks.identifier {
            self.push_binding(
                left.text(self.source),
                right,
                None,
                file_span,
                assign,
                cached_span,
            );
            self.reference_table_entries(left.text(self.source), right);
        }
        self.walk(right);
    }

    /// Lowers `name = rule(implementation = _impl, ...)` into a callable (and maybe a type).
    fn lower_rule_def(&mut self, name: &str, assign: AstNode<'_>, call: AstNode<'_>) {
        let assign_span = assign.span();
        if let Some(refs) = rule_provider_refs(call, self.source) {
            let fields = refs
                .into_iter()
                .map(|(label, ident)| Field::new(Some(label), ident, assign_span))
                .collect();
            self.hir.types.push(TypeDecl::new(
                name.to_owned(),
                TypeKind::Class,
                Vec::new(),
                fields,
                Vec::new(),
                None,
                assign_span,
            ));
        }
        let idx = self.hir.callables.len();
        self.hir.callables.push(Callable::new(
            name.to_owned(),
            CallableKind::Function,
            None,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            assign_span,
        ));
        self.scopes
            .push(Scope::new(idx, BTreeMap::new(), assign_span));
        let outer = mem::replace(&mut self.defining, true);
        self.walk(call);
        self.defining = outer;
        drop(self.scopes.pop());
    }

    /// Lowers a re-export `name = ns.member` ([`FileTables::member_aliases`]) into a callable
    /// `name` that calls the member, as [`Self::push_struct_members`] does for a struct field.
    fn lower_member_alias(&mut self, name: &str, assign: AstNode<'_>, member: AstNode<'_>) {
        let span = assign.span();
        let idx = self.hir.callables.len();
        self.hir.callables.push(Callable::new(
            name.to_owned(),
            CallableKind::Function,
            None,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            span,
        ));
        self.scopes.push(Scope::new(idx, BTreeMap::new(), span));
        if let Some((qualifier, callee)) = self.resolve_attribute(member) {
            self.push_call(callee, qualifier, member.span());
        }
        drop(self.scopes.pop());
    }

    /// Emits a `provider(...)` type with its declared field names.
    fn push_provider(&mut self, name: &str, call: AstNode<'_>, span: Span) {
        let ks = kinds();
        let fs = fields();
        let mut fields_out = Vec::new();
        if let Some(decl) = kwarg(call, self.source, "fields") {
            for_each_child(decl, |item| {
                let key = if item.kind_id() == ks.pair {
                    item.child_by_field_id(fs.key)
                } else {
                    Some(item)
                };
                if let Some(key_node) = key
                    && key_node.kind_id() == ks.string
                {
                    fields_out.push(Field::new(
                        Some(strip_quotes(key_node.text(self.source))),
                        String::new(),
                        item.span(),
                    ));
                }
            });
        }
        self.hir.types.push(TypeDecl::new(
            name.to_owned(),
            TypeKind::Struct,
            Vec::new(),
            fields_out,
            Vec::new(),
            None,
            span,
        ));
    }

    /// Emits a module-level `ns = struct(...)` type; members naming a struct or provider
    /// declared in this file become typed fields.
    fn push_struct_type(&mut self, name: &str, call: AstNode<'_>, span: Span) {
        let ks = kinds();
        let fs = fields();
        let mut fields_out = Vec::new();
        if let Some(args) = call.child_by_field_id(fs.arguments) {
            for_each_child(args, |arg| {
                if arg.kind_id() != ks.keyword_argument {
                    return;
                }
                let (Some(key), value) = two_fields(arg, fs.name, fs.value) else {
                    return;
                };
                let type_name = value
                    .filter(|val| val.kind_id() == ks.identifier)
                    .map(|val| val.text(self.source))
                    .filter(|val| {
                        *val != name
                            && (self.tables.type_names.contains(*val)
                                || self.tables.loads.contains_key(*val))
                    })
                    .map_or_else(String::new, str::to_owned);
                fields_out.push(Field::new(
                    Some(key.text(self.source).to_owned()),
                    type_name,
                    arg.span(),
                ));
            });
        }
        self.hir.types.push(TypeDecl::new(
            name.to_owned(),
            TypeKind::Struct,
            Vec::new(),
            fields_out,
            Vec::new(),
            None,
            span,
        ));
    }

    /// Emits a method `ns.member` for each `member = fn` of a module-level `ns = struct(...)`
    /// whose value is a function of this file or a loaded symbol, directly or through
    /// module-level aliases (`_a = _f`), calling that function.
    fn push_struct_members(&mut self, name: &str, call: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let Some(args) = call.child_by_field_id(fs.arguments) else {
            return;
        };
        for_each_child(args, |arg| {
            if arg.kind_id() != ks.keyword_argument {
                return;
            }
            let (Some(key), Some(value)) = two_fields(arg, fs.name, fs.value) else {
                return;
            };
            if value.kind_id() != ks.identifier {
                return;
            }
            let ident = self.module_alias_target(value.text(self.source));
            let target = self
                .local_function(ident)
                .map(|callee| (None, callee))
                .or_else(|| self.loaded_ref(ident));
            let Some((qualifier, callee)) = target else {
                return;
            };
            let member = key.text(self.source).to_owned();
            if let Some(decl) = self
                .hir
                .types
                .iter_mut()
                .rev()
                .find(|decl| decl.name == name)
            {
                decl.methods.push(member.clone());
            }
            let idx = self.hir.callables.len();
            self.hir.callables.push(Callable::new(
                member,
                CallableKind::Method,
                Some(name.to_owned()),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                arg.span(),
            ));
            self.hir.calls.push(CallSite::new(
                callee,
                qualifier,
                Vec::new(),
                Some(idx),
                value.span(),
            ));
        });
    }

    /// Lowers a `def` (top-level when `self.scopes` is empty, nested otherwise).
    fn lower_def(&mut self, def: AstNode<'_>, qualified: Option<String>) {
        let fs = fields();
        let (Some(name_node), params_node, body) = def_parts(def) else {
            return;
        };
        let name = qualified.unwrap_or_else(|| name_node.text(self.source).to_owned());
        let (param_names, defaults) = parameters(params_node, self.source);
        let params = param_names
            .iter()
            .map(|param| Param::new(Some(param.clone()), String::new()))
            .collect();
        let def_span = def.span();
        let idx = self.hir.callables.len();
        self.hir.callables.push(Callable::new(
            name.clone(),
            CallableKind::Function,
            None,
            Vec::new(),
            params,
            Vec::new(),
            def_span,
        ));

        let mut nested_nodes = Vec::new();
        if let Some(body_node) = body {
            let mut body_cursor = body_node.walk();
            nested_defs(&mut body_cursor, self.source, &mut nested_nodes);
        }
        let nested = nested_nodes
            .iter()
            .filter_map(|node| node.child_by_field_id(fs.name))
            .map(|id| {
                let short = id.text(self.source).to_owned();
                let full = format!("{name}.{short}");
                (short, full)
            })
            .collect();
        let impl_ctx = self
            .scopes
            .is_empty()
            .then(|| self.tables.impl_ctx.get(&name).copied())
            .flatten();
        let mut scope = Scope::new(idx, nested, def_span);
        for (pos, param) in param_names.iter().enumerate() {
            let ctx = match impl_ctx {
                Some((ty, at)) if at == pos => Some(ty),
                Some(_) | None => conventional_ctx(param),
            };
            if let Some(ty) = ctx {
                let _: Option<&str> = scope.ctx_params.insert(param.clone(), ty);
            }
        }
        scope.locals = param_names.into_iter().collect();
        // Default values are evaluated once, where the `def` statement runs: by the
        // enclosing function, or at load time (the file's `module_init`) for a top-level one.
        let outer_stmt = self.init_stmt;
        if self.scopes.is_empty() {
            self.init_stmt = Some(def_span);
        }
        for default in defaults {
            self.walk(default);
        }
        self.init_stmt = outer_stmt;
        self.scopes.push(scope);
        if let Some(body_node) = body {
            let mut body_cursor = body_node.walk();
            self.collect_locals_cursor(&mut body_cursor);
            self.walk_cursor(&mut body_cursor);
        }
        self.bind_unbound_locals();
        drop(self.scopes.pop());
    }

    /// Gives every parameter and local of the innermost scope that no assignment bound
    /// precisely a binding of unknown type, so a use of it is never read as the file-level
    /// or loaded name it shadows (`def f(tools): tools.compile()` with `tools` loaded).
    fn bind_unbound_locals(&mut self) {
        let Some(scope) = self.scopes.last() else {
            return;
        };
        let (callable, span) = (scope.callable, scope.span);
        let bound: BTreeSet<&str> = self
            .hir
            .bindings
            .iter()
            .filter(|binding| {
                binding.enclosing_callable == Some(callable) && binding.scope_span == span
            })
            .map(|binding| binding.name.as_str())
            .collect();
        let unbound: Vec<String> = scope
            .locals
            .iter()
            .filter(|name| name.as_str() != "_" && !bound.contains(name.as_str()))
            .cloned()
            .collect();
        for name in unbound {
            self.hir.bindings.push(Binding::new(
                name,
                BindingSource::ExplicitType {
                    type_name: String::new(),
                },
                Some(callable),
                span,
                span,
            ));
        }
    }

    /// Records every local variable assigned in a function body (for shadowing).
    fn collect_locals_cursor(&mut self, cursor: &mut TreeCursor<'_>) {
        let ks = kinds();
        let fs = fields();
        for_each_child_cursor(cursor, |child_cursor| {
            let child = AstNode::new(child_cursor.node());
            let kind = child.kind_id();
            if kind == ks.function_definition
                || kind == ks.lambda
                || ks.is_walk_leaf(kind)
                || ks.is_plain_string(child, kind, self.source)
            {
                return;
            }
            // A comprehension's loop variables are local to the comprehension
            // (`Self::comprehension_locals`), not to the function.
            if (kind == ks.assignment
                || kind == ks.augmented_assignment
                || kind == ks.for_statement)
                && let Some(left) = child.child_by_field_id(fs.left)
            {
                self.add_locals(left);
            }
            self.collect_locals_cursor(child_cursor);
        });
    }

    /// Adds the identifiers bound by an assignment / loop target to the innermost scope.
    fn add_locals(&mut self, target: AstNode<'_>) {
        let Some(scope) = self.scopes.last_mut() else {
            return;
        };
        let mut names = Vec::new();
        collect_target_names(target, self.source, &mut names);
        for name in names {
            let _: bool = scope.locals.insert(name.clone());
            let _: bool = scope.assigned.insert(name);
        }
    }

    /// Walks an expression or statement subtree, emitting calls, bindings and nested defs.
    fn walk(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let kind = node.kind_id();
        if ks.is_walk_leaf(kind) || ks.is_plain_string(node, kind, self.source) {
            return;
        }
        let mut cursor = node.walk();
        self.walk_cursor(&mut cursor);
    }

    /// Walks the subtree focused by `cursor`, restoring `cursor` to that node on exit.
    fn walk_cursor(&mut self, cursor: &mut TreeCursor<'_>) {
        let ks = kinds();
        let fs = fields();
        let node = AstNode::new(cursor.node());
        let kind = node.kind_id();
        if ks.is_walk_leaf(kind) || ks.is_plain_string(node, kind, self.source) {
            return;
        }
        if kind == ks.function_definition {
            let qualified = node.child_by_field_id(fs.name).and_then(|id| {
                let scope = self.scopes.last()?;
                scope.nested.get(id.text(self.source)).cloned()
            });
            if qualified.is_some() {
                self.lower_def(node, qualified);
            }
            return;
        }
        if kind == ks.list_comprehension
            || kind == ks.dictionary_comprehension
            || kind == ks.set_comprehension
            || kind == ks.generator_expression
        {
            let mut names = Vec::new();
            let mut elems = Vec::new();
            for_each_child(node, |child| {
                if child.kind_id() == ks.for_in_clause
                    && let (Some(left), right) = two_fields(child, fs.left, fs.right)
                {
                    let start = names.len();
                    collect_target_names(left, self.source, &mut names);
                    let collection = right.map_or("", |iter| iter.text(self.source));
                    for name in names.get(start..).into_iter().flatten() {
                        elems.push((name.clone(), collection.to_owned()));
                    }
                }
            });
            // Bound for the comprehension only, so a use inside it never reads an outer name.
            let (enclosing, span) = (self.scopes.last().map(|scope| scope.callable), node.span());
            for (name, collection) in elems {
                if name != "_" {
                    self.hir.bindings.push(Binding::new(
                        name,
                        BindingSource::CollectionElem { collection },
                        enclosing,
                        span,
                        span,
                    ));
                }
            }
            self.comp_locals.push(names.into_iter().collect());
            for_each_child_cursor(cursor, |child_cursor| self.walk_cursor(child_cursor));
            drop(self.comp_locals.pop());
            return;
        }
        if kind == ks.call {
            self.lower_call(node);
        } else if kind == ks.assignment && !self.scopes.is_empty() {
            self.lower_local_assignment(node);
        } else {
            // Recurse into children.
        }
        for_each_child_cursor(cursor, |child_cursor| self.walk_cursor(child_cursor));
    }

    /// Emits a local binding for `x = ...` inside a function.
    fn lower_local_assignment(&mut self, assign: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let (Some(left), Some(right)) = two_fields(assign, fs.left, fs.right) else {
            return;
        };
        if left.kind_id() != ks.identifier {
            return;
        }
        let Some((callable, scope_span)) =
            self.scopes.last().map(|scope| (scope.callable, scope.span))
        else {
            return;
        };
        self.push_binding(
            left.text(self.source),
            right,
            Some(callable),
            scope_span,
            assign,
            None,
        );
    }

    /// Emits a binding for `name = value` with the most precise source available.
    fn push_binding(
        &mut self,
        name: &str,
        value: AstNode<'_>,
        enclosing: Option<usize>,
        scope_span: Span,
        assign: AstNode<'_>,
        cached_span: Option<Span>,
    ) {
        if name == "_" {
            return;
        }
        let ks = kinds();
        let value_kind = value.kind_id();
        let source = if value_kind == ks.call {
            BindingSource::CallReturn {
                expr: value.text(self.source).to_owned(),
                return_index: 0,
            }
        } else if value_kind == ks.attribute {
            BindingSource::FieldAccess {
                expr: value.text(self.source).to_owned(),
            }
        } else if value_kind == ks.identifier {
            let text = value.text(self.source);
            self.local_function(text).map_or_else(
                || BindingSource::Alias {
                    target: text.to_owned(),
                },
                |target| BindingSource::FunctionValue { target },
            )
        } else if value_kind == ks.lambda {
            BindingSource::FunctionValue {
                target: "<closure>".to_owned(),
            }
        } else if value_kind == ks.subscript {
            // `tc = ctx.toolchains["//t:type"]`: an element of the subscripted value.
            let Some(collection) = value.child_by_field_id(fields().value) else {
                return;
            };
            BindingSource::CollectionElem {
                collection: collection.text(self.source).to_owned(),
            }
        } else {
            // A literal has its builtin type; any other value (an operator expression) has
            // no workspace type, and the binding still shadows outer names of its name.
            BindingSource::ExplicitType {
                type_name: literal_type(value, self.source).unwrap_or("").to_owned(),
            }
        };
        let span = cached_span.unwrap_or_else(|| assign.span());
        self.hir.bindings.push(Binding::new(
            name.to_owned(),
            source,
            enclosing,
            scope_span,
            span,
        ));
    }

    /// Lowers one call expression and the function references among its arguments.
    fn lower_call(&mut self, call: AstNode<'_>) {
        let ks = kinds();
        let fs = fields();
        let (Some(func), args) = two_fields(call, fs.function, fs.arguments) else {
            return;
        };
        let func_kind = func.kind_id();
        let callee_ident = (func_kind == ks.identifier).then(|| func.text(self.source));
        let target = callee_ident.map_or_else(
            || {
                if func_kind == ks.attribute {
                    self.resolve_attribute(func)
                } else {
                    None
                }
            },
            |ident| {
                // Calling a local holding a known function (`impl = _impl`) calls it; calling
                // any other parameter or local is a call through a value of unknown type,
                // `local.__call__()` as Python records it, which the resolver reports.
                if self.local_function(ident).is_none() && self.is_local(ident) {
                    if self.is_function_local(ident) {
                        Some((None, ident.to_owned()))
                    } else {
                        Some((Some(ident.to_owned()), CALL_DUNDER.to_owned()))
                    }
                } else {
                    Some(self.resolve_bare(ident))
                }
            },
        );
        if let Some((qualifier, callee)) = target {
            self.push_call(callee, qualifier, call.span());
        } else if func_kind == ks.subscript {
            self.lower_table_call(func, call.span());
        } else {
            // A call of any other expression's value (`f()()`, `(a or b)()`): the value has
            // no name to resolve, and the calls inside it are lowered on their own.
            let text = func.text(self.source).to_owned();
            self.push_call(CALL_DUNDER.to_owned(), Some(text), call.span());
        }
        // `use_extension("//pkg:f.bzl", "ext")` uses the extension (or repository rule) `ext`
        // of that file: a reference through the load-like import `collect_tables` recorded.
        if let Some((label, symbol)) = symbol_use(call, self.source)
            && self
                .tables
                .loads
                .get(&symbol)
                .is_some_and(|loaded| loaded.kind == classify_label(&label))
        {
            self.push_call(symbol.clone(), Some(symbol), call.span());
        }
        let defines = if callee_ident.is_some_and(|name| RULE_DEF_FNS.contains(&name)) {
            Definer::Rule
        } else if callee_ident == Some("provider") {
            Definer::Provider
        } else {
            Definer::None
        };
        if let Some(arg_list) = args {
            self.lower_callback_args(arg_list, defines, callee_ident == Some("maybe"));
        }
    }

    /// Lowers `TABLE[key](..)`: a call of each function a module-level dispatch table of
    /// this file holds ([`FileTables::function_tables`]; each only possibly the one called
    /// when there are several), else a call through the subscript's value, of unknown type,
    /// which the resolver reports.
    fn lower_table_call(&mut self, subscript: AstNode<'_>, span: Span) {
        let ks = kinds();
        let table = subscript
            .child_by_field_id(fields().value)
            .filter(|value| value.kind_id() == ks.identifier)
            .map(|value| value.text(self.source))
            .filter(|name| !self.is_local(name))
            .and_then(|name| self.tables.function_tables.get(name))
            .cloned();
        let Some(entries) = table else {
            let text = subscript.text(self.source).to_owned();
            self.push_call(CALL_DUNDER.to_owned(), Some(text), span);
            return;
        };
        let Some(owner) = self.call_owner() else {
            return;
        };
        let slot = format!("__table_{}", span.start_byte);
        let possible = (entries.len() > 1).then_some(PossibleReason::ReassignableBinding);
        for entry in entries {
            let source = if self.tables.top_fns.contains(&entry) {
                BindingSource::FunctionValue { target: entry }
            } else {
                BindingSource::Alias { target: entry }
            };
            self.hir.bindings.push(
                Binding::new(slot.clone(), source, Some(owner), span, span).with_possible(possible),
            );
        }
        self.hir
            .calls
            .push(CallSite::new(slot, None, Vec::new(), Some(owner), span));
    }

    /// Emits the sites for functions passed as arguments: a call where the callee is known
    /// to run the function (a rule-like definition's `implementation`, an attribute's `cfg`
    /// or `aspects`, a rule factory's arguments), else a reference
    /// ([`CallSite::function_reference`]: `sorted(xs, key = _key)`, `apply(_cb, xs)`).
    /// `calls_first` is set for `maybe(repo_rule, ...)`, which calls its first argument.
    fn lower_callback_args(&mut self, args: AstNode<'_>, defines: Definer, calls_first: bool) {
        let ks = kinds();
        let fs = fields();
        let mut position = 0_usize;
        for_each_child(args, |arg| {
            let kind = arg.kind_id();
            if kind == ks.keyword_argument {
                let (name, value) = two_fields(arg, fs.name, fs.value);
                let key = name.map_or("", |key| key.text(self.source));
                if CALLBACK_KWARGS.contains(&key)
                    && let Some(val) = value
                {
                    let run = defines != Definer::None || BAZEL_RUN_KWARGS.contains(&key);
                    self.push_callback_ref(val, true, !run);
                }
            } else if kind == ks.identifier {
                if defines == Definer::Rule && position == 0 {
                    // `rule(_impl, ...)`: the first positional argument is the implementation.
                    self.push_callback_ref(arg, true, false);
                } else if defines == Definer::None {
                    // `maybe(checkstyle_test, ...)`: a function passed positionally, local or loaded.
                    self.push_positional_ref(arg, calls_first && position == 0);
                } else {
                    // `provider(...)` or non-first rule positional arg.
                }
            } else if (kind == ks.list || kind == ks.tuple) && defines == Definer::None {
                self.push_callback_ref(arg, false, true);
            } else {
                // Other argument kinds carry no direct function ref.
            }
            position = position.saturating_add(1);
        });
    }

    /// Emits a site for an identifier argument that names a known function: a reference
    /// when `reference` (and no definition is being lowered, [`Lowerer::defining`]), else a
    /// call.
    fn push_callback_ref(&mut self, value: AstNode<'_>, explicit: bool, reference: bool) {
        let ks = kinds();
        let kind = value.kind_id();
        if kind == ks.identifier {
            let ident = value.text(self.source);
            let local = self.local_function(ident).map(|callee| (None, callee));
            let resolved = if explicit && local.is_none() {
                self.loaded_ref(ident)
            } else {
                local
            };
            if let Some((qualifier, callee)) = resolved {
                self.push_site(callee, qualifier, value.span(), reference && !self.defining);
            }
        } else if kind == ks.list
            || kind == ks.tuple
            || (explicit
                && (kind == ks.binary_operator
                    || kind == ks.parenthesized_expression
                    || kind == ks.conditional_expression))
        {
            // `aspects = [a] + extra`, `cfg = a if c else b`: every operand may be the value.
            for_each_child(value, |child| {
                self.push_callback_ref(child, explicit, reference);
            });
        } else {
            // Other expressions are not direct function references.
        }
    }

    /// Emits a call site for an identifier passed positionally to a plain call: a local
    /// function, or a symbol loaded from this repository (resolution links it only if it is
    /// a function there). A symbol loaded from another repository may be any value
    /// (`foo(MSVC_ENVVARS)`), so it is linked only where the callee is known to call it.
    fn push_positional_ref(&mut self, value: AstNode<'_>, called: bool) {
        let ident = value.text(self.source);
        let resolved = self
            .local_function(ident)
            .map(|callee| (None, callee))
            .or_else(|| {
                let loaded = self.tables.loads.get(ident)?;
                if matches!(loaded.kind, LabelKind::External(_)) && !called {
                    return None;
                }
                self.loaded_ref(ident)
            });
        if let Some((qualifier, callee)) = resolved {
            self.push_site(callee, qualifier, value.span(), !called && !self.defining);
        }
    }

    /// The callable a call site being lowered belongs to: the innermost function scope, or,
    /// for module-level code, the file's `module_init` initializer, created on first use and
    /// grown to span every module-level statement holding a call.
    fn call_owner(&mut self) -> Option<usize> {
        if let Some(scope) = self.scopes.last() {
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

    /// Pushes a call site enclosed by the innermost scope (or `module_init`).
    fn push_call(&mut self, callee: String, qualifier: Option<String>, span: Span) {
        self.push_site(callee, qualifier, span, false);
    }

    /// Pushes a site enclosed by the innermost scope (or `module_init`): a call, or with
    /// `reference` a function named as a value and not called there
    /// ([`CallSite::function_reference`]).
    fn push_site(
        &mut self,
        callee: String,
        qualifier: Option<String>,
        span: Span,
        reference: bool,
    ) {
        let enclosing = self.call_owner();
        self.hir.calls.push(
            CallSite::new(callee, qualifier, Vec::new(), enclosing, span)
                .with_function_reference(reference),
        );
    }

    /// Returns `true` if `name` is a local of the innermost scope bound to a function value.
    fn is_function_local(&self, name: &str) -> bool {
        let Some(callable) = self.scopes.last().map(|scope| scope.callable) else {
            return false;
        };
        self.hir.bindings.iter().any(|binding| {
            binding.enclosing_callable == Some(callable)
                && binding.name == name
                && matches!(binding.source, BindingSource::FunctionValue { target: _ })
        })
    }

    /// Returns `true` if `name` is a parameter or local variable in any enclosing scope.
    fn is_local(&self, name: &str) -> bool {
        self.comp_locals.iter().any(|names| names.contains(name))
            || self.scopes.iter().any(|scope| scope.locals.contains(name))
    }

    /// Returns the qualified callable name if `name` is a visible nested or top-level
    /// function of this file (not shadowed by a local or comprehension variable).
    fn local_function(&self, name: &str) -> Option<String> {
        if self.comp_locals.iter().any(|names| names.contains(name)) {
            return None;
        }
        for scope in self.scopes.iter().rev() {
            if let Some(full) = scope.nested.get(name) {
                return Some(full.clone());
            }
            if scope.locals.contains(name) {
                return None;
            }
        }
        self.tables.top_fns.contains(name).then(|| name.to_owned())
    }

    /// Follows module-level aliases (`_a = _f`, where `_a` has exactly one module-level
    /// assignment) from `name` to the name they stand for, at most [`MAX_ALIAS_HOPS`] deep.
    /// A name that is itself a function, a loaded symbol or not a once-bound alias is kept.
    fn module_alias_target<'name>(&'name self, name: &'name str) -> &'name str {
        let mut current = name;
        for _ in 0..MAX_ALIAS_HOPS {
            if self.tables.top_fns.contains(current) || self.tables.loads.contains_key(current) {
                break;
            }
            let once = self.tables.assignment_counts.get(current) == Some(&1);
            match self.tables.aliases.get(current) {
                Some(target) if once && target != current => current = target,
                Some(_) | None => break,
            }
        }
        current
    }

    /// Returns `(qualifier, callee)` for a reference to a loaded symbol, if `name` is one.
    fn loaded_ref(&self, name: &str) -> Option<(Option<String>, String)> {
        if self.is_local(name) || self.tables.top_fns.contains(name) {
            return None;
        }
        let loaded = self.tables.loads.get(name)?;
        Some((Some(name.to_owned()), loaded.symbol.clone()))
    }

    /// Resolves a bare call `name()` to `(qualifier, callee)`.
    fn resolve_bare(&self, name: &str) -> (Option<String>, String) {
        if let Some(full) = self.local_function(name) {
            return (None, full);
        }
        if let Some(loaded) = self.loaded_ref(name) {
            return loaded;
        }
        // Module-level code of a BUILD, `WORKSPACE` or `MODULE.bazel` file sees every native
        // rule as a predeclared global (`cc_library(...)` is `native.cc_library(...)`); a
        // `.bzl` file cannot call an undeclared name at module level at all.
        if self.scopes.is_empty()
            && !self.is_local(name)
            && !self.tables.loads.contains_key(name)
            && !self.tables.assignment_counts.contains_key(name)
            && !crate::is_global_function(name)
        {
            return (Some(NATIVE.to_owned()), name.to_owned());
        }
        (None, name.to_owned())
    }

    /// The Bazel context type (`ctx`, `repository_ctx`, `module_ctx`) the identifier `root`
    /// holds: a parameter that is one by its rule-like definition or by convention, never
    /// reassigned or shadowed.
    fn ctx_type(&self, root: AstNode<'_>) -> Option<&'static str> {
        if root.kind_id() != kinds().identifier {
            return None;
        }
        let name = root.text(self.source);
        if self.is_local(BAZEL_API) || self.comp_locals.iter().any(|names| names.contains(name)) {
            return None;
        }
        let scope = self
            .scopes
            .iter()
            .rev()
            .find(|scope| scope.locals.contains(name))?;
        if scope.assigned.contains(name) {
            return None;
        }
        scope.ctx_params.get(name).copied()
    }

    /// For a call of the member `member` on `object`, when that is a function of Bazel's
    /// API on one of its context objects (`ctx.runfiles()`, `ctx.actions.run()`,
    /// `ctx.fragments.cpp.minimum_os_version()`, `rctx.execute()` with `rctx` a
    /// `repository_ctx` parameter), the qualifier naming its API type under [`BAZEL_API`]
    /// (`bazel.ctx.actions`, `bazel.repository_ctx`), whatever the parameter is called.
    /// Only members Bazel documents are named ([`crate::ctx_api_member`]): any other
    /// (`ctx.helper()`, a field of a struct that merely is called `ctx`) is a call on a
    /// value of unknown type. Values read from the context (`ctx.attr.dep`,
    /// `ctx.toolchains[...]`) are user data, not API objects.
    fn ctx_api_qualifier(&self, object: AstNode<'_>, member: &str) -> Option<String> {
        let ks = kinds();
        let fs = fields();
        let mut path: Vec<&str> = Vec::new();
        let mut root = object;
        while root.kind_id() == ks.attribute {
            let (inner, name) = two_fields(root, fs.object, fs.attribute);
            path.push(name?.text(self.source));
            root = inner?;
        }
        path.reverse();
        let ty = self.ctx_type(root)?;
        crate::ctx_api_member(ty, &path, member).then(|| {
            let mut qualifier = format!("{BAZEL_API}.{ty}");
            for step in path {
                qualifier.push('.');
                qualifier.push_str(step);
            }
            qualifier
        })
    }

    /// Resolves `obj.attr()` to `(qualifier, callee)`, rewriting same-file struct namespaces.
    fn resolve_attribute(&self, func: AstNode<'_>) -> Option<(Option<String>, String)> {
        let ks = kinds();
        let fs = fields();
        let (Some(object), Some(attr_node)) = two_fields(func, fs.object, fs.attribute) else {
            return None;
        };
        let attr = attr_node.text(self.source);
        if let Some(api) = self.ctx_api_qualifier(object, attr) {
            return Some((Some(api), attr.to_owned()));
        }
        let object_text = object.text(self.source);
        if object.kind_id() == ks.identifier
            && !self.is_local(object_text)
            && let Some(target) = self
                .tables
                .structs
                .get(object_text)
                .and_then(|members| members.get(attr))
                .map(|member| self.module_alias_target(member))
            && let Some(resolved) = self
                .local_function(target)
                .map(|callee| (None, callee))
                .or_else(|| self.loaded_ref(target))
        {
            return Some(resolved);
        }
        Some((Some(object_text.to_owned()), attr.to_owned()))
    }
}

#[cfg(test)]
mod tests {
    use uhdiff_hir::hir::{BindingSource, File};

    use super::file;

    /// `(language, module, name, declared)` of every build fact of `source`.
    fn build_facts(source: &str) -> Vec<(String, Option<String>, String, String)> {
        file(source)
            .expect("parses")
            .generated
            .into_iter()
            .map(|fact| (fact.language, fact.module, fact.name, fact.declared))
            .collect()
    }

    #[test]
    fn records_repository_names_and_local_overrides() {
        let fact = |name: &str, dir: &str| {
            (
                "starlark".to_owned(),
                Some(dir.to_owned()),
                name.to_owned(),
                "#repo".to_owned(),
            )
        };
        assert_eq!(
            build_facts(concat!(
                "module(name = \"my_mod\", repo_name = \"short\", version = \"1\")\n",
                "bazel_dep(name = \"rules_x\", version = \"1\")\n",
                "local_path_override(module_name = \"rules_x\", path = \"../..\")\n",
            )),
            vec![
                fact("my_mod", ""),
                fact("short", ""),
                fact("rules_x", "../.."),
            ]
        );
        assert_eq!(
            build_facts(concat!(
                "workspace(name = \"wsname\")\n",
                "local_repository(name = \"vendored\", path = \"third_party/vendored\")\n",
                "http_archive(name = \"remote\", urls = [])\n",
            )),
            vec![fact("wsname", ""), fact("vendored", "third_party/vendored")]
        );
        // Computed names say nothing.
        assert_eq!(build_facts("module(name = NAME)\n"), vec![]);
    }

    #[test]
    fn records_go_import_paths_of_proto_sources() {
        let facts = build_facts(concat!(
            "proto_library(name = \"a_proto\", srcs = [\"a.proto\", \"sub/b.proto\"])\n",
            "proto_library(name = \"c_proto\", srcs = [\":c.proto\"])\n",
            "go_proto_library(\n",
            "    name = \"a_go_proto\",\n",
            "    importpath = \"example.com/app/proto/a\",\n",
            "    proto = \":a_proto\",\n",
            ")\n",
            "go_grpc_library(\n",
            "    name = \"c_go_grpc\",\n",
            "    importpath = \"example.com/app/proto/c\",\n",
            "    protos = [\":c_proto\", \"//other:d_proto\"],\n",
            ")\n",
            "go_proto_library(name = \"no_path\", proto = \":a_proto\")\n",
        ));
        let binding = |module: &str, src: &str| {
            (
                "go".to_owned(),
                Some(module.to_owned()),
                String::new(),
                format!("#proto:{src}"),
            )
        };
        // Only sources in the package directory, of targets of the same package.
        assert_eq!(
            facts,
            vec![
                binding("example.com/app/proto/a", "a.proto"),
                binding("example.com/app/proto/c", "c.proto"),
            ]
        );
    }

    #[test]
    fn extracts_starlark_loads_defs_and_calls() {
        let source = concat!(
            "load(\"@rules_go//go:def.bzl\", \"go_binary\", lib = \"go_library\")\n",
            "\n",
            "def my_macro(name):\n",
            "    lib(name = name)\n",
            "\n",
            "go_binary(name = \"app\")\n",
        );

        let hir = file(source).expect("valid Starlark should extract");

        assert_eq!(hir.imports.len(), 2);
        assert_eq!(hir.imports[0].path, "@rules_go//go:def.bzl");
        assert_eq!(hir.imports[0].symbol.as_deref(), Some("go_binary"));
        assert_eq!(hir.imports[1].symbol.as_deref(), Some("go_library"));
        assert_eq!(hir.imports[1].alias.as_deref(), Some("lib"));

        // `go_binary(...)` is module-level code: the file's `module_init` calls it.
        assert_eq!(hir.callables.len(), 2);
        assert_eq!(hir.callables[0].name, "my_macro");
        assert_eq!(hir.callables[1].name, "module-init");
        assert!(hir.callables[1].is_initializer);
        assert_eq!(hir.calls[1].enclosing_callable, Some(1));
        assert_eq!(hir.calls.len(), 2);
        assert_eq!(hir.calls[0].callee, "go_library");
        assert_eq!(hir.calls[0].qualifier.as_deref(), Some("lib"));
        assert_eq!(hir.calls[1].callee, "go_binary");
    }

    #[test]
    fn resolves_load_labels_relative_to_workspace() {
        let source = concat!(
            "load(\"//lib:paths.bzl\", \"paths\")\n",
            "load(\"@//rules/private:bzl_library.bzl\", _lib = \"bzl_library\")\n",
            "load(\":local.bzl\", _helper = \"helper\")\n",
            "def f():\n",
            "    paths.join(\"a\")\n",
            "    _lib()\n",
            "    _helper()\n",
        );
        let hir = file(source).expect("valid Starlark should extract");

        let paths: Vec<&str> = hir.imports.iter().map(|imp| imp.path.as_str()).collect();
        // `@//` keeps its marker: the main repository, not necessarily the file's own.
        assert_eq!(
            paths,
            [
                ":local.bzl",
                "@//rules/private:bzl_library.bzl",
                "//lib:paths.bzl"
            ]
        );
        let calls: Vec<(Option<&str>, &str)> = hir
            .calls
            .iter()
            .map(|call| (call.qualifier.as_deref(), call.callee.as_str()))
            .collect();
        assert_eq!(
            calls,
            [
                (Some("paths"), "join"),
                (Some("_lib"), "bzl_library"),
                (Some("_helper"), "helper"),
            ]
        );
    }

    #[test]
    fn models_rules_providers_structs_and_nested_defs() {
        let source = concat!(
            "FooInfo = provider(fields = [\"a\", \"b\"])\n",
            "def _join(a):\n",
            "    return a\n",
            "def _impl(ctx):\n",
            "    def inner():\n",
            "        return _join(1)\n",
            "    inner()\n",
            "    ns.join(2)\n",
            "    cb = ctx.attr.cb\n",
            "    cb()\n",
            "    fn = _join\n",
            "    fn()\n",
            "    return [FooInfo(a = 1)]\n",
            "foo = rule(implementation = _impl, provides = [FooInfo])\n",
            "ns = struct(join = _join, info = FooInfo)\n",
            "bar = repository_rule(_join, doc = \"x\")\n",
        );
        let hir = file(source).expect("valid Starlark should extract");

        let callables: Vec<&str> = hir
            .callables
            .iter()
            .map(|callable| callable.name.as_str())
            .collect();
        assert_eq!(
            callables,
            // `module_init` owns the module-level `provider(...)` / `struct(...)` calls.
            [
                "module-init",
                "_join",
                "_impl",
                "_impl.inner",
                "foo",
                "join",
                "bar"
            ]
        );
        let member = &hir.callables[5];
        assert_eq!(member.owner_type.as_deref(), Some("ns"));

        let edges: Vec<(Option<&str>, &str)> = hir
            .calls
            .iter()
            .map(|call| {
                (
                    call.enclosing_callable
                        .map(|idx| hir.callables[idx].name.as_str()),
                    call.callee.as_str(),
                )
            })
            .collect();
        assert!(edges.contains(&(Some("_impl.inner"), "_join")));
        assert!(edges.contains(&(Some("_impl"), "_impl.inner")));
        assert!(edges.contains(&(Some("_impl"), "_join")));
        assert!(edges.contains(&(Some("foo"), "_impl")));
        assert!(edges.contains(&(Some("bar"), "_join")));
        assert!(edges.contains(&(Some("join"), "_join")));
        // A call through a local value is recorded (the resolver reports it), not dropped.
        assert!(edges.contains(&(Some("_impl"), "__call__")));
        assert!(edges.contains(&(Some("_impl"), "fn")));
        assert_eq!(hir.types[2].methods, ["join"]);

        let types: Vec<&str> = hir.types.iter().map(|decl| decl.name.as_str()).collect();
        assert_eq!(types, ["FooInfo", "foo", "ns"]);
        assert_eq!(hir.types[0].fields.len(), 2);
        assert_eq!(hir.types[1].fields[0].type_name, "FooInfo");
        assert_eq!(hir.types[2].fields[1].type_name, "FooInfo");
        assert!(hir.bindings.iter().any(|binding| binding.name == "ns"
            && matches!(
                binding.source,
                BindingSource::CallReturn {
                    expr: _,
                    return_index: _
                }
            )));
    }

    fn call_pairs(hir: &File) -> Vec<(Option<&str>, Option<&str>, &str)> {
        hir.calls
            .iter()
            .map(|call| {
                (
                    call.enclosing_callable
                        .map(|idx| hir.callables[idx].name.as_str()),
                    call.qualifier.as_deref(),
                    call.callee.as_str(),
                )
            })
            .collect()
    }

    #[test]
    fn struct_members_follow_module_level_aliases() {
        let source = concat!(
            "load(\"//lib:x.bzl\", \"loaded\")\n",
            "def _real():\n",
            "    pass\n",
            "_alias = _real\n",
            "_twice = _alias\n",
            "_loaded_alias = loaded\n",
            "_rebound = _real\n",
            "_rebound = None\n",
            "ns = struct(a = _alias, b = _twice, c = _loaded_alias, d = _rebound)\n",
            "def use():\n",
            "    ns.a()\n",
        );
        let hir = file(source).expect("valid Starlark should extract");
        let methods: Vec<&str> = hir
            .types
            .iter()
            .find(|decl| decl.name == "ns")
            .map_or_else(Vec::new, |decl| {
                decl.methods.iter().map(String::as_str).collect()
            });
        assert_eq!(methods, ["a", "b", "c"]);
        let calls = call_pairs(&hir);
        assert!(calls.contains(&(Some("a"), None, "_real")));
        assert!(calls.contains(&(Some("b"), None, "_real")));
        assert!(calls.contains(&(Some("c"), Some("loaded"), "loaded")));
        assert!(calls.contains(&(Some("use"), None, "_real")));
    }

    #[test]
    fn positional_function_refs_link_local_and_in_repo_loads() {
        let source = concat!(
            "load(\"//lib:x.bzl\", \"in_repo\")\n",
            "load(\"@other//:y.bzl\", \"ENVVARS\", \"repo_rule\")\n",
            "load(\"@bazel_tools//tools/build_defs/repo:utils.bzl\", \"maybe\")\n",
            "def _local():\n",
            "    pass\n",
            "def setup():\n",
            "    maybe(repo_rule, name = \"r\")\n",
            "    register(_local, in_repo, ENVVARS, repo_rule)\n",
        );
        let hir = file(source).expect("valid Starlark should extract");
        let calls = call_pairs(&hir);
        assert!(calls.contains(&(Some("setup"), None, "_local")));
        assert!(calls.contains(&(Some("setup"), Some("in_repo"), "in_repo")));
        let repo_rule_refs = calls
            .iter()
            .filter(|(_, qualifier, _)| *qualifier == Some("repo_rule"))
            .count();
        assert_eq!(repo_rule_refs, 1, "only maybe's first argument is called");
        assert!(!calls.iter().any(|(_, _, callee)| *callee == "ENVVARS"));
    }
}
