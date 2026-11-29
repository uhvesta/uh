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

use seated_tree::SeatedTree;
use uhdiff_hir::hir::{
    self, Binding, BindingSource, CallSite, Callable, CallableKind, Field, Import, Param, TypeDecl,
    TypeKind,
};
use uhdiff_hir::parse::treesitter::{ParseError, ParsedTree, Span};

use crate::ast::{
    AstNode, TreeCursor, def_parts, fields, first_child, for_each_child, for_each_child_cursor,
    kinds, parse_with, two_fields,
};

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

/// Keyword arguments whose identifier value is a function reference invoked by the callee.
const CALLBACK_KWARGS: &[&str] = &[
    "callback",
    "cmp",
    "comparator",
    "fn",
    "func",
    "handler",
    "implementation",
    "initializer",
    "key",
    "mapper",
    "pred",
    "predicate",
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
}

/// One lexical function scope while walking bodies.
#[derive(Debug)]
struct Scope {
    /// Index into [`hir::File::callables`].
    callable: usize,
    /// Nested `def`s visible in this scope: short name -> qualified name.
    nested: BTreeMap<String, String>,
    /// Parameters and local variables (shadow file-level names).
    locals: BTreeSet<String>,
    /// Span of the whole function (binding visibility scope).
    span: Span,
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
    };
    lowerer.lower_module(root);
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
    tables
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

    let right_kind = right.kind_id();
    if left_kind == ks.identifier && right_kind == ks.identifier {
        if let Some(name) = first_name {
            drop(tables.aliases.insert(name, right.text(source).to_owned()));
        }
        return;
    }
    if right_kind != ks.call {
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
        if rule_provider_refs(right, source).is_some() {
            let _: bool = tables.type_names.insert(name.clone());
        }
        let _: bool = tables.top_fns.insert(name);
    } else if callee == "provider" {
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
        return LabelKind::Workspace(format!("//{rest}"));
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
                self.lower_def(child, None);
                return;
            }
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
                self.walk(expr);
            }
        });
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

        if let Some(rule_fn) = callee
            && RULE_DEF_FNS.contains(&rule_fn)
            && left_kind == ks.identifier
            && let Some(name) = first_name
        {
            self.lower_rule_def(name, assign, right);
            return;
        }
        let mut cached_span = None;
        if callee == Some("provider")
            && let Some(name) = first_name
        {
            let span = *cached_span.get_or_insert_with(|| assign.span());
            self.push_provider(name, right, span);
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
        self.scopes.push(Scope {
            callable: idx,
            nested: BTreeMap::new(),
            locals: BTreeSet::new(),
            span: assign_span,
        });
        self.walk(call);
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
                    .filter(|val| *val != name && self.tables.type_names.contains(*val))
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
        self.scopes.push(Scope {
            callable: idx,
            nested,
            locals: param_names.into_iter().collect(),
            span: def_span,
        });
        for default in defaults {
            self.walk(default);
        }
        if let Some(body_node) = body {
            let mut body_cursor = body_node.walk();
            self.collect_locals_cursor(&mut body_cursor);
            self.walk_cursor(&mut body_cursor);
        }
        drop(self.scopes.pop());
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
            if (kind == ks.assignment
                || kind == ks.augmented_assignment
                || kind == ks.for_statement
                || kind == ks.for_in_clause)
                && let Some(left) = child.child_by_field_id(fs.left)
            {
                self.add_locals(left);
            }
            self.collect_locals_cursor(child_cursor);
        });
    }

    /// Adds the identifiers bound by an assignment / loop target to the innermost scope.
    fn add_locals(&mut self, target: AstNode<'_>) {
        let ks = kinds();
        let Some(scope) = self.scopes.last_mut() else {
            return;
        };
        if target.kind_id() == ks.identifier {
            let _: bool = scope.locals.insert(target.text(self.source).to_owned());
        } else {
            let source = self.source;
            for_each_child(target, |child| {
                if child.kind_id() == ks.identifier {
                    let _: bool = scope.locals.insert(child.text(source).to_owned());
                }
            });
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
        } else {
            return;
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
                // Calling a parameter or local variable is a dynamic call with no static target,
                // unless the local holds a known function (`impl = _impl`).
                if self.local_function(ident).is_none()
                    && self.is_local(ident)
                    && !self.is_function_local(ident)
                {
                    None
                } else {
                    Some(self.resolve_bare(ident))
                }
            },
        );
        if let Some((qualifier, callee)) = target {
            self.push_call(callee, qualifier, call.span());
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

    /// Emits call sites for function references passed as arguments.
    /// `calls_first` is set for `maybe(repo_rule, ...)`, which calls its first argument.
    fn lower_callback_args(&mut self, args: AstNode<'_>, defines: Definer, calls_first: bool) {
        let ks = kinds();
        let fs = fields();
        let mut position = 0_usize;
        for_each_child(args, |arg| {
            let kind = arg.kind_id();
            if kind == ks.keyword_argument {
                let (name, value) = two_fields(arg, fs.name, fs.value);
                if name.is_some_and(|key| CALLBACK_KWARGS.contains(&key.text(self.source)))
                    && let Some(val) = value
                {
                    self.push_callback_ref(val, true);
                }
            } else if kind == ks.identifier {
                if defines == Definer::Rule && position == 0 {
                    // `rule(_impl, ...)`: the first positional argument is the implementation.
                    self.push_callback_ref(arg, true);
                } else if defines == Definer::None {
                    // `maybe(checkstyle_test, ...)`: a function passed positionally, local or loaded.
                    self.push_positional_ref(arg, calls_first && position == 0);
                } else {
                    // `provider(...)` or non-first rule positional arg.
                }
            } else if (kind == ks.list || kind == ks.tuple) && defines == Definer::None {
                self.push_callback_ref(arg, false);
            } else {
                // Other argument kinds carry no direct function ref.
            }
            position = position.saturating_add(1);
        });
    }

    /// Emits a call site for an identifier argument that names a known function.
    fn push_callback_ref(&mut self, value: AstNode<'_>, explicit: bool) {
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
                self.push_call(callee, qualifier, value.span());
            }
        } else if kind == ks.list || kind == ks.tuple {
            for_each_child(value, |child| self.push_callback_ref(child, explicit));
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
            self.push_call(callee, qualifier, value.span());
        }
    }

    /// Pushes a call site enclosed by the innermost scope (or top level).
    fn push_call(&mut self, callee: String, qualifier: Option<String>, span: Span) {
        let enclosing = self.scopes.last().map(|scope| scope.callable);
        self.hir.calls.push(CallSite::new(
            callee,
            qualifier,
            Vec::new(),
            enclosing,
            span,
        ));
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
        self.scopes.iter().any(|scope| scope.locals.contains(name))
    }

    /// Returns the qualified callable name if `name` is a visible nested or top-level
    /// function of this file (not shadowed by a local variable).
    fn local_function(&self, name: &str) -> Option<String> {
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
        self.loaded_ref(name)
            .unwrap_or_else(|| (None, name.to_owned()))
    }

    /// Resolves `obj.attr()` to `(qualifier, callee)`, rewriting same-file struct namespaces.
    fn resolve_attribute(&self, func: AstNode<'_>) -> Option<(Option<String>, String)> {
        let ks = kinds();
        let fs = fields();
        let (Some(object), Some(attr_node)) = two_fields(func, fs.object, fs.attribute) else {
            return None;
        };
        let attr = attr_node.text(self.source);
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

        assert_eq!(hir.callables.len(), 1);
        assert_eq!(hir.callables[0].name, "my_macro");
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
        assert_eq!(
            paths,
            [
                ":local.bzl",
                "//rules/private:bzl_library.bzl",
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
            ["_join", "_impl", "_impl.inner", "foo", "join", "bar"]
        );
        let member = &hir.callables[4];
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
        assert!(!edges.iter().any(|(_, callee)| *callee == "cb"));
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
