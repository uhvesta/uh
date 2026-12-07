//! Per-file name-resolution context for the Rust extractor.
//!
//! The core resolves calls by name, without knowing Rust module paths. Before lowering a
//! file, this module gathers what the file itself says about names: the modules it
//! declares, the `use` imports that point inside the crate (`crate::`, `self::`,
//! `super::`, local `mod`s) and those that point at other crates, plus the types, free
//! functions, inherent methods and `macro_rules!` declared locally. Lowering then rewrites
//! Rust paths into the qualifier and type strings the core understands.

#![expect(
    clippy::field_scoped_visibility_modifiers,
    reason = "crate-private lowering state shared between the extractor modules"
)]

use alloc::collections::{BTreeMap, BTreeSet};
use core::mem;

use uhdiff_hir::hir::Import;
use uhdiff_hir::parse::treesitter::Span;

use crate::ast::{
    AstNode, TreeCursor, field_ids, for_each_named_child, for_each_named_child_cursor, kinds,
};
use crate::extract::{ELEM, impl_owner, type_param_names};

/// Lexical scope in which a `use` entry was declared.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum UseScope {
    /// Declared at file or inline-module scope.
    Module,
    /// Declared inside a function, method, or block body.
    Body,
}

/// One flattened `use` entry: the full path segments plus the name it binds locally.
#[derive(Debug, Clone)]
pub(crate) struct UseEntry {
    /// Full `::`-separated path segments (`["crate", "attr", "Attrs"]`).
    pub(crate) segments: Vec<String>,
    /// Name bound in this file (the alias, or the last segment).
    pub(crate) local: String,
    /// `true` for a `path::*` glob import.
    pub(crate) is_glob: bool,
    /// How many inline `mod m { .. }` bodies hold the `use` (0 at file level); inside one,
    /// `self`/`super` are relative to that inline module rather than to the file.
    pub(crate) inline_depth: u32,
    /// `true` for a `use` with a visibility (`pub use`, `pub(crate) use`): a re-export.
    pub(crate) is_pub: bool,
    /// `true` when every enclosing inline `mod` is `pub` and not `#[cfg(test)]`.
    pub(crate) in_pub_inline_mod: bool,
    /// Whether the `use` was declared at module scope or inside a body.
    pub(crate) scope: UseScope,
    /// Source span of the entry.
    pub(crate) span: Span,
}

/// How the first segment of a Rust path resolves.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum PathRoot {
    /// A path inside this crate. Holds the last type-like (uppercase) segment, if any.
    Internal(Option<String>),
    /// A path into another crate. Holds the qualifier the core resolves via an import
    /// (the import's local name or a synthesized crate-root import).
    External(String),
    /// A path starting with `Self`.
    SelfType,
    /// A path that cannot be classified (e.g. `<Token![Self]>::default`).
    Unknown,
}

/// A same-file `macro_rules!` arm matching `($arg:expr, |$param:ident| $body:expr) => { ... }`.
#[derive(Debug, Clone)]
pub(crate) struct ClosureMacroRule {
    /// Metavariable for the first expression argument (e.g. `"$self"`).
    pub(crate) arg_var: String,
    /// Metavariable for the closure parameter identifier (e.g. `"$x"`).
    pub(crate) param_var: String,
    /// Metavariable for the closure body expression (e.g. `"$e"`).
    pub(crate) body_var: String,
    /// Expansion template text (body of the rule without outer delimiters).
    pub(crate) template: String,
}

/// Names declared or imported by one Rust source file.
#[derive(Debug, Default)]
pub(crate) struct FileCtx {
    /// Names of `mod` items declared anywhere in the file.
    pub(crate) local_mods: BTreeSet<String>,
    /// Top-level inline modules whose body includes generated code (`include_proto!`,
    /// `include!`): a path through one names an item the file does not declare.
    generated_mods: BTreeSet<String>,
    /// Out-of-line `mod x;` items at the file's top level (child modules in their own files).
    pub(crate) file_mods: BTreeSet<String>,
    /// Crate-internal imports at file level: local name -> full path segments.
    pub(crate) internal: BTreeMap<String, Vec<String>>,
    /// Crate-internal imports inside inline `mod`s: the innermost module's item span, the
    /// local name and the full path segments. They name items only in that module.
    inline_internal: Vec<(Span, String, Vec<String>)>,
    /// Renamed crate-internal imports inside inline `mod`s (`use crate::x::Thing as Run;`):
    /// the module's item span, the local name, the `::`-free spelling of the full path
    /// (`crate__x__Thing`) and the `use` span. Calls and types through the alias are spelled
    /// that way, bound by a synthesized [`Import`], because a type lookup by the local name
    /// cannot tell the module's alias from a same-named item of the file.
    inline_renamed: Vec<(Span, String, String, Vec<String>, Span)>,
    /// Item spans of the inline `mod`s seen during the scan.
    inline_mods: Vec<Span>,
    /// Every `mod` item of the file (inline or `mod x;`): the item span of the inline `mod`
    /// it is declared in (`None` at file level), its name, and its own item span when it is
    /// inline. This is the file's module tree, which [`Self::normalize_path`] reads paths
    /// against.
    mod_tree: Vec<(Option<Span>, String, Option<Span>)>,
    /// Item spans of the inline `mod`s that glob-import their parent (`use super::*;`), so
    /// every name in scope there is in scope in them too.
    super_glob_mods: Vec<Span>,
    /// Item spans of the inline `mod`s enclosing the item being scanned, outermost first.
    scan_mod_stack: Vec<Span>,
    /// Item span of the innermost inline `mod` being lowered (`None` at file level), which
    /// selects that module's imports in [`Self::alias`].
    pub(crate) current_mod: Option<Span>,
    /// External imports: local name -> full path segments.
    pub(crate) external: BTreeMap<String, Vec<String>>,
    /// External `use` entries, emitted as [`Import`]s.
    pub(crate) external_uses: Vec<UseEntry>,
    /// Types (struct/enum/union/trait/alias) declared in the file.
    pub(crate) local_types: BTreeSet<String>,
    /// Lowercase non-primitive names used in type position (`type_identifier`) in this file.
    pub(crate) used_types: BTreeSet<String>,
    /// Free functions declared in the file.
    pub(crate) local_fns: BTreeSet<String>,
    /// Methods declared in `impl` blocks of this file, by normalized owner.
    pub(crate) owner_methods: BTreeMap<String, BTreeSet<String>>,
    /// Workspace traits implemented in this file for each non-blanket target type
    /// (`impl Custom for ReadDir {}` -> `"ReadDir" => ["Custom"]`), keyed by target short name.
    pub(crate) impl_traits_by_owner: BTreeMap<String, Vec<String>>,
    /// `impl Deref for Owner { type Target = T; }` target types declared in this file,
    /// keyed by normalized `Owner` (`"str"`, `"slice"`, `"slice_u8"`, `"#generic"`, or type name).
    pub(crate) deref_targets: BTreeMap<String, String>,
    /// Standard derivable traits (`Clone`, `Hash`, `PartialOrd`, `Ord`, `PartialEq`, `Eq`,
    /// `Debug`, `Default`) attached via `#[derive(...)]` to each struct/enum/union in this file.
    pub(crate) derived_std_traits: BTreeMap<String, BTreeSet<String>>,
    /// Methods declared in this file (inherent or trait) whose return type (after peeling
    /// `&`/`&mut`) is `Self`, keyed by owner name (`impl` target or `trait` name).
    pub(crate) self_return_methods: BTreeMap<String, BTreeSet<String>>,
    /// Functions/methods declared in this file that return a raw pointer (`*const T`/`*mut T`),
    /// keyed by `(owner, fn_name)`.
    pub(crate) pointer_fns: BTreeSet<(Option<String>, String)>,
    /// Functions/methods declared in this file whose return type (after peeling `&`/`Pin`/`Box`)
    /// is a std interior-mutability cell (`RefCell`, `Mutex`, etc.), keyed by `(owner, fn_name)`.
    pub(crate) cell_return_fns: BTreeMap<(Option<String>, String), String>,
    /// Functions/methods declared in this file whose return type (after peeling `Pin`/`&`/`Box`)
    /// is an associated type `Param::Assoc`, keyed by `(owner, fn_name)`.
    pub(crate) assoc_return_fns: BTreeMap<(Option<String>, String), (String, String)>,
    /// `macro_rules!` names declared in the file.
    pub(crate) local_macros: BTreeSet<String>,
    /// Same-file `macro_rules!` closure-dispatch rules (`($e:expr, |$x:ident| $b:expr) => { ... }`).
    pub(crate) closure_macros: BTreeMap<String, ClosureMacroRule>,
    /// C-ABI `extern "C"` declarations `(inline_mod_span, rust_name, c_symbol)` in this file.
    pub(crate) extern_c_fns: Vec<(Option<Span>, String, String)>,
    /// Whether the file declares an out-of-line `mod x;` (a child module in another file,
    /// which may reach this file's private items).
    pub(crate) has_child_mod_files: bool,
    /// Whether the file glob-imports a crate-internal module (`use crate::util::*`), which
    /// may bring any free function into scope.
    pub(crate) has_internal_glob: bool,
    /// Crate-internal, non-glob `use` entries with their expanded paths.
    pub(crate) internal_uses: Vec<UseEntry>,
    /// Crate-internal module globs outside inline modules (`pub use self::h1::*`, and the
    /// private `use crate::traits::*` that brings a module's traits into scope), with their
    /// expanded module paths.
    pub(crate) internal_globs: Vec<UseEntry>,
    /// Nesting depth of inline `mod` bodies during the scan.
    inline_mod_depth: u32,
    /// Whether all currently enclosing inline `mod` bodies are `pub` and not `#[cfg(test)]`.
    in_pub_inline_mod: bool,
    /// Nesting depth of function, method, or block bodies during [`Self::scan`].
    in_body_depth: u32,
}

/// Unwraps `#[...]` / `#![...]` and an optional Rust 2024 `unsafe(...)` wrapper around an attribute.
fn unwrap_attr_inner(attr_text: &str) -> &str {
    let trimmed = attr_text.trim();
    let inner = trimmed
        .strip_prefix("#![")
        .or_else(|| trimmed.strip_prefix("#["))
        .and_then(|rest| rest.strip_suffix(']'))
        .map_or("", str::trim);
    if let Some(after_unsafe) = inner.strip_prefix("unsafe") {
        let rest = after_unsafe.trim_start();
        if let Some(inside) = rest
            .strip_prefix('(')
            .and_then(|text| text.strip_suffix(')'))
        {
            return inside.trim();
        }
    }
    inner
}

/// Returns `true` when `attr_text` is `#[no_mangle]` or `#[unsafe(no_mangle)]`.
pub(crate) fn is_no_mangle_attr(attr_text: &str) -> bool {
    unwrap_attr_inner(attr_text) == "no_mangle"
}

/// Extracts the string literal value of `#[<key> = "..."]` or `#[unsafe(<key> = "...")]`.
pub(crate) fn extract_attr_string_value(attr_text: &str, key: &str) -> Option<String> {
    let inner = unwrap_attr_inner(attr_text);
    let after_key = inner.strip_prefix(key)?.trim_start();
    let after_eq = after_key.strip_prefix('=')?.trim();
    let quoted = after_eq.strip_prefix('"')?.strip_suffix('"')?;
    (!quoted.is_empty()).then(|| quoted.to_owned())
}

/// Returns `true` when `foreign_mod` is a C-ABI `extern` block (`extern "C"`, `extern "system"`,
/// or `extern { ... }`).
pub(crate) fn is_c_abi_foreign_mod(foreign_mod: AstNode<'_>, src: &str) -> bool {
    let ks = kinds();
    for child in foreign_mod.named_children() {
        if child.kind_id() == ks.extern_modifier {
            for sub in child.named_children() {
                if sub.kind_id() == ks.string_literal {
                    let abi = sub.text(src).trim_matches('"');
                    return matches!(abi, "C" | "C-unwind" | "system" | "system-unwind");
                }
            }
            return true;
        }
    }
    false
}

/// Returns `true` when `attr_text` is a test-only `#[cfg(...)]` attribute, such as
/// `#[cfg(test)]` or `#[cfg(all(test, ...))]` (but NOT `#[cfg(not(all(test, ...)))]`).
pub(crate) fn is_cfg_test_attr(attr_text: &str) -> bool {
    let trimmed = attr_text.trim();
    let inner = trimmed
        .strip_prefix("#![")
        .or_else(|| trimmed.strip_prefix("#["))
        .and_then(|rest| rest.strip_suffix(']'))
        .map_or("", str::trim);
    let Some(after_cfg) = inner.strip_prefix("cfg") else {
        return false;
    };
    let Some(pred) = after_cfg
        .trim_start()
        .strip_prefix('(')
        .and_then(|rest| rest.strip_suffix(')'))
        .map(str::trim)
    else {
        return false;
    };
    if pred == "test" {
        return true;
    }
    let Some(after_all) = pred.strip_prefix("all") else {
        return false;
    };
    let Some(all_inner) = after_all
        .trim_start()
        .strip_prefix('(')
        .and_then(|rest| rest.strip_suffix(')'))
    else {
        return false;
    };
    // Check top-level comma-separated predicates inside `all(...)`.
    let mut depth: u32 = 0;
    let mut start = 0;
    for (idx, ch) in all_inner.char_indices() {
        match ch {
            '(' => depth = depth.saturating_add(1),
            ')' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                if all_inner.get(start..idx).map(str::trim) == Some("test") {
                    return true;
                }
                start = idx.saturating_add(1);
            }
            _ => {}
        }
    }
    all_inner.get(start..).map(str::trim) == Some("test")
}

/// Returns `true` when `attr_text` is a Windows-only `#[cfg(...)]` attribute (`#[cfg(windows)]`
/// or `#[cfg(target_os = "windows")]`, excluding `not(...)`).
fn is_cfg_windows_attr(attr_text: &str) -> bool {
    let trimmed = attr_text.trim();
    let inner = trimmed
        .strip_prefix("#[")
        .and_then(|rest| rest.strip_suffix(']'))
        .map_or("", str::trim);
    let Some(pred) = inner
        .strip_prefix("cfg")
        .map(str::trim_start)
        .and_then(|rest| rest.strip_prefix('('))
        .and_then(|rest| rest.strip_suffix(')'))
        .map(str::trim)
    else {
        return false;
    };
    pred == "windows" || pred == r#"target_os = "windows""#
}

/// Extracts the string literal from a `#[path = "..."]` module attribute.
fn extract_mod_path_attr(attr_text: &str) -> Option<String> {
    let trimmed = attr_text.trim();
    let inner = trimmed
        .strip_prefix("#[")
        .and_then(|rest| rest.strip_suffix(']'))
        .map(str::trim)?;
    let rest = inner
        .strip_prefix("path")?
        .trim_start()
        .strip_prefix('=')?
        .trim();
    let lit = rest.strip_prefix('"')?.strip_suffix('"')?;
    (!lit.is_empty()).then(|| lit.to_owned())
}

/// Converts a `#[path = "unix/mod.rs"]` attribute value into a file-relative Rust module path
/// (`["self", "unix"]`, `["super", "other"]`).
fn mod_path_to_segments(rel_path: &str) -> Option<Vec<String>> {
    let trimmed = rel_path.trim().trim_start_matches("./");
    let no_rs = trimmed.strip_suffix(".rs").unwrap_or(trimmed);
    let mut segs: Vec<String> = Vec::new();
    let mut saw_super = false;
    for part in no_rs.split('/') {
        if part.is_empty() || part == "." {
            continue;
        }
        if part == ".." {
            saw_super = true;
            segs.push("super".to_owned());
        } else {
            segs.push(part.to_owned());
        }
    }
    if segs.last().is_some_and(|last| last == "mod") {
        drop(segs.pop());
    }
    if segs.is_empty() {
        return None;
    }
    if !saw_super {
        segs.insert(0, "self".to_owned());
    }
    Some(segs)
}

/// Returns `true` if `name` starts with an ASCII uppercase letter (Rust type/variant naming).
pub(crate) fn is_type_like(name: &str) -> bool {
    name.chars()
        .next()
        .is_some_and(|first| first.is_ascii_uppercase())
}

/// Returns `true` for non-primitive numeric type names (`u24`, `u48`, `i24`, `f16`, etc.):
/// a leading `u`, `i`, or `f` followed by ASCII digits, excluding Rust's built-in primitives.
pub(crate) fn is_custom_numeric_type(name: &str) -> bool {
    if is_primitive(name) {
        return false;
    }
    let mut chars = name.chars();
    matches!(chars.next(), Some('u' | 'i' | 'f'))
        && chars.clone().next().is_some()
        && chars.all(|ch| ch.is_ascii_digit())
}

/// Rust primitive types usable as path roots (`u8::from`, `str::from_utf8`).
pub(crate) fn is_primitive(name: &str) -> bool {
    matches!(
        name,
        "bool"
            | "pointer"
            | "char"
            | "str"
            | "u8"
            | "u16"
            | "u32"
            | "u64"
            | "u128"
            | "usize"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "i128"
            | "isize"
            | "f32"
            | "f64"
    )
}

impl FileCtx {
    /// Collects the context of the file rooted at `root`.
    pub(crate) fn collect(root: AstNode<'_>, src: &str) -> Self {
        let mut ctx = Self::default();
        let mut uses = Vec::new();
        let mut cursor = root.walk();
        ctx.scan(&mut cursor, src, &mut uses);
        collect_used_lowercase_types(root, src, &mut ctx.used_types);
        for entry in &uses {
            if entry.is_glob
                && entry.scope == UseScope::Module
                && entry.segments == ["super"]
                && let Some(module) = ctx.innermost_mod(entry.span)
            {
                ctx.super_glob_mods.push(module);
            }
        }
        for entry in uses {
            ctx.classify_use(entry);
        }
        ctx
    }

    /// Recursively records modules, types, functions, macros and `use` entries using a single
    /// reusable `TreeCursor`.
    fn scan(&mut self, cursor: &mut TreeCursor<'_>, src: &str, uses: &mut Vec<UseEntry>) {
        let ks = kinds();
        let mut pending_cfg_test = false;
        let mut pending_cfg_windows = false;
        let mut pending_mod_path: Option<String> = None;
        let mut pending_derives = Vec::new();
        for_each_named_child_cursor(cursor, |child_cursor| {
            let child = AstNode::new(child_cursor.node());
            let kind = child.kind_id();
            if kind == ks.attribute_item {
                let text = child.text(src);
                pending_cfg_test |= is_cfg_test_attr(text);
                pending_cfg_windows |= is_cfg_windows_attr(text);
                if let Some(path) = extract_mod_path_attr(text) {
                    pending_mod_path = Some(path);
                }
                extract_derive_paths(text, &mut pending_derives);
                return;
            }
            let is_cfg_test = mem::take(&mut pending_cfg_test);
            let is_cfg_windows = mem::take(&mut pending_cfg_windows);
            let mod_path = mem::take(&mut pending_mod_path);
            let derives = mem::take(&mut pending_derives);
            self.scan_child(
                child_cursor,
                child,
                is_cfg_test,
                is_cfg_windows,
                mod_path,
                &derives,
                src,
                uses,
            );
        });
    }

    /// Dispatches one top-level or nested CST child encountered during [`Self::scan`].
    #[expect(
        clippy::too_many_arguments,
        reason = "processes per-item pending attributes without duplicating scan state"
    )]
    fn scan_child(
        &mut self,
        child_cursor: &mut TreeCursor<'_>,
        child: AstNode<'_>,
        is_cfg_test: bool,
        is_cfg_windows: bool,
        mod_path: Option<String>,
        derives: &[String],
        src: &str,
        uses: &mut Vec<UseEntry>,
    ) {
        let ks = kinds();
        let fs = field_ids();
        let kind = child.kind_id();
        let at_mod_scope = self.in_body_depth == 0;
        let use_scope = if at_mod_scope {
            UseScope::Module
        } else {
            UseScope::Body
        };
        if kind == ks.use_declaration || kind == ks.extern_crate_declaration {
            self.scan_use_or_extern(child, is_cfg_test, use_scope, src, uses);
        } else if kind == ks.mod_item && at_mod_scope {
            let name = child
                .child_by_field_id(fs.name)
                .map(|name_node| name_node.text(src).to_owned());
            self.scan_mod(
                child,
                name,
                is_cfg_test,
                is_cfg_windows,
                mod_path,
                src,
                uses,
            );
        } else if kind == ks.function_item {
            if at_mod_scope && let Some(name_node) = child.child_by_field_id(fs.name) {
                let fn_name = name_node.text(src).to_owned();
                self.record_fn_return_shape(None, &fn_name, child, src);
                let _: bool = self.local_fns.insert(fn_name);
            }
            // `use` items (for span-scoped `Import`s) may appear inside bodies.
            if let Some(body) = child.child_by_field_id(fs.body) {
                self.in_body_depth = self.in_body_depth.saturating_add(1);
                let mut body_cursor = body.walk();
                self.scan(&mut body_cursor, src, uses);
                self.in_body_depth = self.in_body_depth.saturating_sub(1);
            }
        } else if kind == ks.block {
            self.in_body_depth = self.in_body_depth.saturating_add(1);
            self.scan(child_cursor, src, uses);
            self.in_body_depth = self.in_body_depth.saturating_sub(1);
        } else if kind == ks.expression_statement || kind == ks.declaration_list {
            self.scan(child_cursor, src, uses);
        } else if at_mod_scope {
            self.scan_mod_scope_decl(child, derives, src, uses);
        } else {
            // Body-local type/trait/impl/macro declarations are scoped in Lowerer/BodyWalker.
        }
    }

    /// Collects `use` and `extern crate` entries during [`Self::scan`].
    fn scan_use_or_extern(
        &self,
        child: AstNode<'_>,
        is_cfg_test: bool,
        use_scope: UseScope,
        src: &str,
        uses: &mut Vec<UseEntry>,
    ) {
        let ks = kinds();
        let fs = field_ids();
        if child.kind_id() == ks.use_declaration {
            if let Some(arg) = child.child_by_field_id(fs.argument) {
                let first = uses.len();
                collect_use_tree(arg, src, &[], uses);
                let is_pub = has_vis_modifier(child) && !is_cfg_test;
                for entry in uses.get_mut(first..).into_iter().flatten() {
                    entry.is_pub = is_pub;
                    entry.in_pub_inline_mod = self.in_pub_inline_mod;
                    entry.scope = use_scope;
                }
            }
            return;
        }
        // `pub extern crate helper_searcher as searcher;` binds the crate like a `use`.
        let name = child
            .child_by_field_id(fs.name)
            .map(|name_node| name_node.text(src).to_owned());
        if let Some(krate) = name.filter(|krate| krate != "self") {
            let local = child
                .child_by_field_id(fs.alias)
                .map_or_else(|| krate.clone(), |alias| alias.text(src).to_owned());
            let is_pub = has_vis_modifier(child);
            uses.push(UseEntry {
                segments: vec![krate],
                local,
                is_glob: false,
                inline_depth: 0,
                is_pub,
                in_pub_inline_mod: self.in_pub_inline_mod,
                scope: use_scope,
                span: child.span(),
            });
        }
    }

    /// Records module/file-level type, trait, impl, and macro declarations during [`Self::scan`].
    fn scan_mod_scope_decl(
        &mut self,
        child: AstNode<'_>,
        derives: &[String],
        src: &str,
        uses: &mut Vec<UseEntry>,
    ) {
        let ks = kinds();
        let fs = field_ids();
        let kind = child.kind_id();
        if kind == ks.struct_item
            || kind == ks.enum_item
            || kind == ks.union_item
            || kind == ks.type_item
            || kind == ks.trait_item
        {
            if let Some(name_node) = child.child_by_field_id(fs.name) {
                let type_name = name_node.text(src).to_owned();
                if (kind == ks.struct_item || kind == ks.enum_item || kind == ks.union_item)
                    && !derives.is_empty()
                {
                    self.record_derived_std_traits(&type_name, derives);
                }
                if kind == ks.trait_item {
                    self.scan_trait_methods(child, &type_name, src);
                }
                let _: bool = self.local_types.insert(type_name);
            }
            if kind == ks.trait_item {
                self.scan_method_bodies(child, src, uses);
            }
        } else if kind == ks.macro_definition {
            self.scan_macro_def(child, src);
        } else if kind == ks.macro_invocation {
            for (_, name) in macro_declared_types(child, src) {
                let _: bool = self.local_types.insert(name);
            }
        } else if kind == ks.impl_item {
            self.scan_impl(child, src);
            self.scan_method_bodies(child, src, uses);
        } else if kind == ks.foreign_mod_item {
            self.scan_foreign_mod(child, src);
        } else if child.is_error()
            && let Some((name, _)) = parse_trait_alias(child.text(src))
        {
            let _: bool = self.local_types.insert(name);
        } else {
            // Other module items do not declare local types or methods.
        }
    }

    /// Records `extern "C"` function declarations and `#[link_name = "..."]` overrides.
    fn scan_foreign_mod(&mut self, node: AstNode<'_>, src: &str) {
        if !is_c_abi_foreign_mod(node, src) {
            return;
        }
        let ks = kinds();
        let fs = field_ids();
        let Some(body) = node.child_by_field_id(fs.body) else {
            return;
        };
        let mod_span = self.scan_mod_stack.last().copied();
        let mut pending_link_name: Option<String> = None;
        for child in body.named_children() {
            let kind = child.kind_id();
            if kind == ks.attribute_item {
                if let Some(link) = extract_attr_string_value(child.text(src), "link_name") {
                    pending_link_name = Some(link);
                }
                continue;
            }
            if kind == ks.line_comment || kind == ks.block_comment {
                continue;
            }
            let link_name = pending_link_name.take();
            if kind == ks.function_signature_item
                && let Some(name_node) = child.child_by_field_id(fs.name)
            {
                let rust_name = name_node.text(src).to_owned();
                let c_sym = link_name.unwrap_or_else(|| rust_name.clone());
                self.extern_c_fns.push((mod_span, rust_name, c_sym));
            }
        }
    }

    /// Records a `macro_rules!` name and any closure-dispatch rule (`($e:expr, |$x:ident| $b:expr)`).
    fn scan_macro_def(&mut self, child: AstNode<'_>, src: &str) {
        if let Some(name_node) = child.child_by_field_id(field_ids().name) {
            let macro_name = name_node.text(src).to_owned();
            for rule_node in child.named_children() {
                if let Some(rule) = parse_closure_macro_rule(rule_node.text(src)) {
                    drop(self.closure_macros.insert(macro_name.clone(), rule));
                    break;
                }
            }
            let _: bool = self.local_macros.insert(macro_name);
        }
    }

    /// Scans one `mod_item` (inline or out-of-line), tracking inline module depth and visibility.
    #[expect(
        clippy::too_many_arguments,
        reason = "carries per-item cfg/path attributes alongside scan state"
    )]
    fn scan_mod(
        &mut self,
        child: AstNode<'_>,
        name: Option<String>,
        is_cfg_test: bool,
        is_cfg_windows: bool,
        mod_path: Option<String>,
        src: &str,
        uses: &mut Vec<UseEntry>,
    ) {
        let body_node = child.child_by_field_id(field_ids().body);
        if let Some(mod_name) = name.clone() {
            self.mod_tree.push((
                self.scan_mod_stack.last().copied(),
                mod_name.clone(),
                body_node.map(|_| child.span()),
            ));
            // XL3-2: a top-level inline module that includes generated code
            // (`pub mod pb { tonic::include_proto!("x.v1"); }`) holds names this file
            // does not declare.
            if self.scan_mod_stack.is_empty()
                && body_node.is_some_and(|body| {
                    let text = body.text(src);
                    text.contains("include_proto!") || text.contains("include!")
                })
            {
                let _: bool = self.generated_mods.insert(mod_name.clone());
            }
            let _: bool = self.local_mods.insert(mod_name);
        }
        if let Some(body) = body_node {
            self.inline_mods.push(child.span());
            self.scan_mod_stack.push(child.span());
            let prev_pub = self.in_pub_inline_mod;
            let mod_is_pub = has_vis_modifier(child) && !is_cfg_test;
            self.in_pub_inline_mod = if self.inline_mod_depth == 0 {
                mod_is_pub
            } else {
                prev_pub && mod_is_pub
            };
            self.inline_mod_depth = self.inline_mod_depth.saturating_add(1);
            let first = uses.len();
            let mut body_cursor = body.walk();
            self.scan(&mut body_cursor, src, uses);
            for entry in uses.get_mut(first..).into_iter().flatten() {
                entry.inline_depth = entry.inline_depth.saturating_add(1);
            }
            self.inline_mod_depth = self.inline_mod_depth.saturating_sub(1);
            self.in_pub_inline_mod = prev_pub;
            let _: Option<Span> = self.scan_mod_stack.pop();
        } else {
            self.has_child_mod_files = true;
            if self.inline_mod_depth == 0
                && let Some(mod_name) = name
            {
                let _: bool = self.file_mods.insert(mod_name.clone());
                if let Some(rel_path) = mod_path
                    && !is_cfg_test
                    && !is_cfg_windows
                    && let Some(segs) = mod_path_to_segments(&rel_path)
                {
                    let _: &mut Vec<String> = self.internal.entry(mod_name).or_insert(segs);
                }
            }
        }
    }

    /// Records standard derivable traits (`Clone`, `Hash`, `PartialOrd`, `Ord`, `PartialEq`,
    /// `Eq`, `Debug`, `Default`) attached to `type_name` via `#[derive(...)]`.
    fn record_derived_std_traits(&mut self, type_name: &str, derives: &[String]) {
        for derive_path in derives {
            let last = derive_path.rsplit("::").next().unwrap_or(derive_path);
            if matches!(
                last,
                "Clone" | "Hash" | "PartialOrd" | "Ord" | "PartialEq" | "Eq" | "Debug" | "Default"
            ) {
                let _: bool = self
                    .derived_std_traits
                    .entry(type_name.to_owned())
                    .or_default()
                    .insert(last.to_owned());
            }
        }
    }

    /// Scans trait method signatures and default methods to record `-> Self` return shapes.
    fn scan_trait_methods(&mut self, node: AstNode<'_>, trait_name: &str, src: &str) {
        let Some(list) = node.child_by_field_id(field_ids().body) else {
            return;
        };
        let ks = kinds();
        let fs = field_ids();
        for_each_named_child(list, |item| {
            let item_kind = item.kind_id();
            if (item_kind == ks.function_item || item_kind == ks.function_signature_item)
                && let Some(name_node) = item.child_by_field_id(fs.name)
            {
                let fn_name = name_node.text(src).to_owned();
                self.record_fn_return_shape(Some(trait_name.to_owned()), &fn_name, item, src);
            }
        });
    }

    /// Scans the bodies of the methods of an `impl` or `trait` block (`use` inside a method).
    fn scan_method_bodies(&mut self, node: AstNode<'_>, src: &str, uses: &mut Vec<UseEntry>) {
        let Some(list) = node.child_by_field_id(field_ids().body) else {
            return;
        };
        let fn_kind = kinds().function_item;
        let body_field = field_ids().body;
        for_each_named_child(list, |item| {
            if item.kind_id() == fn_kind
                && let Some(body) = item.child_by_field_id(body_field)
            {
                self.in_body_depth = self.in_body_depth.saturating_add(1);
                let mut body_cursor = body.walk();
                self.scan(&mut body_cursor, src, uses);
                self.in_body_depth = self.in_body_depth.saturating_sub(1);
            }
        });
    }

    /// Records the method names and implemented traits of one `impl` block under its normalized owner.
    fn scan_impl(&mut self, node: AstNode<'_>, src: &str) {
        let Some(info) = impl_owner(node, src) else {
            return;
        };
        let owner = info.owner;
        let mut is_deref_impl = false;
        if info.blanket_param.is_none()
            && let Some(trait_node) = node.child_by_field_id(field_ids().trait_kw)
            && let Some(trait_name) = path_segments(trait_node, src).last().cloned()
            && !trait_name.is_empty()
        {
            is_deref_impl = trait_name == "Deref";
            let traits = self.impl_traits_by_owner.entry(owner.clone()).or_default();
            if !traits.contains(&trait_name) {
                traits.push(trait_name);
            }
        }
        let Some(body) = node.child_by_field_id(field_ids().body) else {
            return;
        };
        let impl_params = if is_deref_impl {
            type_param_names(node, src)
        } else {
            Vec::new()
        };
        let ks = kinds();
        let mut method_names = Vec::new();
        for_each_named_child(body, |item| {
            let item_kind = item.kind_id();
            if item_kind == ks.function_item
                && let Some(name_node) = item.child_by_field_id(field_ids().name)
            {
                let fn_name = name_node.text(src).to_owned();
                self.record_fn_return_shape(Some(owner.clone()), &fn_name, item, src);
                method_names.push(fn_name);
            } else if is_deref_impl
                && item_kind == ks.type_item
                && item
                    .child_by_field_id(field_ids().name)
                    .is_some_and(|n| n.text(src) == "Target")
                && let Some(ty_node) = item.child_by_field_id(field_ids().type_kw)
                && let Some(target) = deref_target_shape(ty_node, &impl_params, src)
            {
                drop(self.deref_targets.insert(owner.clone(), target));
            } else {
                // Other impl items do not define methods or `Deref::Target`.
            }
        });
        let methods = self.owner_methods.entry(owner).or_default();
        methods.extend(method_names);
    }

    /// Records whether a function/method returns a raw pointer or a `Param::Assoc` type
    /// (after peeling `Pin`/`&`/`Box`), enabling order-independent resolution in the same file.
    fn record_fn_return_shape(
        &mut self,
        owner: Option<String>,
        fn_name: &str,
        item: AstNode<'_>,
        src: &str,
    ) {
        let Some(ret_node) = item.child_by_field_id(field_ids().return_type) else {
            return;
        };
        let ks = kinds();
        if ret_node.kind_id() == ks.pointer_type {
            let _: bool = self.pointer_fns.insert((owner, fn_name.to_owned()));
            return;
        }
        let peeled = peel_transparent_ret_type(ret_node, src);
        let peeled_kind = peeled.kind_id();
        if (peeled_kind == ks.type_identifier || peeled_kind == ks.identifier)
            && peeled.text(src) == "Self"
            && let Some(owner_name) = owner.as_ref()
        {
            let _: bool = self
                .self_return_methods
                .entry(owner_name.clone())
                .or_default()
                .insert(fn_name.to_owned());
        }
        if peeled_kind == ks.generic_type
            && let Some(base) = peeled
                .child_by_field_id(field_ids().type_kw)
                .and_then(|ty| path_segments(ty, src).last().cloned())
            && matches!(
                base.as_str(),
                "RefCell"
                    | "Cell"
                    | "UnsafeCell"
                    | "Mutex"
                    | "RwLock"
                    | "OnceLock"
                    | "OnceCell"
                    | "LazyLock"
            )
        {
            drop(
                self.cell_return_fns
                    .insert((owner, fn_name.to_owned()), base),
            );
            return;
        }
        if peeled_kind == ks.scoped_type_identifier {
            let segs = path_segments(peeled, src);
            if let [param, assoc] = segs.as_slice()
                && is_type_like(param)
                && is_type_like(assoc)
            {
                drop(
                    self.assoc_return_fns
                        .insert((owner, fn_name.to_owned()), (param.clone(), assoc.clone())),
                );
            }
        }
    }

    /// Sorts one body-scoped `use` entry into span-scoped `internal_uses`/`external_uses` without
    /// mutating module/file-level lookup tables.
    fn classify_body_use(&mut self, entry: UseEntry, internal: bool) {
        if !internal {
            self.external_uses.push(entry);
            return;
        }
        let file_relative = self.file_relative(&entry);
        let is_pub = entry.is_pub && (entry.inline_depth == 0 || entry.in_pub_inline_mod);
        if entry.is_glob
            && let Some(segments) = file_relative
        {
            let of_type = segments.last().is_some_and(|last| is_type_like(last));
            if is_pub || !of_type {
                self.internal_globs.push(UseEntry {
                    segments,
                    is_pub,
                    ..entry
                });
            }
        } else if !entry.is_glob
            && let Some(segments) = file_relative
        {
            self.internal_uses.push(UseEntry {
                segments,
                is_pub,
                ..entry
            });
        } else {
            // Unmappable body-local glob import stays local to BodyWalker.
        }
    }

    /// Sorts one `use` entry into the internal or external map.
    fn classify_use(&mut self, entry: UseEntry) {
        let Some(first) = entry.segments.first() else {
            return;
        };
        let internal = matches!(first.as_str(), "crate" | "self" | "super")
            || self.local_mods.contains(first)
            || self.local_types.contains(first)
            || self.internal.contains_key(first);
        if entry.scope == UseScope::Body {
            self.classify_body_use(entry, internal);
            return;
        }
        if internal {
            self.has_internal_glob |= entry.is_glob;
            // Inside an inline `mod`, the core scopes the import to that module; its path is
            // spelled relative to the file module, or the import is dropped.
            let file_relative = self.file_relative(&entry);
            // A `pub use` at file level or inside a `pub mod m { pub use ..; }` re-exports.
            let is_pub = entry.is_pub && (entry.inline_depth == 0 || entry.in_pub_inline_mod);
            if entry.is_glob
                && let Some(segments) = file_relative.clone()
            {
                // A private glob of a type's variants (`use self::Needed::*`) names no module.
                let of_type = segments.last().is_some_and(|last| is_type_like(last));
                if is_pub || !of_type {
                    self.internal_globs.push(UseEntry {
                        segments,
                        is_pub,
                        ..entry.clone()
                    });
                }
            }
            if !entry.is_glob {
                let expanded = self.expand_internal(&entry.segments);
                if let Some(segments) = file_relative.clone() {
                    self.internal_uses.push(UseEntry {
                        segments,
                        local: entry.local.clone(),
                        is_glob: false,
                        inline_depth: entry.inline_depth,
                        is_pub,
                        in_pub_inline_mod: entry.in_pub_inline_mod,
                        scope: UseScope::Module,
                        span: entry.span,
                    });
                }
                match self.innermost_mod(entry.span) {
                    Some(module) => {
                        if let Some(segments) = file_relative.as_ref()
                            && let Some((real, parents)) = segments.split_last()
                            && *real != entry.local
                            && parents.len() > 1
                        {
                            self.inline_renamed.push((
                                module,
                                entry.local.clone(),
                                segments.join("__"),
                                segments.clone(),
                                entry.span,
                            ));
                        }
                        self.inline_internal.push((
                            module,
                            entry.local,
                            file_relative.unwrap_or(expanded),
                        ));
                    }
                    // Keep the first binding when mutually-exclusive `#[cfg]` `use` items share
                    // a local name (`#[cfg(feature = "std")] use with_std::f;` before `not(std)`).
                    None => {
                        let _: &mut Vec<String> =
                            self.internal.entry(entry.local).or_insert(expanded);
                    }
                }
            }
        } else {
            if !entry.is_glob {
                drop(
                    self.external
                        .insert(entry.local.clone(), entry.segments.clone()),
                );
            }
            self.external_uses.push(entry);
        }
    }

    /// The path of a crate-internal `use` spelled relative to the file module: expanded at
    /// file level, kept when rooted at `crate`, and with `super` read as the file module
    /// directly inside a top-level inline `mod`. `None` for any other `self`/`super` path
    /// of an inline `mod`, which the file layout does not show.
    fn file_relative(&self, entry: &UseEntry) -> Option<Vec<String>> {
        if entry.inline_depth == 0 {
            return Some(self.expand_internal(&entry.segments));
        }
        self.normalize_path(self.innermost_mod(entry.span), &entry.segments)
    }

    /// The item spans of the inline `mod`s enclosing `scope` (itself last), outermost first.
    fn mod_chain(&self, scope: Option<Span>) -> Vec<Span> {
        let Some(inner) = scope else {
            return Vec::new();
        };
        let mut chain: Vec<Span> = self
            .inline_mods
            .iter()
            .filter(|module| {
                module.start_byte <= inner.start_byte && inner.end_byte <= module.end_byte
            })
            .copied()
            .collect();
        chain.sort_by_key(|module| module.start_byte);
        chain
    }

    /// The name of the inline `mod` whose item span is `module`.
    fn mod_name(&self, module: Span) -> Option<&str> {
        self.mod_tree
            .iter()
            .find(|(_, _, own)| *own == Some(module))
            .map(|(_, name, _)| name.as_str())
    }

    /// Whether the module `scope` (`None`: the file's own) declares a `mod <name>`, inline
    /// or in its own file.
    fn declares_mod(&self, scope: Option<Span>, name: &str) -> bool {
        self.mod_tree
            .iter()
            .any(|(parent, child, _)| *parent == scope && child == name)
    }

    /// The path `segments`, written in the module `scope` (the item span of an inline `mod`,
    /// `None` for the file's own module), spelled relative to the file's module: rooted at
    /// `crate`, at `self` (the file's module, then the inline `mod`s on the way down) or at
    /// one `super` per module above the file's. Rust reads a path's first segment as
    /// `crate`/`self`/`super`, as a name the module imports, or as a module it declares, and
    /// an inline `mod` that has `use super::*;` also sees its parent's names. `None` for a
    /// path whose first segment is none of those (another crate, or a name the file layout
    /// does not show).
    pub(crate) fn normalize_path(
        &self,
        scope: Option<Span>,
        segments: &[String],
    ) -> Option<Vec<String>> {
        let (first, tail) = segments.split_first()?;
        if first == "crate" {
            return Some(segments.to_vec());
        }
        let chain = self.mod_chain(scope);
        if matches!(first.as_str(), "self" | "super") {
            let mut depth = chain.len();
            let mut above_file = 0_usize;
            let mut rest = segments;
            while let Some((lead, after)) = rest.split_first() {
                match lead.as_str() {
                    "self" => {}
                    "super" if depth > 0 => depth = depth.saturating_sub(1),
                    "super" => above_file = above_file.saturating_add(1),
                    _ => break,
                }
                rest = after;
            }
            let mut out: Vec<String> = if above_file == 0 {
                vec!["self".to_owned()]
            } else {
                vec!["super".to_owned(); above_file]
            };
            for module in chain.iter().take(depth) {
                out.push(self.mod_name(*module)?.to_owned());
            }
            out.extend(rest.iter().cloned());
            return Some(out);
        }
        // A name the scope imports or a module it declares, looking outwards through
        // `use super::*;`.
        let mut depth = chain.len();
        loop {
            let module = depth.checked_sub(1).and_then(|idx| chain.get(idx)).copied();
            let imported = module.map_or_else(
                || self.internal.get(first),
                |span| {
                    self.inline_internal
                        .iter()
                        .rev()
                        .find(|(owner, name, _)| *owner == span && name == first)
                        .map(|(_, _, path)| path)
                },
            );
            if let Some(prefix) = imported {
                let mut out = prefix.clone();
                out.extend(tail.iter().cloned());
                if !out
                    .first()
                    .is_some_and(|root| matches!(root.as_str(), "crate" | "self" | "super"))
                {
                    // A file-level import through a module the file declares (`simd::x`).
                    if !self.declares_mod(None, out.first()?) {
                        return None;
                    }
                    out.insert(0, "self".to_owned());
                }
                return Some(out);
            }
            if self.declares_mod(module, first) {
                let mut out = vec!["self".to_owned()];
                for outer in chain.iter().take(depth) {
                    out.push(self.mod_name(*outer)?.to_owned());
                }
                out.extend(segments.iter().cloned());
                return Some(out);
            }
            let sees_parent = module.is_some_and(|span| self.super_glob_mods.contains(&span));
            if !sees_parent {
                return None;
            }
            depth = depth.saturating_sub(1);
        }
    }

    /// The item span of the innermost inline `mod` holding `span`.
    fn innermost_mod(&self, span: Span) -> Option<Span> {
        self.inline_mods
            .iter()
            .filter(|module| {
                module.start_byte <= span.start_byte && span.end_byte <= module.end_byte
            })
            .min_by_key(|module| module.end_byte.saturating_sub(module.start_byte))
            .copied()
    }

    /// The full path a crate-internal import binds `local` to where it is lowered: inside
    /// an inline `mod`, that module's own import, else (a `use super::*` brings them in) the
    /// file's; at file level only the file's.
    pub(crate) fn alias(&self, local: &str) -> Option<&Vec<String>> {
        self.current_mod
            .and_then(|module| {
                self.inline_internal
                    .iter()
                    .rev()
                    .find(|(scope, name, _)| *scope == module && name == local)
                    .map(|(_, _, segments)| segments)
            })
            .or_else(|| self.internal.get(local))
    }

    /// The `::`-free path spelling (`crate__x__Thing`) of a renamed import of the inline
    /// `mod` being lowered, bound by an [`Import`] from [`Self::internal_imports`].
    fn inline_renamed_spelling(&self, local: &str) -> Option<&str> {
        let module = self.current_mod?;
        self.inline_renamed
            .iter()
            .rev()
            .find(|(scope, name, ..)| *scope == module && name == local)
            .map(|(_, _, spelling, ..)| spelling.as_str())
    }

    /// Returns `true` when `local` names a crate-internal import where it is lowered.
    pub(crate) fn is_internal_alias(&self, local: &str) -> bool {
        self.alias(local).is_some()
    }

    /// Expands a path whose first segment is an internal alias into its full path.
    pub(crate) fn expand_internal(&self, segments: &[String]) -> Vec<String> {
        let Some((first, rest)) = segments.split_first() else {
            return Vec::new();
        };
        self.alias(first).map_or_else(
            || segments.to_vec(),
            |prefix| {
                let mut full = prefix.clone();
                full.extend(rest.iter().cloned());
                full
            },
        )
    }

    /// Returns the [`Import`]s to emit for the external `use` entries.
    pub(crate) fn imports(&self) -> Vec<Import> {
        let mut out = Vec::new();
        for entry in &self.external_uses {
            let path = entry.segments.join("::");
            let is_private =
                !(entry.is_pub && (entry.inline_depth == 0 || entry.in_pub_inline_mod));
            if entry.is_glob {
                out.push(Import::new(path, None, None, true, entry.span).with_private(is_private));
                continue;
            }
            let Some((symbol, parents)) = entry.segments.split_last() else {
                continue;
            };
            if parents.is_empty() {
                let alias = (entry.local != *symbol).then(|| entry.local.clone());
                out.push(
                    Import::new(path, None, alias, false, entry.span).with_private(is_private),
                );
            } else {
                // `use core::slice;` / `use std::str;` imports the std module, never a type
                // shadowing the primitive `[T]` / `str` types in the type namespace; scoped
                // calls (`slice::from_raw_parts`) already expand via `self.external`.
                if entry.local == *symbol
                    && matches!(symbol.as_str(), "slice" | "str")
                    && matches!(parents, [root] if matches!(root.as_str(), "core" | "std" | "alloc"))
                {
                    continue;
                }
                let alias = (entry.local != *symbol).then(|| entry.local.clone());
                out.push(
                    Import::new(
                        parents.join("::"),
                        Some(symbol.clone()),
                        alias,
                        false,
                        entry.span,
                    )
                    .with_private(is_private),
                );
            }
        }
        out
    }

    /// Returns [`Import`]s for the crate-internal `use` entries that bring an item into
    /// scope (`use crate::util::helper;`, `use crate::x::{A, b::C as D};`), keeping the
    /// alias. The path is a module path starting with `crate`, `self` or `super` (a path
    /// through a module declared in this file is spelled `self::m::..`), which
    /// [`internal_import_candidates`] maps to the module's files.
    pub(crate) fn internal_imports(&self) -> Vec<Import> {
        let mut out = Vec::new();
        for entry in &self.internal_uses {
            let Some((symbol, parents)) = entry.segments.split_last() else {
                continue;
            };
            let Some(first) = parents.first() else {
                continue;
            };
            // A path through an inline `mod` of the file (`pub use inner::deep;`,
            // `pub use hidden::Orig as Renamed;`): what it names is reached under the new
            // name from other files, and under a new name in this one.
            let through_inline_mod = entry.inline_depth == 0
                && !self.file_mods.contains(first)
                && self.mod_tree.iter().any(|(parent, name, own)| {
                    matches!((parent, own), (None, Some(_))) && name == first
                })
                && (entry.is_pub || *symbol != entry.local || self.generated_mods.contains(first));
            if matches!(symbol.as_str(), "self" | "super" | "crate")
                || (self.local_mods.contains(symbol)
                    && !parents.iter().any(|parent_seg| parent_seg == symbol)
                    && !through_inline_mod)
            {
                continue;
            }
            let path = if matches!(first.as_str(), "crate" | "self" | "super") {
                parents.join("::")
            } else if self.file_mods.contains(first) || through_inline_mod {
                format!("self::{}", parents.join("::"))
            } else {
                continue;
            };
            let alias = (*symbol != entry.local).then(|| entry.local.clone());
            // A constant's element (`for flag in FLAGS.iter()`) is bound as `FLAGS#elem`
            // in its module, so the element is imported along with the constant.
            if is_constant_name(symbol) {
                out.push(
                    Import::new(
                        path.clone(),
                        Some(format!("{symbol}{ELEM}")),
                        alias.as_ref().map(|local| format!("{local}{ELEM}")),
                        false,
                        entry.span,
                    )
                    .with_private(!entry.is_pub),
                );
            }
            out.push(
                Import::new(path, Some(symbol.clone()), alias, false, entry.span)
                    .with_private(!entry.is_pub),
            );
        }
        for (_, _, spelling, segments, span) in &self.inline_renamed {
            if let Some((real, parents)) = segments.split_last() {
                out.push(
                    Import::new(
                        parents.join("::"),
                        Some(real.clone()),
                        Some(spelling.clone()),
                        false,
                        *span,
                    )
                    .with_private(true),
                );
            }
        }
        // `pub use self::h1::*`: every public item of `h1` is reachable through this module;
        // `use crate::traits::*`: every public item of `traits` is in scope in this one.
        for entry in &self.internal_globs {
            let Some(first) = entry.segments.first() else {
                continue;
            };
            let path = if matches!(first.as_str(), "crate" | "self" | "super") {
                entry.segments.join("::")
            } else if self.file_mods.contains(first) {
                format!("self::{}", entry.segments.join("::"))
            } else {
                continue;
            };
            out.push(Import::new(path, None, None, true, entry.span).with_private(!entry.is_pub));
        }
        out
    }

    /// Returns the module path (`super`, `crate::bytes`, `self::util`) that a call path's
    /// parent segments name, when it is a crate-internal module the core can map to a
    /// file: rooted at `crate`/`self`/`super` (after expanding `use` aliases) or at a child
    /// module file of this one. `None` for the current module itself, for paths through
    /// types, and inside inline `mod` bodies (whose `self`/`super` the file layout does not
    /// show) unless rooted at `crate`.
    pub(crate) fn module_path_spec(
        &self,
        parents: &[String],
        in_inline_mod: bool,
    ) -> Option<String> {
        if in_inline_mod && let Some(module) = self.current_mod {
            // Inside an inline `mod` the path is read against the file's module tree.
            let full = self.normalize_path(Some(module), parents)?;
            if full.iter().any(|seg| is_type_like(seg)) {
                return None;
            }
            return Some(full.join("::"));
        }
        let full = self.expand_internal(parents);
        let first = full.first()?;
        if full.iter().any(|seg| is_type_like(seg)) || full == ["self"] {
            return None;
        }
        if in_inline_mod && first != "crate" {
            return None;
        }
        if matches!(first.as_str(), "crate" | "self" | "super") {
            return Some(full.join("::"));
        }
        (self.file_mods.contains(first) || (!in_inline_mod && self.declares_mod(None, first)))
            .then(|| format!("self::{}", full.join("::")))
    }

    /// Returns `true` when `name` names a type in this file: uppercase-initial, declared as a
    /// local type, used in type position, or a custom numeric type name like `u24`.
    pub(crate) fn is_type_name(&self, name: &str) -> bool {
        is_type_like(name)
            || self.local_types.contains(name)
            || self.used_types.contains(name)
            || is_custom_numeric_type(name)
    }

    /// Returns the last type-like (or known lowercase type) segment of `segments`.
    fn last_type_name(&self, segments: &[String]) -> Option<String> {
        segments
            .iter()
            .rev()
            .find(|segment| self.is_type_name(segment))
            .cloned()
    }

    /// Classifies a path given as segments (without the final callee segment).
    pub(crate) fn resolve_path(&self, segments: &[String]) -> PathRoot {
        let Some(first) = segments.first() else {
            return PathRoot::Unknown;
        };
        if first == "Self" {
            return PathRoot::SelfType;
        }
        if let Some(spelling) = self.inline_renamed_spelling(first)
            && segments.len() == 1
            && spelling.rsplit("__").next().is_some_and(is_type_like)
        {
            return PathRoot::Internal(Some(spelling.to_owned()));
        }
        if let Some(prefix) = self.alias(first) {
            // `BError::new` with `use b::Error as BError`: the type is spelled by its local
            // name, which the core resolves through the import to `b::Error`; the declared
            // name alone would bind to any other `Error` in scope.
            if prefix.last().is_some_and(|real| real != first)
                && is_type_like(first)
                && !segments.iter().skip(1).any(|seg| self.is_type_name(seg))
            {
                return PathRoot::Internal(Some(first.clone()));
            }
            let mut full = prefix.clone();
            full.extend(segments.iter().skip(1).cloned());
            return PathRoot::Internal(self.last_type_name(&full));
        }
        if matches!(first.as_str(), "crate" | "self" | "super") || self.local_mods.contains(first) {
            return PathRoot::Internal(self.last_type_name(segments));
        }
        if self.external.contains_key(first) {
            return PathRoot::External(first.clone());
        }
        if self.is_type_name(first) {
            // A local type, a prelude type (`String`, `Vec`) or a type from another file
            // of the crate reached through a glob import: the core resolves it by name.
            return PathRoot::Internal(Some(first.clone()));
        }
        if first.starts_with(|ch: char| ch.is_ascii_lowercase() || ch == '_') {
            // An extern-prelude crate root (`syn::parse2`, `std::mem::take`) or a primitive.
            return PathRoot::External(first.clone());
        }
        PathRoot::Unknown
    }

    /// Expands an external path whose first segment is a `use` binding into its full path
    /// (`hir::visit` with `use uhdiff_hir::hir` -> `uhdiff_hir::hir::visit`).
    pub(crate) fn expand_external(&self, segments: &[String]) -> Vec<String> {
        let Some((first, rest)) = segments.split_first() else {
            return Vec::new();
        };
        let mut full = self
            .external
            .get(first)
            .cloned()
            .unwrap_or_else(|| vec![first.clone()]);
        full.extend(rest.iter().cloned());
        full
    }

    /// Returns the real name a locally imported crate-internal item was declared with, when
    /// the import keeps that name. A renamed import (`use b::Error as BError`) returns `None`:
    /// the local name stays the spelling, so the core resolves it through the import's alias
    /// to the item it names (`b::Error`) rather than to any other item called `Error`.
    pub(crate) fn internal_real_name(&self, local: &str) -> Option<&str> {
        if let Some(spelling) = self.inline_renamed_spelling(local) {
            return Some(spelling);
        }
        self.alias(local)
            .and_then(|segments| segments.last())
            .map(String::as_str)
            .filter(|real| *real == local)
    }

    /// Returns the real (declared) name of an externally imported item.
    pub(crate) fn external_real_name(&self, local: &str) -> Option<&str> {
        self.external
            .get(local)
            .and_then(|segments| segments.last())
            .map(String::as_str)
    }

    /// Returns the C-ABI symbol name for an `extern "C"` declaration visible in the current
    /// module scope (or imported from a same-file inline `mod`).
    pub(crate) fn extern_c_symbol(&self, rust_name: &str) -> Option<&str> {
        if let Some((_, _, c_sym)) = self
            .extern_c_fns
            .iter()
            .rev()
            .find(|(scope, name, _)| *scope == self.current_mod && name == rust_name)
        {
            return Some(c_sym.as_str());
        }
        if let Some(alias_path) = self.alias(rust_name)
            && let [root, rest @ ..] = alias_path.as_slice()
            && root == "self"
            && let Some((target_name, mod_segs)) = rest.split_last()
            && !mod_segs.is_empty()
        {
            return self.extern_c_symbol_in_mod_path(mod_segs, target_name);
        }
        None
    }

    /// Returns the C-ABI symbol name for `rust_name` declared inside inline module `mod_segs`
    /// (relative to `self.current_mod` or the file root).
    pub(crate) fn extern_c_symbol_in_mod_path(
        &self,
        mod_segs: &[String],
        rust_name: &str,
    ) -> Option<&str> {
        let trimmed = match mod_segs.first().map(String::as_str) {
            Some("crate" | "self") => mod_segs.get(1..).unwrap_or(&[]),
            _ => mod_segs,
        };
        let lookup_from = |start: Option<Span>, segs: &[String]| -> Option<&str> {
            let mut cursor = start;
            for seg in segs {
                let found = self
                    .mod_tree
                    .iter()
                    .find(|(parent, name, own)| *parent == cursor && name == seg && own.is_some())
                    .and_then(|(_, _, own)| *own)?;
                cursor = Some(found);
            }
            let target_span = cursor?;
            self.extern_c_fns
                .iter()
                .rev()
                .find(|(scope, name, _)| *scope == Some(target_span) && name == rust_name)
                .map(|(_, _, c_sym)| c_sym.as_str())
        };
        if !matches!(mod_segs.first().map(String::as_str), Some("crate"))
            && self.current_mod.is_some()
            && let Some(found) = lookup_from(self.current_mod, trimmed)
        {
            return Some(found);
        }
        lookup_from(None, trimmed)
    }
}

/// Peels transparent reference and smart-pointer wrappers (`&T`, `&mut T`, `Pin<T>`, `Box<T>`)
/// from a return type node.
fn peel_transparent_ret_type<'tree>(mut node: AstNode<'tree>, src: &str) -> AstNode<'tree> {
    let ks = kinds();
    loop {
        let kind = node.kind_id();
        if kind == ks.reference_type {
            if let Some(inner) = node.child_by_field_id(field_ids().type_kw) {
                node = inner;
                continue;
            }
        } else if kind == ks.generic_type {
            let base_is_wrapper = node
                .child_by_field_id(field_ids().type_kw)
                .and_then(|ty| path_segments(ty, src).last().cloned())
                .is_some_and(|name| {
                    matches!(
                        name.as_str(),
                        "Pin" | "Box" | "Rc" | "Arc" | "ManuallyDrop" | "NonNull"
                    )
                });
            if base_is_wrapper
                && let Some(args) = node.child_by_field_id(field_ids().type_arguments)
                && let Some(first_ty) = args
                    .named_children()
                    .find(|arg| arg.kind_id() != ks.lifetime)
            {
                node = first_ty;
                continue;
            }
        } else {
            // Not a transparent wrapper.
        }
        return node;
    }
}

/// Summarizes `type Target = <ty>;` of an `impl Deref` block for `**self` resolution.
fn deref_target_shape(node: AstNode<'_>, impl_params: &[String], src: &str) -> Option<String> {
    let ks = kinds();
    let kind = node.kind_id();
    if kind == ks.primitive_type {
        Some(node.text(src).to_owned())
    } else if kind == ks.array_type {
        let is_u8 = node.child_by_field_id(field_ids().length).is_none()
            && node
                .child_by_field_id(field_ids().element)
                .is_some_and(|elem| elem.text(src) == "u8");
        Some(if is_u8 { "slice_u8" } else { "slice" }.to_owned())
    } else if kind == ks.type_identifier
        || kind == ks.scoped_type_identifier
        || kind == ks.generic_type
    {
        let segs = path_segments(node, src);
        let last = segs.last()?;
        if segs.len() == 1 && impl_params.iter().any(|param| param == last) {
            Some("#generic".to_owned())
        } else {
            Some(last.clone())
        }
    } else {
        None
    }
}

/// Whether `name` is spelled as a `const`/`static` (`FLAGS`, `MAX_LEN`): two or more
/// characters and no lowercase letter.
pub(crate) fn is_constant_name(name: &str) -> bool {
    name.chars().nth(1).is_some() && !name.chars().any(char::is_lowercase)
}

/// Candidate files of the crate-internal module path `spec` (`crate::buf::chain`,
/// `super::util`, `self::m`) as imported by the file `importer` (workspace-relative): the
/// module's `<m>.rs` or `<m>/mod.rs`, then those of each enclosing module (an inline
/// `mod` lives in its parent's file) up to the crate root's `lib.rs`/`main.rs`. A file
/// under no `src/` directory (`crates/core/flags/parse.rs` of a crate rooted at
/// `crates/core/main.rs`) has its crate root at some ancestor directory: each is tried,
/// nearest first, and the module's own files come before any enclosing module's. A file
/// that roots a crate of its own (`src/bin/x.rs`) maps to itself. Empty for any other
/// (external) path.
pub(crate) fn internal_import_candidates(importer: &str, spec: &str) -> Vec<String> {
    let segments: Vec<&str> = spec.split("::").collect();
    let Some((first, rest)) = segments.split_first() else {
        return Vec::new();
    };
    if !matches!(*first, "crate" | "self" | "super") {
        return workspace_crate_import_candidates(importer, first, rest);
    }
    if *first == "self" && rest.is_empty() {
        return vec![importer.to_owned()];
    }
    let roots = crate_roots(importer);
    if roots.is_empty() {
        return vec![importer.to_owned()];
    }
    let mut exact = Vec::new();
    let mut enclosing = Vec::new();
    for (root, own) in roots {
        let Some(mut module) = spec_module(first, rest, own) else {
            continue;
        };
        if module.is_empty() {
            exact.push(format!("{root}lib.rs"));
            exact.push(format!("{root}main.rs"));
            for stem in crate_dir_root_stems(&root) {
                exact.push(format!("{root}{stem}.rs"));
            }
            continue;
        }
        let own_path = module.join("/");
        exact.push(format!("{root}{own_path}.rs"));
        exact.push(format!("{root}{own_path}/mod.rs"));
        let _: Option<&str> = module.pop();
        while !module.is_empty() {
            let outer = module.join("/");
            enclosing.push(format!("{root}{outer}.rs"));
            enclosing.push(format!("{root}{outer}/mod.rs"));
            let _: Option<&str> = module.pop();
        }
        enclosing.push(format!("{root}lib.rs"));
        enclosing.push(format!("{root}main.rs"));
        for stem in crate_dir_root_stems(&root) {
            enclosing.push(format!("{root}{stem}.rs"));
        }
    }
    exact.extend(enclosing);
    let mut seen = BTreeSet::new();
    exact.retain(|path| seen.insert(path.clone()));
    exact
}

/// Candidate workspace file paths for a cross-crate module path (`krate::a::b`) under
/// conventional Cargo workspace layouts (`crates/<krate>/src/...`, `<krate>/src/...`,
/// `crates/<krate>-core/src/...`, `crates/<suffix>/src/...` for `<prefix>_<suffix>`,
/// their kebab-case equivalents, and the enclosing package's `src/` when a binary under
/// `src/bin/<krate>` imports its own library). Returns empty for stdlib crates.
fn workspace_crate_import_candidates(importer: &str, krate: &str, rest: &[&str]) -> Vec<String> {
    if matches!(krate, "std" | "core" | "alloc" | "proc_macro") {
        return Vec::new();
    }
    let kebab = krate.replace('_', "-");
    let mut crate_roots = Vec::new();
    if let Some(pkg_src) = bin_own_lib_root(importer, krate, &kebab) {
        crate_roots.push(pkg_src);
    }
    let mut crate_dirs = vec![format!("crates/{krate}"), krate.to_owned()];
    if kebab != krate {
        crate_dirs.push(format!("crates/{kebab}"));
        crate_dirs.push(kebab.clone());
    }
    if let Some(before_src) = importer.split("/src/").next()
        && let Some((parent_dir, _)) = before_src.rsplit_once('/')
        && !parent_dir.is_empty()
        && parent_dir != "crates"
    {
        crate_dirs.push(format!("{parent_dir}/{krate}"));
        if kebab != krate {
            crate_dirs.push(format!("{parent_dir}/{kebab}"));
        }
    }
    crate_dirs.push(format!("crates/{kebab}-core"));
    if let Some((_, suffix)) = krate.split_once('_')
        && !suffix.is_empty()
    {
        crate_dirs.push(format!("crates/{suffix}"));
        let suffix_kebab = suffix.replace('_', "-");
        if suffix_kebab != suffix {
            crate_dirs.push(format!("crates/{suffix_kebab}"));
        }
    }
    for dir in &crate_dirs {
        crate_roots.push(format!("{dir}/src/"));
    }
    let mut exact = Vec::new();
    let mut enclosing = Vec::new();
    for root in &crate_roots {
        if rest.is_empty() {
            exact.push(format!("{root}lib.rs"));
            exact.push(format!("{root}main.rs"));
            exact.push(format!("{root}{krate}.rs"));
            continue;
        }
        let mut module: Vec<&str> = rest.to_vec();
        let own_path = module.join("/");
        exact.push(format!("{root}{own_path}.rs"));
        exact.push(format!("{root}{own_path}/mod.rs"));
        let _: Option<&str> = module.pop();
        while !module.is_empty() {
            let outer = module.join("/");
            enclosing.push(format!("{root}{outer}.rs"));
            enclosing.push(format!("{root}{outer}/mod.rs"));
            let _: Option<&str> = module.pop();
        }
        enclosing.push(format!("{root}lib.rs"));
        enclosing.push(format!("{root}main.rs"));
        enclosing.push(format!("{root}{krate}.rs"));
    }
    // Cargo facade crates (`pub extern crate foo_bar as bar;`): when `krate::sub::..` has no
    // module file under `crates/<krate>/src/`, also probe `crates/<krate>-<sub>/src/` and
    // `crates/<sub>/src/` before falling back to `crates/<krate>/src/lib.rs`.
    if let Some((first_sub, tail)) = rest.split_first() {
        let sub_kebab = first_sub.replace('_', "-");
        let mut sub_roots = vec![
            format!("crates/{kebab}-{sub_kebab}/src/"),
            format!("{kebab}-{sub_kebab}/src/"),
            format!("crates/{sub_kebab}/src/"),
        ];
        if sub_kebab != *first_sub {
            sub_roots.push(format!("crates/{krate}_{first_sub}/src/"));
            sub_roots.push(format!("crates/{first_sub}/src/"));
        }
        for sub_root in &sub_roots {
            if tail.is_empty() {
                exact.push(format!("{sub_root}lib.rs"));
                exact.push(format!("{sub_root}main.rs"));
            } else {
                let tail_path = tail.join("/");
                exact.push(format!("{sub_root}{tail_path}.rs"));
                exact.push(format!("{sub_root}{tail_path}/mod.rs"));
            }
        }
    }
    exact.extend(enclosing);
    let mut seen = BTreeSet::new();
    exact.retain(|path| seen.insert(path.clone()));
    exact
}

/// If `importer` is a binary target under `<prefix>src/bin/<bin>/...` or
/// `<prefix>src/bin/<bin>.rs` whose binary name matches `krate`/`kebab`, returns the
/// package's library `src/` root (`<prefix>src/`).
fn bin_own_lib_root(importer: &str, krate: &str, kebab: &str) -> Option<String> {
    let (prefix, tail) = if let Some(rest) = importer.strip_prefix("src/bin/") {
        ("", rest)
    } else if let Some((head, rest)) = importer.split_once("/src/bin/") {
        (head, rest)
    } else {
        return None;
    };
    let bin_seg = tail.split('/').next()?;
    let bin_name = bin_seg.strip_suffix(".rs").unwrap_or(bin_seg);
    if bin_name == krate || bin_name == kebab {
        if prefix.is_empty() {
            Some("src/".to_owned())
        } else {
            Some(format!("{prefix}/src/"))
        }
    } else {
        None
    }
}

/// Returns `true` if `node` has a direct `visibility_modifier` child (`pub`, `pub(crate)`, ...).
fn has_vis_modifier(node: AstNode<'_>) -> bool {
    let vis_kind = kinds().visibility_modifier;
    node.named_children().any(|part| part.kind_id() == vis_kind)
}

/// The module path that `spec`'s segments (`first`, then `rest`) name, seen from the module
/// `own`; `None` if a `super` climbs above the crate root.
fn spec_module<'spec>(
    first: &str,
    rest: &[&'spec str],
    own: Vec<&'spec str>,
) -> Option<Vec<&'spec str>> {
    let mut module: Vec<&str> = match first {
        "crate" => Vec::new(),
        "self" => own,
        _ => {
            let mut parent = own;
            let _: &str = parent.pop()?;
            parent
        }
    };
    let mut segs = rest.iter().copied().peekable();
    while segs.peek() == Some(&"super") {
        let _: Option<&str> = segs.next();
        let _: &str = module.pop()?;
    }
    module.extend(segs);
    Some(module)
}

/// Prefix of the name a test-only `#[path = "x.rs"] mod name;` is recorded under: the
/// written path follows. No module path spells it, so only the file lookup reads it.
pub(crate) const MOD_AT_PATH: &str = "#path:";

/// Prefix of the name a test-only out-of-line module inside an inline one is recorded
/// under (`mod tests { mod helpers; }`): the `/`-joined module path from the file follows.
pub(crate) const MOD_NESTED: &str = "#nested:";

/// The files that may hold the module `name` of an out-of-line `mod name;` in `declarer`.
///
/// A crate root (`src/lib.rs`, `src/main.rs`, `src/bin/x.rs`, `tests/x.rs`, `build.rs`) or a
/// `mod.rs` holds its modules beside it (`src/de.rs`); any other file in a directory named
/// after it (`src/de.rs` -> `src/de/read.rs`). A `lib.rs` or `main.rs` elsewhere may be
/// either, so both are candidates and the core links only when one exists. A test-only
/// module recorded by its location ([`MOD_AT_PATH`], [`MOD_NESTED`]) is where that says.
pub(crate) fn mod_file_candidates(declarer: &str, name: &str) -> Vec<String> {
    let Some(stem) = declarer.strip_suffix(".rs") else {
        return Vec::new();
    };
    let beside_declarer = stem
        .rsplit_once('/')
        .map_or_else(String::new, |(dir, _)| format!("{dir}/"));
    if let Some(written) = name.strip_prefix(MOD_AT_PATH) {
        // `#[path = "x.rs"]` is relative to the directory of the declaring file.
        let mut parts: Vec<&str> = beside_declarer
            .split('/')
            .filter(|part| !part.is_empty())
            .collect();
        for part in written.split('/') {
            match part {
                "" | "." => {}
                ".." => {
                    if parts.pop().is_none() {
                        return Vec::new();
                    }
                }
                other => parts.push(other),
            }
        }
        return vec![parts.join("/")];
    }
    if let Some(nested) = name.strip_prefix(MOD_NESTED) {
        // `mod tests { mod helpers; }`: under the directory of the inline module, which
        // is beside a `mod.rs`-like file and under the stem of any other.
        let file = stem.rsplit('/').next().unwrap_or(stem);
        let base = if matches!(file, "mod" | "lib" | "main") {
            beside_declarer
        } else {
            format!("{stem}/")
        };
        return vec![
            format!("{base}{nested}.rs"),
            format!("{base}{nested}/mod.rs"),
        ];
    }
    let segments: Vec<&str> = stem.split('/').collect();
    let Some((file, dirs)) = segments.split_last() else {
        return Vec::new();
    };
    let in_src = dirs.contains(&"src");
    let sibling = match (*file, dirs) {
        ("mod", _)
        | ("lib" | "main", [.., "src"])
        | ("main", [.., "src", "bin", _])
        | (_, [.., "src", "bin"]) => true,
        ("build", _) | (_, [.., "tests" | "examples" | "benches"]) => !in_src,
        _ => false,
    };
    // A `lib.rs` or `main.rs` elsewhere, or `<pkg>/src/<pkg>.rs` (custom `[lib] path`),
    // may be a crate root or a module.
    let is_named_crate_root = match dirs {
        [.., pkg, "src"] => {
            let pkg_snake = pkg.replace('-', "_");
            *file == *pkg || *file == pkg_snake
        }
        _ => false,
    };
    let either = !sibling && (matches!(*file, "lib" | "main") || is_named_crate_root);
    let mut out = Vec::new();
    if sibling || either {
        let beside = stem
            .rsplit_once('/')
            .map_or_else(String::new, |(dir, _)| format!("{dir}/"));
        out.push(format!("{beside}{name}.rs"));
        out.push(format!("{beside}{name}/mod.rs"));
    }
    if !sibling {
        out.push(format!("{stem}/{name}.rs"));
        out.push(format!("{stem}/{name}/mod.rs"));
    }
    out
}

/// The possible crate roots of the file `importer` as (directory prefix ending in `/` or
/// empty, the file's module path below it): the `src/` directory when the file is under
/// one (`src/buf/chain.rs` -> `src/`, `[buf, chain]`), else every ancestor directory,
/// nearest first. Empty for a file that is a crate root of its own (`src/bin/x.rs`).
fn crate_roots(importer: &str) -> Vec<(String, Vec<&str>)> {
    let start = if importer.starts_with("src/") {
        Some(0)
    } else {
        importer.find("/src/").map(|slash| slash.saturating_add(1))
    };
    let stem = importer.strip_suffix(".rs").unwrap_or(importer);
    let Some(at) = start else {
        let parts: Vec<&str> = stem.split('/').collect();
        return (0..parts.len())
            .rev()
            .map(|depth| {
                let mut root = String::new();
                for part in parts.get(..depth).unwrap_or_default() {
                    root.push_str(part);
                    root.push('/');
                }
                (root, module_below(parts.get(depth..).unwrap_or_default()))
            })
            .collect();
    };
    let root = importer.get(..at.saturating_add(4)).unwrap_or_default();
    let below: Vec<&str> = stem
        .get(at.saturating_add(4)..)
        .unwrap_or_default()
        .split('/')
        .filter(|seg| !seg.is_empty())
        .collect();
    if below.first() == Some(&"bin") {
        if let Some(bin_name) = below.get(1)
            && below.len() >= 3
        {
            return vec![(
                format!("{root}bin/{bin_name}/"),
                module_below(below.get(2..).unwrap_or_default()),
            )];
        }
        return Vec::new();
    }
    let own = module_below(&below);
    if let [single] = own.as_slice()
        && crate_dir_root_stems(root)
            .iter()
            .any(|stem_name| stem_name == single)
    {
        return vec![(root.to_owned(), Vec::new()), (root.to_owned(), own)];
    }
    vec![(root.to_owned(), own)]
}

/// Parses a `macro_rules!` rule of the form
/// `($arg:expr, |$param:ident| $body:expr) => { <template> }` into a [`ClosureMacroRule`].
fn parse_closure_macro_rule(rule_text: &str) -> Option<ClosureMacroRule> {
    let (lhs_raw, rhs_raw) = rule_text.split_once("=>")?;
    let lhs = strip_outer_delims(lhs_raw.trim())?.trim();
    let (arg_part, closure_part) = lhs.split_once(',')?;
    let arg_var = parse_metavar(arg_part.trim(), "expr")?;
    let closure_trimmed = closure_part.trim().trim_end_matches(',').trim();
    let after_open = closure_trimmed.strip_prefix('|')?;
    let (param_part, body_part) = after_open.split_once('|')?;
    let param_var = parse_metavar(param_part.trim(), "ident")?;
    let body_var = parse_metavar(body_part.trim(), "expr")?;
    let template = strip_outer_delims(rhs_raw.trim())?.trim();
    if template.is_empty() || template.contains("$(") || template.contains("$crate") {
        return None;
    }
    if !template.contains(&arg_var)
        || !template.contains(&param_var)
        || !template.contains(&body_var)
    {
        return None;
    }
    Some(ClosureMacroRule {
        arg_var,
        param_var,
        body_var,
        template: template.to_owned(),
    })
}

/// Strips one balanced pair of outer `(...)`, `{...}`, or `[...]` delimiters.
fn strip_outer_delims(text: &str) -> Option<&str> {
    let first = text.as_bytes().first().copied()?;
    let last = text.as_bytes().last().copied()?;
    let matched = matches!((first, last), (b'(', b')') | (b'{', b'}') | (b'[', b']'));
    matched
        .then(|| text.get(1..text.len().saturating_sub(1)))
        .flatten()
}

/// Parses `$name:<frag>` (e.g. `"$x:ident"`) and returns `"$name"`.
fn parse_metavar(text: &str, expected_frag: &str) -> Option<String> {
    let (var, frag) = text.split_once(':')?;
    if frag.trim() != expected_frag {
        return None;
    }
    let var_trimmed = var.trim();
    let ident = var_trimmed.strip_prefix('$')?;
    if ident.is_empty()
        || !ident
            .chars()
            .all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
    {
        return None;
    }
    Some(var_trimmed.to_owned())
}

/// Returns the crate directory's snake-case (and raw, if different) file stem when `root` ends
/// in `/src/` under a named crate directory (e.g. `"crates/my-pkg/src/"` -> `["my_pkg", "my-pkg"]`),
/// supporting crates whose `Cargo.toml` sets `[lib] path = "src/<crate>.rs"`.
fn crate_dir_root_stems(root: &str) -> Vec<String> {
    let Some(before_src) = root.strip_suffix("/src/") else {
        return Vec::new();
    };
    let dir_name = before_src
        .rsplit_once('/')
        .map_or(before_src, |(_, name)| name);
    if dir_name.is_empty() {
        return Vec::new();
    }
    let snake = dir_name.replace('-', "_");
    let mut out = vec![snake.clone()];
    if dir_name != snake {
        out.push(dir_name.to_owned());
    }
    out
}

/// The module path of a file given its path segments below the crate root (without `.rs`):
/// `lib`/`main` at the root and a trailing `mod` name their directory's module.
fn module_below<'path>(segments: &[&'path str]) -> Vec<&'path str> {
    let mut own = segments.to_vec();
    if matches!(own.as_slice(), ["lib" | "main"]) || own.last() == Some(&"mod") {
        let _: Option<&str> = own.pop();
    }
    own
}

/// Collects lowercase non-primitive `type_identifier` names used in type position in `node`
/// using a single reusable `TreeCursor` and pruning subtrees that cannot contain type names.
fn collect_used_lowercase_types(root: AstNode<'_>, src: &str, out: &mut BTreeSet<String>) {
    let ks = kinds();
    let mut cursor = root.walk();
    loop {
        let raw = cursor.node();
        let kind = raw.kind_id();
        if kind == ks.type_identifier {
            let text = AstNode::new(raw).text(src);
            if !is_type_like(text) && !is_primitive(text) && !out.contains(text) {
                let _: bool = out.insert(text.to_owned());
            }
        } else if raw.is_named()
            && kind != ks.string_literal
            && kind != ks.raw_string_literal
            && kind != ks.line_comment
            && kind != ks.block_comment
            && kind != ks.use_declaration
            && kind != ks.attribute_item
            && kind != ks.inner_attribute_item
            && kind != ks.token_tree
            && cursor.goto_first_child()
        {
            continue;
        } else {
            // Leaf, anonymous token, or pruned subtree.
        }
        while !cursor.goto_next_sibling() {
            if !cursor.goto_parent() {
                return;
            }
        }
    }
}

/// Flattens one `use` tree into [`UseEntry`]s for block-scoped `use` tracking.
pub(crate) fn collect_use_tree_entries(node: AstNode<'_>, src: &str) -> Vec<UseEntry> {
    let mut out = Vec::new();
    collect_use_tree(node, src, &[], &mut out);
    out
}

/// Flattens one `use` tree into [`UseEntry`]s.
fn collect_use_tree(node: AstNode<'_>, src: &str, prefix: &[String], out: &mut Vec<UseEntry>) {
    let ks = kinds();
    let kind = node.kind_id();
    if kind == ks.scoped_identifier
        || kind == ks.identifier
        || kind == ks.self_kw
        || kind == ks.crate_kw
        || kind == ks.super_kw
    {
        let segments = join_segments(prefix, path_segments(node, src));
        if let Some(local) = segments.last().cloned() {
            out.push(UseEntry {
                segments,
                local,
                is_glob: false,
                inline_depth: 0,
                is_pub: false,
                in_pub_inline_mod: false,
                scope: UseScope::Module,
                span: node.span(),
            });
        }
    } else if kind == ks.use_as_clause {
        let Some(path_node) = node.child_by_field_id(field_ids().path) else {
            return;
        };
        let segments = join_segments(prefix, path_segments(path_node, src));
        let local = node
            .child_by_field_id(field_ids().alias)
            .map(|alias| alias.text(src).to_owned())
            .or_else(|| segments.last().cloned());
        if let Some(local_name) = local
            && local_name != "_"
        {
            out.push(UseEntry {
                segments,
                local: local_name,
                is_glob: false,
                inline_depth: 0,
                is_pub: false,
                in_pub_inline_mod: false,
                scope: UseScope::Module,
                span: node.span(),
            });
        }
    } else if kind == ks.use_wildcard {
        let sub = node
            .named_child(0)
            .map_or_else(Vec::new, |child| path_segments(child, src));
        out.push(UseEntry {
            segments: join_segments(prefix, sub),
            local: String::new(),
            is_glob: true,
            inline_depth: 0,
            is_pub: false,
            in_pub_inline_mod: false,
            scope: UseScope::Module,
            span: node.span(),
        });
    } else if kind == ks.scoped_use_list {
        let sub = node
            .child_by_field_id(field_ids().path)
            .map_or_else(Vec::new, |path_node| path_segments(path_node, src));
        let next_prefix = join_segments(prefix, sub);
        if let Some(list) = node.child_by_field_id(field_ids().list) {
            collect_use_tree(list, src, &next_prefix, out);
        }
    } else if kind == ks.use_list {
        for_each_named_child(node, |child| {
            collect_use_tree(child, src, prefix, out);
        });
    } else {
        // Other `use` nodes are ignored.
    }
}

/// Appends `suffix` to `prefix`, treating a lone `self` suffix as the prefix itself.
fn join_segments(prefix: &[String], suffix: Vec<String>) -> Vec<String> {
    if prefix.is_empty() {
        return suffix;
    }
    let mut out = prefix.to_vec();
    if suffix.first().is_some_and(|first| first == "self") && suffix.len() == 1 {
        return out;
    }
    out.extend(suffix);
    out
}

/// Extracts trait paths from `#[derive(...)]` or `#[cfg_attr(..., derive(...))]` attribute text.
/// Skips feature-gated `#[cfg_attr(feature = ..., derive(...))]` attributes since optional
/// feature-gated third-party derives are inactive by default and can shadow workspace traits.
pub(crate) fn extract_derive_paths(attr_text: &str, out: &mut Vec<String>) {
    let trimmed_attr = attr_text.trim_start();
    if trimmed_attr.starts_with("#[cfg_attr(") && trimmed_attr.contains("feature") {
        return;
    }
    let mut search = attr_text;
    while let Some(pos) = search.find("derive") {
        let before_ok = pos == 0
            || search
                .as_bytes()
                .get(pos.saturating_sub(1))
                .is_none_or(|byte| !(byte.is_ascii_alphanumeric() || *byte == b'_'));
        let rest = search.get(pos.saturating_add(6)..).unwrap_or_default();
        let trimmed = rest.trim_start();
        if before_ok && let Some(after_open) = trimmed.strip_prefix('(') {
            let mut depth: u32 = 1;
            let mut close = None;
            for (idx, ch) in after_open.char_indices() {
                match ch {
                    '(' => depth = depth.saturating_add(1),
                    ')' => {
                        depth = depth.saturating_sub(1);
                        if depth == 0 {
                            close = Some(idx);
                            break;
                        }
                    }
                    _ => {}
                }
            }
            if let Some(close_idx) = close {
                let inner = after_open.get(..close_idx).unwrap_or_default();
                for part in inner.split(',') {
                    let cleaned: String = part.split_whitespace().collect();
                    if !cleaned.is_empty()
                        && cleaned
                            .chars()
                            .all(|ch| ch.is_ascii_alphanumeric() || ch == '_' || ch == ':')
                    {
                        out.push(cleaned);
                    }
                }
                search = after_open
                    .get(close_idx.saturating_add(1)..)
                    .unwrap_or_default();
                continue;
            }
        }
        search = rest;
    }
}

/// Parses a Rust trait alias (`[pub[(...)]] trait Name<...> = Bound1<...> + Bound2;`), which
/// `tree-sitter-rust` surfaces as an `ERROR` node, into `(name, bound_paths)`.
pub(crate) fn parse_trait_alias(text: &str) -> Option<(String, Vec<String>)> {
    let mut rest = text.trim();
    if let Some(after_pub) = rest.strip_prefix("pub")
        && after_pub
            .bytes()
            .next()
            .is_some_and(|byte| byte.is_ascii_whitespace() || byte == b'(')
    {
        let mut after = after_pub.trim_start();
        if after.starts_with('(')
            && let Some(close) = after.find(')')
        {
            after = after.get(close.saturating_add(1)..)?.trim_start();
        }
        rest = after;
    }
    if let Some(after_unsafe) = rest.strip_prefix("unsafe")
        && after_unsafe
            .bytes()
            .next()
            .is_some_and(|byte| byte.is_ascii_whitespace())
    {
        rest = after_unsafe.trim_start();
    }
    let after_trait_kw = rest.strip_prefix("trait")?;
    if !after_trait_kw
        .bytes()
        .next()
        .is_some_and(|byte| byte.is_ascii_whitespace())
    {
        return None;
    }
    let after_trait = after_trait_kw.trim_start();
    let name_len = after_trait
        .bytes()
        .take_while(|byte| byte.is_ascii_alphanumeric() || *byte == b'_')
        .count();
    let name = after_trait.get(..name_len)?;
    if name.is_empty() || !name.as_bytes().first().is_some_and(u8::is_ascii_uppercase) {
        return None;
    }
    let mut tail = after_trait.get(name_len..)?.trim_start();
    // Skip optional generic parameter list `<...>`.
    if tail.starts_with('<') {
        let mut depth: u32 = 0;
        let mut close_idx = None;
        for (idx, ch) in tail.char_indices() {
            match ch {
                '<' => depth = depth.saturating_add(1),
                '>' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        close_idx = Some(idx);
                        break;
                    }
                }
                _ => {}
            }
        }
        tail = tail.get(close_idx?.saturating_add(1)..)?.trim_start();
    }
    let rhs_raw = tail.strip_prefix('=')?.trim();
    let rhs = rhs_raw.strip_suffix(';').unwrap_or(rhs_raw).trim();
    // Split `rhs` on top-level `+` (outside `<...>`, `(...)`, `[...]`).
    let mut bounds = Vec::new();
    let mut start = 0;
    let mut depth: u32 = 0;
    for (idx, ch) in rhs.char_indices() {
        match ch {
            '<' | '(' | '[' => depth = depth.saturating_add(1),
            '>' | ')' | ']' => depth = depth.saturating_sub(1),
            '+' if depth == 0 => {
                if let Some(part) = rhs.get(start..idx)
                    && let Some(path) = extract_trait_bound_path(part)
                {
                    bounds.push(path);
                }
                start = idx.saturating_add(1);
            }
            _ => {}
        }
    }
    if let Some(part) = rhs.get(start..)
        && let Some(path) = extract_trait_bound_path(part)
    {
        bounds.push(path);
    }
    Some((name.to_owned(), bounds))
}

/// Extracts the bare/qualified trait path from one `+`-delimited bound (`for<'a> a::Trait<'a, T>`).
fn extract_trait_bound_path(raw: &str) -> Option<String> {
    let mut bound = raw.trim();
    if bound.is_empty() || bound.starts_with('\'') || bound.starts_with('?') {
        return None;
    }
    // Strip optional `for<'a>` higher-ranked binder.
    if let Some(after_for) = bound.strip_prefix("for")
        && after_for.trim_start().starts_with('<')
        && let Some(close) = after_for.find('>')
    {
        bound = after_for.get(close.saturating_add(1)..)?.trim_start();
    }
    let path_len = bound
        .bytes()
        .take_while(|byte| byte.is_ascii_alphanumeric() || *byte == b'_' || *byte == b':')
        .count();
    let path = bound.get(..path_len)?.trim_end_matches(':');
    (!path.is_empty()).then(|| path.to_owned())
}

/// Advances `idx` past comments, string literals, or whitespace in a macro token tree, returning
/// `Some(next_idx)` when trivia was consumed.
fn skip_macro_trivia(bytes: &[u8], idx: usize) -> Option<(usize, bool)> {
    let byte = *bytes.get(idx)?;
    if byte.is_ascii_whitespace() {
        return Some((idx.saturating_add(1), false));
    }
    if byte == b'/' && bytes.get(idx.saturating_add(1)) == Some(&b'/') {
        let mut cur = idx.saturating_add(2);
        while bytes.get(cur).is_some_and(|ch| *ch != b'\n') {
            cur = cur.saturating_add(1);
        }
        return Some((cur, false));
    }
    if byte == b'/' && bytes.get(idx.saturating_add(1)) == Some(&b'*') {
        let mut cur = idx.saturating_add(2);
        let mut comment_depth: u32 = 1;
        while comment_depth > 0 && cur.saturating_add(1) < bytes.len() {
            if bytes.get(cur) == Some(&b'/') && bytes.get(cur.saturating_add(1)) == Some(&b'*') {
                comment_depth = comment_depth.saturating_add(1);
                cur = cur.saturating_add(2);
            } else if bytes.get(cur) == Some(&b'*')
                && bytes.get(cur.saturating_add(1)) == Some(&b'/')
            {
                comment_depth = comment_depth.saturating_sub(1);
                cur = cur.saturating_add(2);
            } else {
                cur = cur.saturating_add(1);
            }
        }
        return Some((cur, false));
    }
    if byte == b'"' {
        let mut cur = idx.saturating_add(1);
        while let Some(&ch) = bytes.get(cur) {
            if ch == b'\\' {
                cur = cur.saturating_add(2);
            } else if ch == b'"' {
                cur = cur.saturating_add(1);
                break;
            } else {
                cur = cur.saturating_add(1);
            }
        }
        return Some((cur, true));
    }
    None
}

/// Scans an item-level `macro_invocation` token tree for top-level `struct Name` or `enum Name`
/// declarations (e.g. `bitflags! { pub struct Flags: u16 { ... } }` or similar declarative macros).
/// Returns `(is_enum, name)` pairs.
pub(crate) fn macro_declared_types(node: AstNode<'_>, src: &str) -> Vec<(bool, String)> {
    let ks = kinds();
    let Some(token_tree) = node
        .named_children()
        .find(|child| child.kind_id() == ks.token_tree)
    else {
        return Vec::new();
    };
    let raw = token_tree.text(src);
    let inner = raw
        .strip_prefix(['(', '[', '{'])
        .and_then(|stripped| stripped.strip_suffix([')', ']', '}']))
        .unwrap_or(raw);
    let bytes = inner.as_bytes();
    let mut idx: usize = 0;
    let mut depth: u32 = 0;
    let mut out = Vec::new();
    let mut pending_kind: Option<bool> = None;
    let mut prev_sep = false;

    while let Some(&byte) = bytes.get(idx) {
        if let Some((next_idx, reset_state)) = skip_macro_trivia(bytes, idx) {
            idx = next_idx;
            if reset_state {
                pending_kind = None;
                prev_sep = false;
            }
            continue;
        }
        if matches!(byte, b'{' | b'(' | b'[') {
            depth = depth.saturating_add(1);
            pending_kind = None;
            prev_sep = false;
            idx = idx.saturating_add(1);
            continue;
        }
        if matches!(byte, b'}' | b')' | b']') {
            depth = depth.saturating_sub(1);
            pending_kind = None;
            prev_sep = false;
            idx = idx.saturating_add(1);
            continue;
        }
        if byte == b'.' || (byte == b':' && bytes.get(idx.saturating_add(1)) == Some(&b':')) {
            pending_kind = None;
            prev_sep = true;
            idx = idx.saturating_add(if byte == b':' { 2 } else { 1 });
            continue;
        }
        if byte.is_ascii_alphabetic() || byte == b'_' {
            let start = idx;
            idx = idx.saturating_add(1);
            while bytes
                .get(idx)
                .is_some_and(|ch| ch.is_ascii_alphanumeric() || *ch == b'_')
            {
                idx = idx.saturating_add(1);
            }
            if depth == 0 {
                let word = inner.get(start..idx).unwrap_or_default();
                if let Some(is_enum) = pending_kind.take() {
                    if word.as_bytes().first().is_some_and(u8::is_ascii_uppercase) {
                        let mut lookahead = idx;
                        while bytes.get(lookahead).is_some_and(u8::is_ascii_whitespace) {
                            lookahead = lookahead.saturating_add(1);
                        }
                        let next_ok = bytes
                            .get(lookahead)
                            .is_some_and(|ch| matches!(ch, b':' | b'{' | b'(' | b'<' | b';'))
                            && !(bytes.get(lookahead) == Some(&b':')
                                && bytes.get(lookahead.saturating_add(1)) == Some(&b':'));
                        if next_ok && !out.iter().any(|(_, existing)| existing == word) {
                            out.push((is_enum, word.to_owned()));
                        }
                    }
                } else if !prev_sep && word == "struct" {
                    pending_kind = Some(false);
                } else if !prev_sep && word == "enum" {
                    pending_kind = Some(true);
                } else {
                    // Other identifier.
                }
            } else {
                pending_kind = None;
            }
            prev_sep = false;
            continue;
        }
        pending_kind = None;
        prev_sep = false;
        idx = idx.saturating_add(1);
    }
    out
}

/// Splits a path node (`a::b::C`, `crate::x`, `Vec::<u8>`) into its segments.
pub(crate) fn path_segments(node: AstNode<'_>, src: &str) -> Vec<String> {
    let ks = kinds();
    let kind = node.kind_id();
    if kind == ks.scoped_identifier || kind == ks.scoped_type_identifier {
        let mut out = node
            .child_by_field_id(field_ids().path)
            .map_or_else(Vec::new, |path| path_segments(path, src));
        if let Some(name) = node.child_by_field_id(field_ids().name) {
            out.push(name.text(src).to_owned());
        }
        out
    } else if kind == ks.generic_type {
        node.child_by_field_id(field_ids().type_kw)
            .map_or_else(Vec::new, |inner| path_segments(inner, src))
    } else if kind == ks.bracketed_type {
        node.named_child(0)
            .map_or_else(Vec::new, |inner| path_segments(inner, src))
    } else if kind == ks.reference_type || kind == ks.pointer_type {
        node.child_by_field_id(field_ids().type_kw)
            .map_or_else(Vec::new, |inner| path_segments(inner, src))
    } else if kind == ks.dynamic_type {
        node.child_by_field_id(field_ids().trait_kw)
            .map_or_else(Vec::new, |inner| path_segments(inner, src))
    } else if kind == ks.bounded_type {
        node.named_child(0)
            .map_or_else(Vec::new, |inner| path_segments(inner, src))
    } else if kind == ks.qualified_type {
        node.child_by_field_id(field_ids().alias)
            .map_or_else(Vec::new, |alias| path_segments(alias, src))
    } else if kind == ks.macro_invocation {
        // `<Token![Self]>::default()`: treat the type macro as a path to its name.
        node.child_by_field_id(field_ids().macro_kw)
            .map_or_else(Vec::new, |mac| path_segments(mac, src))
    } else if kind == ks.identifier
        || kind == ks.type_identifier
        || kind == ks.self_kw
        || kind == ks.super_kw
        || kind == ks.crate_kw
        || kind == ks.primitive_type
    {
        vec![node.text(src).to_owned()]
    } else {
        Vec::new()
    }
}
