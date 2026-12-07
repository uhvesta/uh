//! Lowers a parsed Rust CST into the language-agnostic [`hir::File`].
//!
//! Rust paths are rewritten into the strings the core resolver expects:
//!
//! - crate-internal `use` imports (`crate::`, `self::`, `super::`, local `mod`s) are not
//!   emitted as [`hir::Import`]s (the core cannot map module paths to files and would
//!   classify them as external); their names are resolved here instead.
//! - std types are encoded as `"<root>.<Name>#ext"`, so the core classifies them through
//!   the root import and they never collide with a same-named crate type. Types of other
//!   crates are qualified by an import of their module (`"uhdiff_core__hir.File"` with a
//!   synthesized `use uhdiff_hir::hir as uhdiff_core__hir`), so the core binds workspace
//!   crates to their files and classifies the rest as external.
//! - single-value wrappers (`Box`, `Rc`, `Arc`, `&`) are peeled; `Option`/`Result` and
//!   collections keep their outer type, and the element type is exposed through
//!   synthetic `name#elem` fields and bindings.

#![expect(
    clippy::field_scoped_visibility_modifiers,
    reason = "crate-private lowering state shared between the extractor modules"
)]

use alloc::borrow::Cow;
use alloc::collections::{BTreeMap, BTreeSet};
use core::mem;
use std::collections::HashMap;

use seated_tree::SeatedTree;
use uhdiff_hir::hir::{
    self, Binding, BindingSource, Callable, CallableKind, Field, Import, MethodSig, ModDecl, Param,
    TypeDecl, TypeKind, Visibility,
};
use uhdiff_hir::parse::treesitter::{ParseError, ParsedTree, Span};

use crate::ast::{
    AstNode, field_ids, for_each_named_child, four_fields, kinds, parse_with, three_fields,
    two_fields,
};
use crate::body::{self, BodyWalker, find_kind};
use crate::context::{
    FileCtx, MOD_AT_PATH, MOD_NESTED, PathRoot, collect_use_tree_entries,
    extract_attr_string_value, extract_derive_paths, is_cfg_test_attr, is_no_mangle_attr,
    is_primitive, is_type_like, macro_declared_types, parse_trait_alias, path_segments,
};
use crate::std_sigs::RTy;

/// Suffix marking a synthetic element field or binding (`fields#elem`).
pub(crate) const ELEM: &str = "#elem";

/// Suffix marking a synthetic map-key field or binding (`map#key`).
pub(crate) const KEY: &str = "#key";

/// Suffix marking a synthetic error field or binding (`res#err`, `Result.#err`).
pub(crate) const ERR: &str = "#err";

/// Maximum number of tuple element companions (`#0`, `#1`, ...) emitted per field or binding.
pub(crate) const MAX_TUPLE_ELEMS: usize = 4;

/// The first return slot holding the `Option`/`Result` wrapper of a tuple element (slot
/// `4 + i` holds the peeled element `i`, slot `TUPLE_WRAPPER_SLOT + i` its wrapper or `""`).
pub(crate) const TUPLE_WRAPPER_SLOT: usize = 4 + MAX_TUPLE_ELEMS;

/// Maximum nesting of synthetic `#elem` levels emitted per field or binding.
const ELEM_DEPTH: u8 = 3;

/// Parses Rust source text and lowers it directly into a [`hir::File`].
///
/// # Errors
///
/// Returns [`ParseError`] if the Rust Tree-sitter parser cannot be initialized or
/// fails to return a syntax tree.
pub fn file(source: &str) -> Result<hir::File, ParseError> {
    enum Step {
        Done(Box<hir::File>),
        Unwrap(Vec<MacroRegion>),
    }

    let first = parse_with(source, |parsed| {
        let mut regions = Vec::new();
        item_macro_regions(AstNode::new(parsed.root_node()), source, &mut regions);
        if regions.is_empty() {
            Step::Done(Box::new(tree_raw(parsed, source, &[])))
        } else {
            Step::Unwrap(regions)
        }
    })?;

    let mut regions = match first {
        Step::Done(hir) => return Ok(*hir),
        Step::Unwrap(regions) => regions,
    };

    // Unwraps nested item macros (`cfg_server! { cfg_feature! { .. } }`) a level a pass,
    // blanking `name! {` and `}` when the body parses as items so items lower at the same
    // bytes and lines. Bodies that do not parse as items (`bitflags!`, `ffi_fn!`) stay macros.
    let mut text = Cow::Borrowed(source);
    let mut thread_local_spans = Vec::new();
    let mut remaining = MACRO_UNWRAP_PASSES;
    while remaining > 0 && !regions.is_empty() {
        let mut next = None;
        while !regions.is_empty() {
            let candidate = blank_macro_delimiters(&text, &regions);
            let outcome = parse_with(&candidate, |reparsed| {
                let mut bad = BTreeSet::new();
                bad_macro_regions(AstNode::new(reparsed.root_node()), &regions, &mut bad);
                if !bad.is_empty() {
                    return Err(bad);
                }
                let mut pass_tl = thread_local_spans.clone();
                pass_tl.extend(
                    regions
                        .iter()
                        .filter(|region| region.is_thread_local)
                        .map(|region| (region.start, region.end)),
                );
                let next_remaining = remaining.saturating_sub(1);
                if next_remaining > 0 {
                    let mut next_regions = Vec::new();
                    item_macro_regions(
                        AstNode::new(reparsed.root_node()),
                        &candidate,
                        &mut next_regions,
                    );
                    if !next_regions.is_empty() {
                        return Ok(Step::Unwrap(next_regions));
                    }
                }
                Ok(Step::Done(Box::new(tree_raw(
                    reparsed, &candidate, &pass_tl,
                ))))
            })?;
            match outcome {
                Ok(Step::Done(hir)) => return Ok(*hir),
                Ok(Step::Unwrap(next_regions)) => {
                    thread_local_spans.extend(
                        regions
                            .iter()
                            .filter(|region| region.is_thread_local)
                            .map(|region| (region.start, region.end)),
                    );
                    next = Some((candidate, next_regions));
                    break;
                }
                Err(bad) => {
                    let mut idx = 0_usize;
                    regions.retain(|_region| {
                        let keep = !bad.contains(&idx);
                        idx = idx.saturating_add(1);
                        keep
                    });
                }
            }
        }
        let Some((candidate, next_regions)) = next else {
            break;
        };
        text = Cow::Owned(candidate);
        regions = next_regions;
        remaining = remaining.saturating_sub(1);
    }

    parse_with(&text, |parsed| tree_raw(parsed, &text, &thread_local_spans))
}

/// Maximum nesting of item macros [`file`] unwraps.
const MACRO_UNWRAP_PASSES: u8 = 4;

/// An item macro invocation `[start, end)` whose body is `[body_start, body_end)`.
#[derive(Debug, Clone)]
struct MacroRegion {
    /// First byte of the invocation (`cfg_server!`).
    start: usize,
    /// First byte of the body, after the `{` or `(`.
    body_start: usize,
    /// The closing `}` or `)` of the body.
    body_end: usize,
    /// Byte offset just past the end of the invocation (including any trailing `;`).
    end: usize,
    /// Extra byte ranges inside the body to blank (e.g. `if #[cfg(...)] {`, `} else {`, `}`).
    extra_blanks: Vec<(usize, usize)>,
    /// Whether this macro invocation is `thread_local!`.
    is_thread_local: bool,
}

/// Collects the brace-delimited macro invocations among the items of `container` (the
/// file and its inline `mod`s).
fn item_macro_regions(container: AstNode<'_>, source: &str, out: &mut Vec<MacroRegion>) {
    let ks = kinds();
    for child in container.named_children() {
        let kind = child.kind_id();
        if kind == ks.expression_statement {
            item_macro_regions(child, source, out);
        } else if kind == ks.macro_invocation {
            let count = child.named_child_count();
            let Some(body) = count
                .checked_sub(1)
                .and_then(|last| child.named_child(last))
            else {
                continue;
            };
            let text = body.text(source);
            let span = body.span();
            let start = byte(child.span().start_byte);
            let body_start = byte(span.start_byte);
            let head = source.get(start..body_start).unwrap_or_default();
            let is_brace = text.starts_with('{') && text.ends_with('}');
            let is_thread_local = head.trim().ends_with("thread_local!");
            let is_thread_local_paren =
                text.starts_with('(') && text.ends_with(')') && is_thread_local;
            if body.kind_id() == ks.token_tree
                && (is_brace || is_thread_local_paren)
                && head.is_ascii()
                && !child.has_error()
            {
                let after_body = byte(span.end_byte);
                let mut end = byte(child.span().end_byte).max(after_body);
                if is_thread_local_paren && source.as_bytes().get(end) == Some(&b';') {
                    end = end.saturating_add(1);
                }
                let inner_start = body_start.saturating_add(1);
                let inner_end = after_body.saturating_sub(1);
                let extra_blanks = if is_brace {
                    cfg_if_blank_ranges(source, inner_start, inner_end).unwrap_or_default()
                } else {
                    Vec::new()
                };
                out.push(MacroRegion {
                    start,
                    body_start: inner_start,
                    body_end: inner_end,
                    end,
                    extra_blanks,
                    is_thread_local,
                });
            }
        } else if kind == ks.mod_item || kind == ks.impl_item || kind == ks.trait_item {
            if let Some(body) = child.child_by_field_id(field_ids().body) {
                item_macro_regions(body, source, out);
            }
        } else {
            // Other items are not item-position macros.
        }
    }
}

/// Skips ASCII whitespace and Rust line/block comments starting at `pos` within `end`.
fn skip_ws_and_comments(bytes: &[u8], mut pos: usize, end: usize) -> usize {
    while pos < end {
        let Some(ch) = bytes.get(pos).copied() else {
            break;
        };
        if ch.is_ascii_whitespace() {
            pos = pos.saturating_add(1);
        } else if ch == b'/' && bytes.get(pos.saturating_add(1)) == Some(&b'/') {
            pos = pos.saturating_add(2);
            while pos < end && bytes.get(pos) != Some(&b'\n') {
                pos = pos.saturating_add(1);
            }
        } else if ch == b'/' && bytes.get(pos.saturating_add(1)) == Some(&b'*') {
            pos = pos.saturating_add(2);
            let mut depth: u32 = 1;
            while pos < end && depth > 0 {
                if bytes.get(pos) == Some(&b'/') && bytes.get(pos.saturating_add(1)) == Some(&b'*')
                {
                    depth = depth.saturating_add(1);
                    pos = pos.saturating_add(2);
                } else if bytes.get(pos) == Some(&b'*')
                    && bytes.get(pos.saturating_add(1)) == Some(&b'/')
                {
                    depth = depth.saturating_sub(1);
                    pos = pos.saturating_add(2);
                } else {
                    pos = pos.saturating_add(1);
                }
            }
        } else {
            break;
        }
    }
    pos
}

/// Checks whether `bytes[pos..end]` starts with keyword `kw` not followed by an identifier byte.
fn starts_with_kw(bytes: &[u8], pos: usize, end: usize, kw: &[u8]) -> bool {
    let kw_end = pos.saturating_add(kw.len());
    if kw_end > end || bytes.get(pos..kw_end) != Some(kw) {
        return false;
    }
    bytes
        .get(kw_end)
        .is_none_or(|next| !(next.is_ascii_alphanumeric() || *next == b'_'))
}

/// Scans from an opening delimiter (`open` at `pos`) to its matching `close` delimiter,
/// skipping comments and string literals, returning the byte index of the matching `close`.
fn scan_balanced_delim(bytes: &[u8], pos: usize, end: usize, open: u8, close: u8) -> Option<usize> {
    if bytes.get(pos) != Some(&open) {
        return None;
    }
    let mut idx = pos.saturating_add(1);
    let mut depth: u32 = 1;
    while idx < end {
        let skipped = skip_ws_and_comments(bytes, idx, end);
        if skipped != idx {
            idx = skipped;
            continue;
        }
        let ch = bytes.get(idx).copied()?;
        if ch == b'"' {
            idx = idx.saturating_add(1);
            while idx < end {
                let cur = bytes.get(idx).copied()?;
                idx = idx.saturating_add(1);
                if cur == b'\\' {
                    idx = idx.saturating_add(1);
                } else if cur == b'"' {
                    break;
                } else {
                    // String character.
                }
            }
            continue;
        }
        if ch == b'r'
            && let Some(raw_end) = skip_raw_string(bytes, idx, end)
        {
            idx = raw_end;
            continue;
        }
        if ch == open {
            depth = depth.saturating_add(1);
        } else if ch == close {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return Some(idx);
            }
        } else {
            // Other token byte.
        }
        idx = idx.saturating_add(1);
    }
    None
}

/// If `bytes[pos..end]` begins a Rust raw string (`r"..."` or `r#"..."#`), returns the byte
/// index just past its closing delimiter.
fn skip_raw_string(bytes: &[u8], pos: usize, end: usize) -> Option<usize> {
    let mut idx = pos.saturating_add(1);
    let mut hashes: usize = 0;
    while idx < end && bytes.get(idx) == Some(&b'#') {
        hashes = hashes.saturating_add(1);
        idx = idx.saturating_add(1);
    }
    if bytes.get(idx) != Some(&b'"') {
        return None;
    }
    idx = idx.saturating_add(1);
    while idx < end {
        if bytes.get(idx) == Some(&b'"') {
            let after_quote = idx.saturating_add(1);
            let close_end = after_quote.saturating_add(hashes);
            if close_end <= end
                && bytes
                    .get(after_quote..close_end)
                    .is_some_and(|slice| slice.iter().all(|byte| *byte == b'#'))
            {
                return Some(close_end);
            }
        }
        idx = idx.saturating_add(1);
    }
    None
}

/// Detects `cfg_if!` / `compile!` style conditional item blocks (`if #[...] { ... } else if
/// #[...] { ... } else { ... }`) inside a macro body `[body_start..body_end)` and returns the
/// byte ranges of the condition headers and branch braces to blank so inner items parse directly.
fn cfg_if_blank_ranges(
    source: &str,
    body_start: usize,
    body_end: usize,
) -> Option<Vec<(usize, usize)>> {
    let bytes = source.as_bytes();
    let mut pos = skip_ws_and_comments(bytes, body_start, body_end);
    if !starts_with_kw(bytes, pos, body_end, b"if") {
        return None;
    }
    let mut blanks = Vec::new();
    while pos < body_end {
        let clause_start = pos;
        if starts_with_kw(bytes, pos, body_end, b"if") {
            pos = skip_ws_and_comments(bytes, pos.saturating_add(2), body_end);
        } else if starts_with_kw(bytes, pos, body_end, b"else") {
            pos = skip_ws_and_comments(bytes, pos.saturating_add(4), body_end);
            if starts_with_kw(bytes, pos, body_end, b"if") {
                pos = skip_ws_and_comments(bytes, pos.saturating_add(2), body_end);
            } else {
                let close = scan_balanced_delim(bytes, pos, body_end, b'{', b'}')?;
                blanks.push((clause_start, pos.saturating_add(1)));
                blanks.push((close, close.saturating_add(1)));
                pos = skip_ws_and_comments(bytes, close.saturating_add(1), body_end);
                continue;
            }
        } else {
            return None;
        }
        if bytes.get(pos) != Some(&b'#') || bytes.get(pos.saturating_add(1)) != Some(&b'[') {
            return None;
        }
        let attr_close = scan_balanced_delim(bytes, pos.saturating_add(1), body_end, b'[', b']')?;
        pos = skip_ws_and_comments(bytes, attr_close.saturating_add(1), body_end);
        let brace_close = scan_balanced_delim(bytes, pos, body_end, b'{', b'}')?;
        blanks.push((clause_start, pos.saturating_add(1)));
        blanks.push((brace_close, brace_close.saturating_add(1)));
        pos = skip_ws_and_comments(bytes, brace_close.saturating_add(1), body_end);
    }
    (!blanks.is_empty()).then_some(blanks)
}

/// A span byte offset as an index.
fn byte(offset: u32) -> usize {
    usize::try_from(offset).unwrap_or(usize::MAX)
}

/// `source` with the `name! {` and `}` of each region blanked to spaces (newlines kept).
fn blank_macro_delimiters(source: &str, regions: &[MacroRegion]) -> String {
    let mut bytes = source.as_bytes().to_vec();
    for region in regions {
        let head = region.start..region.body_start;
        let tail = region.body_end..region.body_end.saturating_add(1);
        for range in [head, tail]
            .into_iter()
            .chain(region.extra_blanks.iter().map(|&(lo, hi)| lo..hi))
        {
            for byte in bytes.get_mut(range).into_iter().flatten() {
                if *byte != b'\n' {
                    *byte = b' ';
                }
            }
        }
    }
    // Only ASCII bytes were replaced, by ASCII.
    String::from_utf8(bytes).unwrap_or_else(|_err| source.to_owned())
}

/// Marks (by index) the regions whose unwrapped items of `container` (or of an inline
/// `mod` holding the region) do not parse, or that an item straddles.
fn bad_macro_regions(container: AstNode<'_>, regions: &[MacroRegion], bad: &mut BTreeSet<usize>) {
    let ks = kinds();
    for child in container.named_children() {
        let span = child.span();
        let (start, end) = (byte(span.start_byte), byte(span.end_byte));
        let mut holds_region = false;
        let child_kind = child.kind_id();
        let is_container =
            child_kind == ks.mod_item || child_kind == ks.impl_item || child_kind == ks.trait_item;
        for (region_idx, region) in regions.iter().enumerate() {
            let region_end = region.end;
            if end <= region.start || region_end <= start {
                continue;
            }
            let inside = region.start <= start && end <= region_end;
            if inside && !child.has_error() {
                continue;
            }
            if !inside && start <= region.start && region_end <= end && is_container {
                holds_region = true;
                continue;
            }
            let _new = bad.insert(region_idx);
        }
        if holds_region && let Some(body) = child.child_by_field_id(field_ids().body) {
            bad_macro_regions(body, regions, bad);
        }
    }
}

/// Substitutes `Self` in a peeled return type and its tuple elements using `fallback_self`.
fn normalize_return_self(peeled: &mut Ty, fallback_self: &str) {
    if peeled
        .elem
        .as_deref()
        .is_some_and(|elem| elem.text == "Self")
        && !peeled.text.is_empty()
        && !peeled.text.contains(['<', '#'])
    {
        peeled.text = format!("{}<Self>", peeled.text);
    } else if peeled.text == "Self" {
        fallback_self.clone_into(&mut peeled.text);
    } else {
        // Leave non-Self return type text unchanged.
    }
    for elem in &mut peeled.tuple_elems {
        if elem.text == "Self" {
            fallback_self.clone_into(&mut elem.text);
        }
    }
}

/// Returns the protobuf package an inline module's body mounts generated code for:
/// `tonic::include_proto!("user.v1")`, or `include!(concat!(env!("OUT_DIR"), "/user.v1.rs"))`.
fn include_proto_package(body: AstNode<'_>, src: &str) -> Option<String> {
    let ks = kinds();
    body.named_children().find_map(|item| {
        let invocation = if item.kind_id() == ks.expression_statement {
            item.named_child(0)?
        } else {
            item
        };
        if invocation.kind_id() != ks.macro_invocation {
            return None;
        }
        let text = invocation.text(src);
        let (path, rest) = text.split_once('!')?;
        let macro_name = path.trim().rsplit("::").next()?.trim();
        let literal = |args: &str| -> Option<String> {
            let start = args.find('"')?.saturating_add(1);
            let len = args.get(start..)?.find('"')?;
            Some(args.get(start..start.saturating_add(len))?.to_owned())
        };
        match macro_name {
            "include_proto" => {
                let package = literal(rest)?;
                (!package.is_empty()
                    && package
                        .chars()
                        .all(|ch| ch.is_ascii_alphanumeric() || matches!(ch, '_' | '.')))
                .then_some(package)
            }
            "include" if rest.contains("OUT_DIR") => {
                let last_quote = rest.rfind('"')?;
                let head = rest.get(..last_quote)?;
                let file = head.get(head.rfind('"')?.saturating_add(1)..)?;
                let package = file.trim_start_matches('/').strip_suffix(".rs")?;
                (!package.is_empty()
                    && !package.contains('/')
                    && package
                        .chars()
                        .all(|ch| ch.is_ascii_alphanumeric() || matches!(ch, '_' | '.')))
                .then(|| package.to_owned())
            }
            _ => None,
        }
    })
}

/// Lowers an already-parsed Rust [`ParsedTree`] into a [`hir::File`].
#[must_use]
pub fn tree(_parsed: &ParsedTree, source: &str) -> hir::File {
    parse_with(source, |raw| tree_raw(raw, source, &[])).unwrap_or_default()
}

/// Lowers a `seated-tree` [`SeatedTree`] into a [`hir::File`] using cached integer kind IDs
/// and reusable cursor traversals.
fn tree_raw(
    parsed: &SeatedTree<'_>,
    source: &str,
    thread_local_spans: &[(usize, usize)],
) -> hir::File {
    let root = AstNode::new(parsed.root_node());
    let mut lowerer = Lowerer {
        src: source,
        ctx: FileCtx::collect(root, source),
        hir: hir::File::default(),
        synth_roots: BTreeSet::new(),
        synth_modules: BTreeMap::new(),
        assoc_fields: Vec::new(),
        trait_assoc_bounds: BTreeMap::new(),
        trait_assoc_elems: BTreeMap::new(),
        pub_traits: BTreeSet::new(),
        impl_traits: Vec::new(),
        iter_items: BTreeMap::new(),
        iter_tuple_items: BTreeMap::new(),
        macros: BTreeSet::new(),
        in_inline_mod: false,
        attr_start: None,
        path_calls: BTreeSet::new(),
        mod_path: Vec::new(),
        mod_items: BTreeSet::new(),
        block_path: Vec::new(),
        block_items: BTreeSet::new(),
        block_scopes: Vec::new(),
        block_seq: 0,
        block_decls: HashMap::new(),
        file_bindings: HashMap::new(),
        callable_bindings: Vec::new(),
        type_indices: HashMap::new(),
        free_callable_indices: HashMap::new(),
        method_callable_indices: HashMap::new(),
        decls: body::infer::Decls::default(),
        signatures: BTreeMap::new(),
        receiver_types: BTreeMap::new(),
        thread_local_spans: thread_local_spans.to_vec(),
    };
    lowerer.collect_decls(root);
    let mut found = ModItems::default();
    collect_mod_items(root, source, (&mut Vec::new(), Some(false)), &mut found);
    let is_pub_reexported = |qualified: &str| -> bool {
        found.pub_reexport_items.contains(qualified)
            || qualified
                .rsplit_once('.')
                .is_some_and(|(prefix, _)| found.pub_reexport_globs.contains(prefix))
    };
    lowerer.mod_items = found.types;
    for qualified in found.hidden_types {
        if !is_pub_reexported(&qualified) {
            let _: bool = lowerer.mod_items.insert(qualified);
        }
    }
    for (qualified, bare) in found.hidden_fns {
        // Only a name shared by several free functions of the file needs its module, and
        // items publicly re-exported at file scope (`pub use imp::foo;` / `pub use imp::*;`)
        // keep their bare name so external callers (`crate::mod::foo()`) resolve.
        if found.fn_counts.get(&bare).is_some_and(|count| *count > 1)
            && !is_pub_reexported(&qualified)
        {
            let _: bool = lowerer.mod_items.insert(qualified);
        }
    }
    lowerer.items(root, &Scope::default(), false);
    lowerer.module_initializers(root);
    lowerer.finish()
}

/// Whether `node` contains a call or a macro invocation.
fn contains_call(node: AstNode<'_>) -> bool {
    let ks = kinds();
    let kind = node.kind_id();
    kind == ks.call_expression
        || kind == ks.macro_invocation
        || node.named_children().any(contains_call)
}

#[expect(
    clippy::multiple_inherent_impl,
    reason = "the file-level passes run after item lowering sit next to their driver"
)]
impl Lowerer<'_> {
    /// Whether the initializer `value` names a function of this file as a value
    /// (`= helper`, `= [add, sub]`).
    fn names_local_fn(&self, value: AstNode<'_>) -> bool {
        (value.kind_id() == kinds().identifier && self.ctx.local_fns.contains(value.text(self.src)))
            || value
                .named_children()
                .any(|child| self.names_local_fn(child))
    }

    /// Gives the calls in the initializers of the file's `const` and `static` items (and of
    /// the associated constants of its `impl` blocks) a caller: the file's `module_init`
    /// initializer callable ([`Callable::is_initializer`]), one per file as in every other
    /// language. The code runs when the item is first evaluated (`static`, `LazyLock`,
    /// `thread_local!`) or wherever the constant is used; it has no function of its own.
    ///
    /// Items of inline modules are left out: their names resolve in the module, which the
    /// file-level walk here does not model.
    fn module_initializers(&mut self, root: AstNode<'_>) {
        let ks = kinds();
        let fs = field_ids();
        let mut values = Vec::new();
        for item in root.named_children() {
            let kind = item.kind_id();
            if kind == ks.const_item || kind == ks.static_item {
                values.push(item);
            } else if kind == ks.impl_item {
                values.extend(
                    item.child_by_field_id(fs.body)
                        .into_iter()
                        .flat_map(AstNode::named_children)
                        .filter(|member| member.kind_id() == ks.const_item),
                );
            } else if kind == ks.macro_invocation
                && item
                    .child_by_field_id(fs.macro_kw)
                    .is_some_and(|name| name.text(self.src).ends_with("thread_local"))
            {
                values.push(item);
            } else {
                // Other items run nothing when the module is initialized.
            }
        }
        values.retain(|item| {
            let init = if item.kind_id() == ks.macro_invocation {
                Some(*item)
            } else {
                item.child_by_field_id(fs.value)
            };
            // A block holding items (`const _: () = { impl .. };`) is lowered as items.
            init.is_some_and(|value| {
                value.kind_id() != ks.block && (contains_call(value) || self.names_local_fn(value))
            }) && !item.text(self.src).contains("Self")
        });
        let (Some(first), Some(last)) = (values.first(), values.last()) else {
            return;
        };
        let (first_span, last_span) = (first.span(), last.span());
        let span = Span::new(
            first_span.start_line,
            last_span.end_line,
            first_span.start_byte,
            last_span.end_byte,
        );
        let callable_idx = self.hir.callables.len();
        self.hir.callables.push(Callable::module_init(span));
        let scope = Scope::default();
        for item in values {
            let item_span = item.span();
            let mut walker =
                BodyWalker::new(self, callable_idx, &scope, item_span, BTreeSet::new());
            if item.kind_id() == ks.macro_invocation {
                walker.walk(item, item_span);
            } else if let Some(value) = item.child_by_field_id(fs.value) {
                // `static HOOK: fn() = helper;` names the function it holds.
                walker.note_fn_reference(value);
                walker.walk(value, item_span);
            } else {
                // Filtered above: every kept item has an initializer.
            }
        }
    }
}

/// A lowered Rust type.
#[derive(Debug, Clone, Default)]
pub(crate) struct Ty {
    /// Type string for the core resolver.
    pub(crate) text: String,
    /// Element type (`Option<T>`, `Vec<T>`, `&[T]`, `impl Iterator<Item = T>` -> `T`).
    pub(crate) elem: Option<Box<Self>>,
    /// Key type of a map (`HashMap<K, V>`, `BTreeMap<K, V>`, `IndexMap<K, V>` -> `K`).
    pub(crate) map_key: Option<Box<Self>>,
    /// Element types of a tuple (`(A, B)` -> `[A, B]`), when non-empty.
    pub(crate) tuple_elems: Vec<Self>,
    /// Error type of a two-argument `Result<T, E>` (`E`), when known.
    pub(crate) err: Option<String>,
    /// Crate-local type names referenced anywhere inside the type (for the type DAG).
    pub(crate) refs: Vec<String>,
    /// Every bound of a multi-bound type parameter, in source order
    /// (`B: Buf + Clone` -> `["Buf", "Clone#ext"]`); empty for a single bound. `text` is
    /// the bound the parameter is typed by.
    pub(crate) bounds: Vec<String>,
}

impl Ty {
    /// A type with no recorded bounds.
    const fn new(text: String, elem: Option<Box<Self>>, refs: Vec<String>) -> Self {
        Self {
            text,
            elem,
            map_key: None,
            tuple_elems: Vec::new(),
            err: None,
            refs,
            bounds: Vec::new(),
        }
    }

    /// A type with no element and no references.
    fn plain(text: &str) -> Self {
        Self {
            text: text.to_owned(),
            elem: None,
            map_key: None,
            tuple_elems: Vec::new(),
            err: None,
            refs: Vec::new(),
            bounds: Vec::new(),
        }
    }
}

/// Lexical type context: the impl owner and the generic parameters in scope.
#[derive(Debug, Clone, Default)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent lexical scope flags for test, trait, and blanket impl contexts"
)]
pub(crate) struct Scope {
    /// Normalized owner of the enclosing `impl`/`trait`, if any.
    pub(crate) owner: Option<String>,
    /// Type string that `Self` stands for.
    pub(crate) self_text: Option<String>,
    /// Type of the `self` value when it is more precise than `self_text`: `impl<F: Parser>
    /// Parser for Map<F>` types `self` as `Map<Parser>`, so the field `self.f: F` is a
    /// `Parser`.
    pub(crate) self_value: Option<String>,
    /// Element type of `Self` when `impl ... for Option<T>` / `Result<T, E>` is lowered.
    pub(crate) self_elem: Option<String>,
    /// Error type of `Self` when `impl ... for Result<T, E>` is lowered.
    pub(crate) self_err: Option<String>,
    /// Element types of `Self` when `impl ... for (A, B)` is lowered, so `self.0`/`self.1`
    /// resolve through `self#0`/`self#1`.
    pub(crate) self_tuple_elems: Vec<String>,
    /// Element types of generic fields specialized to a tuple (`impl<A: Parser> ... for Choice<(A,)>`
    /// where `Choice<List> { parser: List }`), so `self.parser.0` resolves through `self.parser#0`.
    pub(crate) self_field_tuple_elems: Vec<(String, Vec<String>)>,
    /// Concrete types of generic fields specialized in an `impl<K> Foo<Concrete, K>` block.
    pub(crate) self_field_types: Vec<(String, String)>,
    /// Element types of generic fields specialized to a slice/array/container
    /// (`impl<A: Parser> ... for Choice<[A; N]>`), so `for x in &mut self.parser` resolves `self.parser#elem`.
    pub(crate) self_field_elems: Vec<(String, String)>,
    /// Tuple element types of generic fields whose iterator `Item` is a tuple
    /// (`impl<D: IntoIterator<Item = (K, V)>> ... for AllocDict<D>`), so `for (k, v) in self.0`
    /// resolves `self#0#elem#0` and `self#0#elem#1`.
    pub(crate) self_field_elem_tuples: Vec<(String, Vec<String>)>,
    /// Whether the current method's `self` receiver is explicitly pinned (`self: Pin<&mut Self>`
    /// or `self: Pin<&Self>`), so `self.as_mut()` / `self.as_ref()` is `Pin::as_mut`/`Pin::as_ref`.
    pub(crate) has_pin_self: bool,
    /// Multi-bound trait list of `self` when a blanket impl (`impl<E: Clone + Executor> ... for E`)
    /// is lowered, so calls on `self` can dispatch across all bounds.
    pub(crate) self_bounds: Vec<String>,
    /// Generic parameter name -> type string of its first usable bound.
    pub(crate) generics: BTreeMap<String, Option<String>>,
    /// Generic parameter name -> lowered tuple element types of its `IntoIterator`/`Iterator`
    /// `Item = (A, B)` bound.
    pub(crate) generic_iter_elem_tuples: BTreeMap<String, Vec<String>>,
    /// Parameterized trait bound (`F: Parser<I>` -> `("F", "Parser<Input>")`) kept separate
    /// from [`Self::generics`] so associated-type paths (`F::Error`) still see the bare trait.
    pub(crate) generic_bound_args: BTreeMap<String, String>,
    /// Target type of an `AsRef<T>` / `AsMut<T>` / `Borrow<T>` / `BorrowMut<T>` bound on a
    /// generic parameter (`P: AsRef<AbsPath>` -> `("P", AbsPath)`).
    pub(crate) generic_as_ref: BTreeMap<String, Ty>,
    /// Every non-lifetime bound of a type parameter bound more than once, lowered in source
    /// order across its inline bounds and `where` clauses (see [`Ty::bounds`]).
    pub(crate) bounds: BTreeMap<String, Vec<String>>,
    /// `where`-clause bounds on associated types (`<F as Parser<I>>::Error: ContextError` or
    /// `F::Error: ContextError`), keyed by `(param_or_trait, assoc_name)`.
    pub(crate) assoc_bounds: BTreeMap<(String, String), String>,
    /// Full lowered types of associated types defined in the enclosing `impl` block
    /// (`type Output = crate::Result<Dispatched>;`), preserving `elem`/`err`/`tuple_elems`.
    pub(crate) self_assocs: BTreeMap<String, Ty>,
    /// `true` inside `#[cfg(test)]` code.
    pub(crate) is_test: bool,
    /// `true` inside a `trait` declaration or a trait `impl`, whose items are as visible as
    /// the trait.
    pub(crate) in_trait: bool,
    /// `true` inside a blanket `impl<T: ...> Trait for T`, where `Self` in return types should
    /// stay symbolic so call sites substitute the concrete receiver type.
    pub(crate) blanket_impl: bool,
    /// `true` inside a `trait` declaration (not an impl): its bodyless method signatures
    /// are requirements.
    pub(crate) trait_decl: bool,
    /// For a function item nested in a function body, the qualified name of the enclosing
    /// function (`insert.assert_failed` is `assert_failed` inside `insert`).
    pub(crate) fn_prefix: Option<String>,
    /// Function items declared in enclosing function bodies: name -> qualified name.
    pub(crate) nested_fns: BTreeMap<String, String>,
    /// The trait a non-blanket trait `impl` implements (`Offset` for `impl Offset for str`).
    pub(crate) impl_trait: Option<String>,
    /// Whether the enclosing `impl` block targets a reference (`impl Add for &V`).
    pub(crate) owner_is_ref: bool,
    /// `true` when the item is exported over the C ABI (`#[no_mangle]` / `#[export_name]`).
    pub(crate) is_c_exported: bool,
    /// Explicit C-ABI exported symbol name when different from the Rust function name.
    pub(crate) c_abi_export: Option<String>,
}

impl Scope {
    /// The type of the generic parameter `name` in scope: its chosen bound plus every bound
    /// when it has several, or `name#generic` when it has no usable bound.
    fn generic_ty(&self, name: &str) -> Option<Ty> {
        let bound = self.generics.get(name)?;
        let mut ty = Ty::plain(&bound.clone().unwrap_or_else(|| format!("{name}#generic")));
        ty.bounds = self.bounds.get(name).cloned().unwrap_or_default();
        if let Some(tuple_elems) = self.generic_iter_elem_tuples.get(name) {
            ty.elem = Some(Box::new(Ty {
                text: "tuple#builtin".to_owned(),
                elem: None,
                map_key: None,
                tuple_elems: tuple_elems.iter().map(|elem| Ty::plain(elem)).collect(),
                err: None,
                refs: Vec::new(),
                bounds: Vec::new(),
            }));
        } else if let Some(item_bound) =
            self.assoc_bounds.get(&(name.to_owned(), "Item".to_owned()))
        {
            ty.elem = Some(Box::new(Ty::plain(item_bound)));
        } else if let Some(as_ref_ty) = self.generic_as_ref.get(name) {
            ty.elem = Some(Box::new(as_ref_ty.clone()));
        } else {
            // No element companion from associated Item or AsRef/Borrow bounds.
        }
        Some(ty)
    }
}

/// The owner of an `impl` block.
#[derive(Debug, Clone)]
pub(crate) struct ImplInfo {
    /// Normalized owner name for the methods of the block.
    pub(crate) owner: String,
    /// The generic parameter the block is a blanket impl over (`impl<T> Tr for T`).
    pub(crate) blanket_param: Option<String>,
    /// Whether the `impl` target type is a reference (`&T` / `&mut T`).
    pub(crate) owner_is_ref: bool,
}

/// Lowering state for one file.
#[derive(Debug)]
pub(crate) struct Lowerer<'src> {
    /// File source text.
    pub(crate) src: &'src str,
    /// Names declared and imported by the file.
    pub(crate) ctx: FileCtx,
    /// HIR under construction.
    pub(crate) hir: hir::File,
    /// External crate roots referenced by path but never imported (`syn::parse2`).
    pub(crate) synth_roots: BTreeSet<String>,
    /// Synthesized module imports of external type paths: alias -> module path.
    synth_modules: BTreeMap<String, String>,
    /// Associated types of trait impls (`type State = App;`), keyed by the impl's owner;
    /// attached to the owner's declaration when it is in this file.
    assoc_fields: Vec<(String, Field)>,
    /// In-repo bounds on associated types declared in traits of this file
    /// (`trait Config { type Struct: FromId + AsId; }` -> `("Config", "Struct") => ["FromId", "AsId"]`).
    trait_assoc_bounds: BTreeMap<(String, String), Vec<String>>,
    /// Element types of indexable associated types declared in traits of this file
    /// (`trait Config { type Revisions: Index<usize, Output = AtomicRevision>; }`
    /// -> `("Config", "Revisions") => "AtomicRevision"`).
    trait_assoc_elems: BTreeMap<(String, String), String>,
    /// Public traits declared in this file (`pub trait ...`).
    pub_traits: BTreeSet<String>,
    /// `impl Trait for Type` supertypes, keyed by the impl's owner, with the owner as the
    /// type text lowered in the impl's scope: a [`Field`] of the owner's declaration when
    /// it is in this file, else a [`hir::TraitImpl`].
    impl_traits: Vec<(String, String, Field)>,
    /// `impl Iterator for Owner { type Item = Elem; }` item types, keyed by `Owner`.
    pub(crate) iter_items: BTreeMap<String, String>,
    /// Inherent `fn iter(&self) -> impl Iterator<Item = (A, B)>` tuple item types, keyed by `Owner`.
    iter_tuple_items: BTreeMap<String, Vec<String>>,
    /// `macro_rules!` emitted as callables so far (textual scope: a macro is invocable
    /// after its definition).
    pub(crate) macros: BTreeSet<String>,
    /// Whether items are being lowered inside an inline `mod` body.
    pub(crate) in_inline_mod: bool,
    /// The span of the first outer attribute (`#[inline]`, `#[cfg(..)]`, `#[test]`) of the
    /// item about to be lowered: part of a function's definition, so its span starts there.
    attr_start: Option<Span>,
    /// Module-qualified call paths (`super::take`) already given an [`Import`].
    path_calls: BTreeSet<String>,
    /// The inline `mod` bodies being lowered, outermost first (`["sinks"]`).
    pub(crate) mod_path: Vec<String>,
    /// Functions and types declared in the file's inline `mod` bodies, qualified by their
    /// module path (`scalar.iadd`, `sinks.UTF8`).
    pub(crate) mod_items: BTreeSet<String>,
    /// Active block/function scope path when lowering block-local items (`["local"]`,
    /// `["local", "b1"]`), kept separate from `mod_path`.
    pub(crate) block_path: Vec<String>,
    /// Block-local types declared in the file, qualified by their block path (`local.Config`).
    pub(crate) block_items: BTreeSet<String>,
    /// Active lexical block scopes mapping short type names to block-qualified names.
    pub(crate) block_scopes: Vec<(Span, BTreeMap<String, String>)>,
    /// Monotonic counter for unique nested sub-block path segments (`b1`, `b2`, ...).
    block_seq: u32,
    /// Block-local `(owner, method_or_field)` return/field types for intra-block inference.
    pub(crate) block_decls: HashMap<(String, String), Option<RTy>>,
    /// Indices into [`hir::File::bindings`] for file-level (`enclosing_callable == None`)
    /// bindings, keyed by binding name.
    file_bindings: HashMap<String, Vec<usize>>,
    /// Per-callable indices into [`hir::File::bindings`], indexed by `callable_idx` and
    /// keyed by binding name.
    callable_bindings: Vec<HashMap<String, Vec<usize>>>,
    /// First index in [`hir::File::types`] for each declared type name.
    type_indices: HashMap<String, usize>,
    /// First index in [`hir::File::callables`] for each free function name (`owner_type == None`).
    free_callable_indices: HashMap<String, usize>,
    /// First index in [`hir::File::callables`] for each `(owner_type, method_name)` pair.
    method_callable_indices: HashMap<String, HashMap<String, usize>>,
    /// Types the file-level declarations spell, for the body type inference.
    pub(crate) decls: body::infer::Decls,
    /// The signatures the file states for other files ([`hir::signature_binding`]), by
    /// binding name; `None` for a name declared more than once.
    pub(crate) signatures: BTreeMap<String, Option<String>>,
    /// The receiver types left to the workspace ([`hir::receiver_type_binding`]), by the
    /// call's byte range: the binding's index and its text.
    pub(crate) receiver_types: BTreeMap<(u32, u32), (usize, String)>,
    /// Byte spans of unwrapped `thread_local!` invocations so `collect_decls` wraps their
    /// statics in `LocalKey<T>`.
    pub(crate) thread_local_spans: Vec<(usize, usize)>,
}

/// Returns `true` for std smart-pointer wrappers whose wrapper identity should be preserved
/// (`Arc<T>`, `Rc<T>`, `Box<T>`, `Pin<T>`) so trait impls on the wrapper itself remain reachable.
fn is_smart_pointer_wrapper(name: &str) -> bool {
    matches!(name, "Box" | "Rc" | "Arc" | "Pin")
}

/// Wraps a lowered inner type in a smart-pointer wrapper name (`"Arc<Inner>"`) when the inner
/// type is a non-parameterized concrete/named type expression, preserving `elem`, `map_key`,
/// `refs`, etc. Parameterized inner types (`Inner<T>`) are left unwrapped so generic substitution
/// in the resolver does not rewrite outer `<...>` into `[...]` and obscure the inner type.
fn wrap_smart_pointer(wrapper: &str, mut inner: Ty) -> Ty {
    if !inner.text.is_empty()
        && !inner.text.starts_with("func(")
        && !inner.text.contains('<')
        && !inner.text.contains("#generic")
        && !inner.text.contains("#assoc")
        && !inner.text.contains("#unknown")
    {
        inner.text = format!("{wrapper}<{}>", inner.text);
    }
    inner
}

/// Returns `true` for std/sync wrappers that are transparent to method calls.
fn is_transparent_wrapper(name: &str) -> bool {
    matches!(
        name,
        "Box"
            | "Rc"
            | "Arc"
            | "Cow"
            | "Pin"
            | "ManuallyDrop"
            | "MaybeUninit"
            | "NonNull"
            | "LazyLock"
            | "BoxFuture"
            | "LocalBoxFuture"
            | "Ref"
            | "RefMut"
            | "MutexGuard"
            | "MappedMutexGuard"
            | "RwLockReadGuard"
            | "RwLockWriteGuard"
            | "MappedRwLockReadGuard"
            | "MappedRwLockWriteGuard"
    )
}

/// Transparent lock-guard and boxed-future wrappers whose inner type is always the first
/// generic argument even when imported from a non-std crate (e.g. `parking_lot`, `futures`).
fn is_external_transparent_wrapper(name: &str) -> bool {
    matches!(
        name,
        "BoxFuture"
            | "LocalBoxFuture"
            | "MutexGuard"
            | "MappedMutexGuard"
            | "RwLockReadGuard"
            | "RwLockWriteGuard"
            | "MappedRwLockReadGuard"
            | "MappedRwLockWriteGuard"
    )
}

/// Returns the std module of a prelude type or trait usable as a path root.
pub(crate) fn prelude_module(name: &str) -> Option<&'static str> {
    let module = match name {
        "Ord" | "PartialOrd" | "Eq" | "PartialEq" => "core::cmp",
        "Default" => "core::default",
        "Clone" => "core::clone",
        "Iterator"
        | "IntoIterator"
        | "DoubleEndedIterator"
        | "ExactSizeIterator"
        | "Extend"
        | "FromIterator" => "core::iter",
        "From" | "Into" | "AsRef" | "AsMut" | "TryFrom" | "TryInto" => "core::convert",
        "Option" => "core::option",
        "Result" => "core::result",
        "Drop" => "core::ops",
        "String" | "ToString" => "alloc::string",
        "Vec" => "alloc::vec",
        "Box" => "alloc::boxed",
        "ToOwned" => "alloc::borrow",
        _ => return None,
    };
    Some(module)
}

/// Returns the short base type name of a lowered `alias_target` (`core.RefCell#ext` -> `RefCell`,
/// `Rc<RefCell>` -> `RefCell`).
fn alias_target_short_name(target: &str) -> &str {
    let mut cur = target;
    while let Some(open) = cur.find('<')
        && cur.ends_with('>')
        && matches!(cur.get(..open), Some("Arc" | "Rc" | "Box" | "Pin"))
        && let Some(inner) = cur.get(open.saturating_add(1)..cur.len().saturating_sub(1))
    {
        cur = inner;
    }
    let stripped = cur.strip_suffix("#ext").unwrap_or(cur);
    let head = stripped.split('<').next().unwrap_or(stripped);
    head.rsplit(['.', ':']).next().unwrap_or(head)
}

/// Returns `true` for map types whose value is the second type argument.
pub(crate) fn is_map_type(name: &str) -> bool {
    matches!(name, "HashMap" | "BTreeMap" | "IndexMap") || name.ends_with("Map")
}

/// Returns `true` for std iterator traits whose `Item` is the element type.
fn is_iterator_trait(name: &str) -> bool {
    matches!(
        name,
        "Iterator" | "IntoIterator" | "DoubleEndedIterator" | "ExactSizeIterator"
    )
}

/// Parameter type recorded for methods (see [`Lowerer::function`]).
const ERASED_PARAM: &str = "_";

/// True for a bound that declares no method a call could reach (`Send`, `?Sized`, ...).
fn is_methodless_bound(name: &str) -> bool {
    matches!(
        name,
        "Sized" | "Send" | "Sync" | "Copy" | "Unpin" | "UnwindSafe" | "RefUnwindSafe"
    )
}

/// Returns `true` for std smart-pointer wrappers that can be peeled in `impl` target types
/// (`impl Trait for Box<T>`, `impl Clone for Box<RawValue>`).
fn is_impl_transparent_wrapper(name: &str) -> bool {
    matches!(name, "Box" | "Rc" | "Arc" | "Cow" | "Pin" | "ManuallyDrop")
}

/// Normalizes a Rust local or parameter binding name so that an ordinary Rust variable named
/// `this` is not conflated with the core resolver's implicit-receiver keyword `this`.
pub(crate) fn local_binding_name(name: &str) -> String {
    if name == "this" {
        "this#local".to_owned()
    } else {
        name.to_owned()
    }
}

/// Returns `true` for std-prefixed external type names (`std.*`, `core.*`, `alloc.*`).
fn is_std_prefixed(text: &str) -> bool {
    text.starts_with("std.") || text.starts_with("core.") || text.starts_with("alloc.")
}

/// Returns `true` for foreign derive macros (`fmt_macros::Display`, `err_macros::Error`) that
/// generate stdlib trait impls rather than workspace traits.
fn is_external_std_derive(name: &str) -> bool {
    matches!(
        name,
        "Display"
            | "Error"
            | "From"
            | "Into"
            | "TryFrom"
            | "TryInto"
            | "AsRef"
            | "AsMut"
            | "Deref"
            | "DerefMut"
            | "Index"
            | "IndexMut"
            | "FromStr"
            | "IntoIterator"
            | "Add"
            | "Sub"
            | "Mul"
            | "Div"
            | "Not"
            | "Neg"
            | "LowerHex"
            | "UpperHex"
            | "Octal"
            | "Binary"
            | "Pointer"
            | "Constructor"
            | "IsVariant"
            | "Unwrap"
    )
}

/// Returns `true` for auto/marker bounds that say nothing about a generic's methods.
fn is_marker_bound(name: &str) -> bool {
    matches!(
        name,
        "Sized"
            | "Send"
            | "Sync"
            | "Copy"
            | "Clone"
            | "Unpin"
            | "Debug"
            | "Default"
            | "UnwindSafe"
            | "RefUnwindSafe"
            | "Eq"
            | "PartialEq"
            | "Ord"
            | "PartialOrd"
            | "Hash"
    )
}

impl Lowerer<'_> {
    /// Appends a [`Binding`] to [`hir::File::bindings`] and updates the per-name lookup indices.
    pub(crate) fn push_binding(&mut self, binding: Binding) {
        let idx = self.hir.bindings.len();
        match binding.enclosing_callable {
            Some(callable_idx) => {
                if self.callable_bindings.len() <= callable_idx {
                    self.callable_bindings
                        .resize_with(callable_idx.saturating_add(1), HashMap::new);
                }
                if let Some(map) = self.callable_bindings.get_mut(callable_idx) {
                    map.entry(binding.name.clone()).or_default().push(idx);
                }
            }
            None => {
                self.file_bindings
                    .entry(binding.name.clone())
                    .or_default()
                    .push(idx);
            }
        }
        self.hir.bindings.push(binding);
    }

    /// Appends a [`TypeDecl`] to [`hir::File::types`] and indexes its first occurrence by name.
    fn push_type(&mut self, decl: TypeDecl) {
        if decl.kind == TypeKind::Alias
            && let Some(&existing_idx) = self.type_indices.get(&decl.name)
            && let Some(existing) = self.hir.types.get_mut(existing_idx)
            && existing.kind == TypeKind::Alias
        {
            let existing_usable = existing
                .alias_target
                .as_deref()
                .is_some_and(|target| !target.is_empty() && !is_external_text(target));
            let new_usable = decl
                .alias_target
                .as_deref()
                .is_some_and(|target| !target.is_empty() && !is_external_text(target));
            if !existing_usable && new_usable {
                *existing = decl;
            }
            return;
        }
        let idx = self.hir.types.len();
        let _: &mut usize = self.type_indices.entry(decl.name.clone()).or_insert(idx);
        self.hir.types.push(decl);
    }

    /// Appends a [`Callable`] to [`hir::File::callables`], indexing its first occurrence by
    /// `(owner_type, name)`, and returns its index.
    fn push_callable(&mut self, callable: Callable) -> usize {
        let idx = self.hir.callables.len();
        match &callable.owner_type {
            Some(owner) => {
                let _: &mut usize = self
                    .method_callable_indices
                    .entry(owner.clone())
                    .or_default()
                    .entry(callable.name.clone())
                    .or_insert(idx);
            }
            None => {
                let _: &mut usize = self
                    .free_callable_indices
                    .entry(callable.name.clone())
                    .or_insert(idx);
            }
        }
        self.hir.callables.push(callable);
        idx
    }

    /// Returns the most recently pushed binding named `name` visible at `span` in `callable_idx`
    /// (including file-level bindings with `enclosing_callable == None`).
    pub(crate) fn find_binding_in_scope(
        &self,
        callable_idx: usize,
        name: &str,
        span: Span,
    ) -> Option<&Binding> {
        let local_idx = self
            .callable_bindings
            .get(callable_idx)
            .and_then(|map| map.get(name))
            .and_then(|indices| {
                indices.iter().rev().copied().find(|&idx| {
                    self.hir.bindings.get(idx).is_some_and(|entry| {
                        entry.scope_span.start_byte <= span.start_byte
                            && span.end_byte <= entry.scope_span.end_byte
                    })
                })
            });
        let file_idx = self.file_bindings.get(name).and_then(|indices| {
            indices.iter().rev().copied().find(|&idx| {
                self.hir.bindings.get(idx).is_some_and(|entry| {
                    entry.scope_span.start_byte <= span.start_byte
                        && span.end_byte <= entry.scope_span.end_byte
                })
            })
        });
        let best = match (local_idx, file_idx) {
            (Some(local), Some(file)) => local.max(file),
            (Some(local), None) => local,
            (None, Some(file)) => file,
            (None, None) => return None,
        };
        self.hir.bindings.get(best)
    }

    /// Returns `true` if `callable_idx` has any binding named `name`.
    pub(crate) fn has_callable_binding(&self, callable_idx: usize, name: &str) -> bool {
        self.callable_bindings
            .get(callable_idx)
            .is_some_and(|map| map.contains_key(name))
    }

    /// Returns `true` if `callable_idx` has a non-function-value binding named `name` whose
    /// scope covers `span`.
    pub(crate) fn has_non_fn_local_in_scope(
        &self,
        callable_idx: usize,
        name: &str,
        span: Span,
    ) -> bool {
        self.callable_bindings
            .get(callable_idx)
            .and_then(|map| map.get(name))
            .is_some_and(|indices| {
                indices.iter().any(|&idx| {
                    self.hir.bindings.get(idx).is_some_and(|binding| {
                        !matches!(binding.source, BindingSource::FunctionValue { target: _ })
                            && binding.scope_span.start_byte <= span.start_byte
                            && span.end_byte <= binding.scope_span.end_byte
                    })
                })
            })
    }

    /// Looks up the first [`TypeDecl`] declared with `name` in this file.
    pub(crate) fn find_type(&self, name: &str) -> Option<&TypeDecl> {
        let &idx = self.type_indices.get(name)?;
        self.hir.types.get(idx)
    }

    /// Looks up the first [`Callable`] declared with `(owner, name)` in this file.
    pub(crate) fn find_callable(&self, owner: Option<&str>, name: &str) -> Option<&Callable> {
        let idx = match owner {
            Some(owner_name) => *self.method_callable_indices.get(owner_name)?.get(name)?,
            None => *self.free_callable_indices.get(name)?,
        };
        self.hir.callables.get(idx)
    }

    /// Finalizes the HIR, adding imports for external roots used without `use`.
    #[expect(
        clippy::too_many_lines,
        reason = "attaches assoc fields, trait impls, iter items, and synthesized imports"
    )]
    fn finish(mut self) -> hir::File {
        for (name, text) in mem::take(&mut self.signatures) {
            if let Some(type_name) = text {
                let at = Span::new(1, 1, 0, 0);
                self.push_binding(Binding::new(
                    name,
                    BindingSource::ExplicitType { type_name },
                    None,
                    at,
                    at,
                ));
            }
        }
        for (owner, field) in mem::take(&mut self.assoc_fields) {
            if let Some(decl) = self
                .type_indices
                .get(&owner)
                .copied()
                .and_then(|idx| self.hir.types.get_mut(idx))
            {
                decl.fields.push(field);
            }
        }
        for (owner, owner_text, field) in mem::take(&mut self.impl_traits) {
            if let Some(decl) = self
                .type_indices
                .get(&owner)
                .copied()
                .and_then(|idx| self.hir.types.get_mut(idx))
            {
                decl.fields.push(field);
            } else if matches!(owner.as_str(), "str" | "slice" | "slice_u8")
                && self.pub_traits.contains(&field.type_name)
            {
                let decl = TypeDecl::new(
                    owner,
                    TypeKind::Struct,
                    Vec::new(),
                    vec![field],
                    Vec::new(),
                    None,
                    Span::new(1, 1, 0, 0),
                );
                self.push_type(decl);
            } else {
                // Propagate in-file trait impls on external types (`impl<T> ShareableMut<T> for
                // Rc<RefCell<T>>`) to same-file type aliases targeting that external type
                // (`type SharedMut<T> = Rc<RefCell<T>>`), since Rust aliases inherit all trait
                // impls of their target.
                let owner_short = alias_target_short_name(&owner);
                for decl in &mut self.hir.types {
                    if decl.kind == TypeKind::Alias
                        && let Some(target) = decl.alias_target.as_deref()
                        && alias_target_short_name(target) == owner_short
                        && !decl.fields.iter().any(|existing| {
                            existing.name.is_none() && existing.type_name == field.type_name
                        })
                    {
                        decl.fields
                            .push(Field::new(None, field.type_name.clone(), decl.span));
                    }
                }
                if !owner_text.is_empty() {
                    self.hir.trait_impls.push(hir::TraitImpl::new(
                        owner_text,
                        field.type_name,
                        field.span,
                    ));
                }
            }
        }
        self.apply_iter_items();
        let mut imports = self.ctx.imports();
        let use_imports = imports.len();
        for root in ["std", "core", "alloc"] {
            self.note_external_root(root);
        }
        let use_roots: Vec<String> = self
            .ctx
            .external_uses
            .iter()
            .filter_map(|entry| entry.segments.first().cloned())
            .collect();
        for root in use_roots {
            self.note_external_root(&root);
        }
        for root in &self.synth_roots {
            let span = Span::new(1, 1, 0, 0);
            if let Some(module) = prelude_module(root) {
                imports.push(Import::new(
                    module.to_owned(),
                    Some(root.clone()),
                    None,
                    false,
                    span,
                ));
            } else if is_primitive(root) {
                if !self.type_indices.contains_key(root) {
                    imports.push(Import::new(
                        "core::primitive".to_owned(),
                        Some(root.clone()),
                        None,
                        false,
                        span,
                    ));
                }
            } else {
                imports.push(Import::new(root.clone(), None, None, false, span));
            }
        }
        for (alias, path) in &self.synth_modules {
            imports.push(Import::new(
                path.clone(),
                None,
                Some(alias.clone()),
                false,
                Span::new(1, 1, 0, 0),
            ));
        }
        // A synthesized import names what this file uses and re-exports nothing.
        for synth in imports
            .iter_mut()
            .skip(use_imports)
            .chain(self.hir.imports.iter_mut())
        {
            synth.is_private = true;
        }
        imports.extend(self.ctx.internal_imports());
        imports.append(&mut self.hir.imports);
        self.hir.imports = imports;
        self.hir
    }

    /// Applies `impl Iterator for Owner { type Item = Elem; }` item types to local type
    /// declarations (`#elem` field) and constructors returning `Owner` (`return_types[2]`).
    fn apply_iter_items(&mut self) {
        for (owner, elem_ty) in mem::take(&mut self.iter_items) {
            if let Some(decl) = self
                .type_indices
                .get(&owner)
                .copied()
                .and_then(|idx| self.hir.types.get_mut(idx))
            {
                let has_elem = decl
                    .fields
                    .iter()
                    .any(|field| field.name.as_deref() == Some(ELEM));
                if !has_elem {
                    decl.fields.push(Field::new(
                        Some(ELEM.to_owned()),
                        elem_ty.clone(),
                        decl.span,
                    ));
                }
            }
            for callable in &mut self.hir.callables {
                if callable.return_types.get(1).map(String::as_str) == Some(owner.as_str())
                    && callable.return_types.get(2).map(String::as_str) == Some(owner.as_str())
                    && let Some(slot) = callable.return_types.get_mut(2)
                {
                    slot.clone_from(&elem_ty);
                }
            }
        }
        for (owner, tuple_elems) in mem::take(&mut self.iter_tuple_items) {
            if let Some(decl) = self
                .type_indices
                .get(&owner)
                .copied()
                .and_then(|idx| self.hir.types.get_mut(idx))
            {
                for (idx, elem_ty) in tuple_elems.into_iter().enumerate() {
                    if elem_ty.is_empty() || elem_ty == "#unknown" || elem_ty.ends_with("#generic")
                    {
                        continue;
                    }
                    let field_name = format!("{ELEM}.{idx}");
                    let has_field = decl
                        .fields
                        .iter()
                        .any(|field| field.name.as_deref() == Some(field_name.as_str()));
                    if !has_field {
                        decl.fields
                            .push(Field::new(Some(field_name), elem_ty, decl.span));
                    }
                }
            }
        }
    }

    /// Records that `root` is used as an external path root.
    pub(crate) fn note_external_root(&mut self, root: &str) {
        if !self.ctx.external.contains_key(root) {
            let _: bool = self.synth_roots.insert(root.to_owned());
        }
    }

    /// Encodes the type `name` of the external module `module` (crate root first, as
    /// spelled after expanding `use` aliases): see the module docs.
    pub(crate) fn external_type_text(&mut self, module: &[String], name: &str) -> String {
        let Some(root) = module.first() else {
            return format!("{name}#ext");
        };
        if is_std_root(root) {
            if matches!(module, [_, sub] if sub == "slice") && name == "Iter" {
                let alias = self.external_module_qualifier("core::slice");
                return format!("{alias}.Iter");
            }
            if matches!(module, [_, sub] if sub == "vec") && name == "IntoIter" {
                let alias = self.external_module_qualifier("alloc::vec");
                return format!("{alias}.IntoIter");
            }
            self.note_external_root(root);
            return format!("{root}.{name}#ext");
        }
        if let [_] = module {
            self.note_external_root(root);
            return format!("{root}.{name}");
        }
        let alias = module.join("__");
        drop(self.synth_modules.insert(alias.clone(), module.join("::")));
        format!("{alias}.{name}")
    }

    /// Returns the qualifier of a call into the external module `module` (`core::mem`),
    /// synthesizing an import for it.
    pub(crate) fn external_module_qualifier(&mut self, module: &str) -> String {
        let alias = module.replace("::", "__");
        drop(self.synth_modules.insert(alias.clone(), module.to_owned()));
        alias
    }

    /// Classifies a path prefix, mapping unshadowed std prelude names (`Ord::cmp`,
    /// `String::new`) to the std module that defines them.
    pub(crate) fn resolve_root(&mut self, segments: &[String]) -> PathRoot {
        let root = self.ctx.resolve_path(segments);
        if let PathRoot::Internal(Some(ty)) = &root
            && segments.first() == Some(ty)
            && prelude_module(ty).is_some()
            && !self.ctx.local_types.contains(ty)
            && !self.ctx.is_internal_alias(ty)
        {
            let name = ty.clone();
            self.note_external_root(&name);
            return PathRoot::External(name);
        }
        root
    }

    /// Whether a lowered type string names a type of another crate: [`is_external_text`],
    /// except for this file's inline-`mod` types (`h2_client.sealed_client.Sealed`) and
    /// block-local types (`local.Config`), which are dotted too.
    pub(crate) fn is_external(&self, text: &str) -> bool {
        is_external_text(text) && !self.mod_items.contains(text) && !self.block_items.contains(text)
    }

    /// `name` qualified by the active block path when lowering inside a function/const block
    /// (`local.Config`), otherwise [`Self::mod_qualified`].
    pub(crate) fn block_qualified(&self, name: &str) -> String {
        if self.block_path.is_empty() {
            self.mod_qualified(name)
        } else {
            format!("{}.{name}", self.block_path.join("."))
        }
    }

    /// Resolves a bare type name against active enclosing `block_scopes` (innermost first).
    pub(crate) fn resolve_block_type(&self, word: &str) -> Option<&str> {
        self.block_scopes
            .iter()
            .rev()
            .find_map(|(_, map)| map.get(word).map(String::as_str))
    }

    /// Allocates a unique nested sub-block segment (`b1`, `b2`, ...) for block-local items.
    pub(crate) fn next_block_segment(&mut self) -> String {
        self.block_seq = self.block_seq.saturating_add(1);
        format!("b{}", self.block_seq)
    }

    /// Pre-registers direct `struct`/`enum`/`union`/`type`/`trait` children of `block` using
    /// the current [`Self::block_path`], returning the `short -> qualified` scope map.
    pub(crate) fn collect_block_types(&mut self, block: AstNode<'_>) -> BTreeMap<String, String> {
        let ks = kinds();
        let fs = field_ids();
        let mut map = BTreeMap::new();
        for child in block.named_children() {
            let kind = child.kind_id();
            if (kind == ks.struct_item
                || kind == ks.enum_item
                || kind == ks.union_item
                || kind == ks.type_item
                || kind == ks.trait_item)
                && let Some(name_node) = child.child_by_field_id(fs.name)
            {
                let short = name_node.text(self.src).to_owned();
                let qualified = self.block_qualified(&short);
                let _: bool = self.block_items.insert(qualified.clone());
                drop(map.insert(short, qualified));
            }
        }
        map
    }

    /// `name` qualified by the inline `mod` bodies being lowered (`scalar.iadd` inside
    /// `mod scalar`) when [`collect_mod_items`] named that item through its module;
    /// otherwise unchanged.
    pub(crate) fn mod_qualified(&self, name: &str) -> String {
        if !self.mod_path.is_empty() {
            let qualified = format!("{}.{name}", self.mod_path.join("."));
            if self.mod_items.contains(&qualified) {
                return qualified;
            }
        }
        name.to_owned()
    }

    /// A function's name: qualified by the function body it is declared in
    /// (`insert.assert_failed`) or, for a free function, by its inline `mod` path.
    fn callable_name(&self, (fn_prefix, has_owner): (Option<&str>, bool), short: &str) -> String {
        match fn_prefix {
            Some(prefix) => format!("{prefix}.{short}"),
            None if !has_owner => self.mod_qualified(short),
            None => short.to_owned(),
        }
    }

    /// The qualified name of the inline-`mod` function or type a path names (`scalar::iadd`,
    /// `super::small::mul`, or a bare `iadd` inside `mod small`), when the file declares
    /// it. A path not led by `self`/`super` is looked up from the current module outwards,
    /// as `use super::*` exposes sibling modules.
    pub(crate) fn mod_fn_callee(&self, parents: &[String], name: &str) -> Option<String> {
        let mut base: Vec<&str> = self.mod_path.iter().map(String::as_str).collect();
        let mut rest = parents;
        let mut explicit = false;
        while let Some((first, tail)) = rest.split_first() {
            match first.as_str() {
                "self" => {}
                "super" => {
                    let _: &str = base.pop()?;
                }
                _ => break,
            }
            explicit = true;
            rest = tail;
        }
        if rest.first().is_some_and(|first| first == "crate") {
            return None;
        }
        let tail: Vec<&str> = rest.iter().map(String::as_str).chain([name]).collect();
        let lowest = if explicit || parents.is_empty() {
            base.len()
        } else {
            0
        };
        (lowest..=base.len()).rev().find_map(|depth| {
            let qualified = base
                .get(..depth)?
                .iter()
                .chain(&tail)
                .copied()
                .collect::<Vec<_>>()
                .join(".");
            (qualified.contains('.') && self.mod_items.contains(&qualified)).then_some(qualified)
        })
    }

    /// Records an associated `const` item declared inside an `impl Owner` block as fields on `Owner`.
    fn impl_const_item(&mut self, child: AstNode<'_>, owner: &str, scope: &Scope) {
        let (Some(name_node), Some(ty_node)) = (
            child.child_by_field_id(field_ids().name),
            child.child_by_field_id(field_ids().type_kw),
        ) else {
            return;
        };
        let const_name = name_node.text(self.src);
        let ty = self.lower_type(ty_node, scope);
        let mut fields = Vec::new();
        push_field(const_name, &ty, child.span(), &mut fields);
        for field in fields {
            if !field.type_name.contains('#')
                && !is_std_prefixed(&field.type_name)
                && !field.type_name.is_empty()
            {
                self.assoc_fields.push((owner.to_owned(), field));
            }
        }
    }

    /// Emits file-level bindings for `const` and `static` items.
    fn const_item(&mut self, node: AstNode<'_>, file_span: Span) {
        let (Some(name), Some(ty_node)) = (
            node.child_by_field_id(field_ids().name),
            node.child_by_field_id(field_ids().type_kw),
        ) else {
            return;
        };
        if ty_node.kind_id() == kinds().function_type
            && let Some(target) = node
                .child_by_field_id(field_ids().value)
                .and_then(|value| self.static_fn_item_target(value))
        {
            // RUST-10: `static HOOK: fn() -> i32 = local_helper;` holds that fn item, which
            // `HOOK()` calls.
            self.push_binding(Binding::new(
                name.text(self.src).to_owned(),
                BindingSource::FunctionValue { target },
                None,
                file_span,
                node.span(),
            ));
            return;
        }
        let scope = Scope::default();
        let mut ty = self.lower_type(ty_node, &scope);
        if !ty.text.is_empty()
            && !ty.text.contains(['#', '<', ' '])
            && !is_std_prefixed(&ty.text)
            && prelude_module(&ty.text).is_none()
            && let Some(with_args) = self.bound_args_text(ty_node, &ty.text, &scope)
        {
            ty.text = with_args;
        }
        // Plus the `#elem`, `#key`, `#0..`, and `#err` companions.
        let mut current = Some(&ty);
        let mut binding_name = name.text(self.src).to_owned();
        let mut depth: u8 = 0;
        while let Some(level) = current
            && depth <= ELEM_DEPTH
        {
            self.push_binding(Binding::new(
                binding_name.clone(),
                BindingSource::ExplicitType {
                    type_name: level.text.clone(),
                },
                None,
                file_span,
                node.span(),
            ));
            if let Some(key_ty) = level.map_key.as_deref()
                && !key_ty.text.is_empty()
                && key_ty.text != "#unknown"
            {
                self.push_binding(Binding::new(
                    format!("{binding_name}{KEY}"),
                    BindingSource::ExplicitType {
                        type_name: key_ty.text.clone(),
                    },
                    None,
                    file_span,
                    node.span(),
                ));
            }
            for (tuple_idx, elem_ty) in level.tuple_elems.iter().take(MAX_TUPLE_ELEMS).enumerate() {
                if !elem_ty.text.is_empty() && elem_ty.text != "#unknown" {
                    self.push_binding(Binding::new(
                        format!("{binding_name}#{tuple_idx}"),
                        BindingSource::ExplicitType {
                            type_name: elem_ty.text.clone(),
                        },
                        None,
                        file_span,
                        node.span(),
                    ));
                }
            }
            binding_name.push_str(ELEM);
            current = level.elem.as_deref();
            depth = depth.saturating_add(1);
        }
        if let Some(err_ty) = &ty.err {
            self.push_binding(Binding::new(
                format!("{}{ERR}", name.text(self.src)),
                BindingSource::ExplicitType {
                    type_name: err_ty.clone(),
                },
                None,
                file_span,
                node.span(),
            ));
        }
    }

    /// The callee spelling of a crate-internal fn item a `static`/`const` of fn-pointer type
    /// is initialized with (`local_helper`, `a::helper` -> `self__a.helper` through a
    /// synthesized import of the module), as a call of it would be spelled at file level.
    fn static_fn_item_target(&mut self, value: AstNode<'_>) -> Option<String> {
        let ks = kinds();
        if value.kind_id() == ks.identifier {
            let name = value.text(self.src);
            if is_type_like(name) {
                return None;
            }
            if self.ctx.local_fns.contains(name) {
                return Some(name.to_owned());
            }
            return self
                .ctx
                .is_internal_alias(name)
                .then(|| self.ctx.internal_real_name(name).unwrap_or(name).to_owned());
        }
        if value.kind_id() != ks.scoped_identifier {
            return None;
        }
        let segments = path_segments(value, self.src);
        let (last, parents) = segments.split_last()?;
        if is_type_like(last) {
            return None;
        }
        let spec = self.ctx.module_path_spec(parents, self.in_inline_mod)?;
        Some(format!("{}.{last}", self.external_module_qualifier(&spec)))
    }

    /// Walks top-level, `mod`, `impl` or `trait` items.
    #[expect(
        clippy::too_many_lines,
        clippy::cognitive_complexity,
        reason = "dispatches every Rust item kind in a module or impl container"
    )]
    fn items(&mut self, container: AstNode<'_>, scope: &Scope, in_test_mod: bool) {
        let ks = kinds();
        let mut pending_test = false;
        let mut pending_cfg_test = false;
        let mut pending_macro_use = false;
        let mut pending_macro_export = false;
        let mut pending_no_mangle = false;
        let mut pending_export_name: Option<String> = None;
        let mut pending_path: Option<String> = None;
        let mut pending_derives = Vec::new();

        if scope.owner.is_none() {
            let span = container.span();
            for child in container.named_children() {
                let kind = child.kind_id();
                if kind == ks.const_item || kind == ks.static_item {
                    self.const_item(child, span);
                } else if kind == ks.macro_invocation {
                    self.macro_static_item(child, span);
                } else if kind == ks.expression_statement
                    && let Some(inner) = child.named_child(0)
                    && inner.kind_id() == ks.macro_invocation
                {
                    self.macro_static_item(inner, span);
                } else {
                    // Other top-level items do not declare file-scope bindings.
                }
            }
        }

        let mut attr_start = None;
        for child in container.named_children() {
            let kind = child.kind_id();
            if kind == ks.line_comment || kind == ks.block_comment {
                // A comment between an item's attributes and the item (`#[test]` then
                // `// note`) belongs to neither.
                continue;
            }
            if kind == ks.attribute_item {
                attr_start = attr_start.or_else(|| Some(child.span()));
                let text = child.text(self.src);
                if is_cfg_test_attr(text) {
                    pending_cfg_test = true;
                }
                if text.contains("test]") || text.contains("::test") {
                    pending_test = true;
                }
                pending_macro_use |= text.contains("macro_use");
                pending_macro_export |= text.contains("macro_export");
                pending_no_mangle |= is_no_mangle_attr(text);
                if let Some(exported) = extract_attr_string_value(text, "export_name") {
                    pending_export_name = Some(exported);
                }
                if text.contains("path =") || text.contains("path=") {
                    pending_path = Some(text.split('"').nth(1).unwrap_or_default().to_owned());
                }
                extract_derive_paths(text, &mut pending_derives);
                continue;
            }
            self.attr_start = attr_start.take();
            let item_is_test = in_test_mod || pending_test || pending_cfg_test;
            let mod_is_test = in_test_mod || pending_cfg_test;
            let macro_use = mem::take(&mut pending_macro_use);
            let macro_export = mem::take(&mut pending_macro_export);
            let item_no_mangle = mem::take(&mut pending_no_mangle);
            let item_export_name = mem::take(&mut pending_export_name);
            let path_attr = mem::take(&mut pending_path);
            let has_path = path_attr.is_some();
            let derives = mem::take(&mut pending_derives);
            pending_test = false;
            pending_cfg_test = false;

            if kind == ks.struct_item || kind == ks.union_item {
                self.struct_item(child, scope, &derives);
            } else if kind == ks.enum_item {
                self.enum_item(child, scope, &derives);
            } else if kind == ks.trait_item {
                self.trait_item(child, scope, mod_is_test);
            } else if kind == ks.type_item && scope.owner.is_none() {
                self.type_alias(child, scope);
            } else if kind == ks.impl_item {
                self.impl_item(child, mod_is_test);
            } else if kind == ks.const_item
                && let Some(owner) = scope.owner.as_deref()
                && !scope.trait_decl
                && !scope.blanket_impl
            {
                self.impl_const_item(child, owner, scope);
            } else if kind == ks.function_item {
                let fn_scope = Scope {
                    is_test: item_is_test,
                    is_c_exported: scope.owner.is_none()
                        && (item_no_mangle || item_export_name.is_some()),
                    c_abi_export: if scope.owner.is_none() {
                        item_export_name
                    } else {
                        None
                    },
                    ..scope.clone()
                };
                self.function(child, &fn_scope);
            } else if kind == ks.function_signature_item && scope.trait_decl {
                // A required trait method: a bodyless call target that dispatches to the
                // implementations.
                let fn_scope = Scope {
                    is_test: item_is_test,
                    ..scope.clone()
                };
                self.function(child, &fn_scope);
            } else if kind == ks.const_item || kind == ks.static_item {
                // `const _: () = { struct S; impl Tr for S { .. } };`
                if let Some(value) = child.child_by_field_id(field_ids().value)
                    && value.kind_id() == ks.block
                {
                    let seg = format!("_#L{}", child.span().start_line);
                    self.block_path.push(seg);
                    let scope_map = self.collect_block_types(value);
                    self.block_scopes.push((value.span(), scope_map));
                    self.items(value, &Scope::default(), mod_is_test);
                    drop(self.block_scopes.pop());
                    drop(self.block_path.pop());
                }
            } else if kind == ks.mod_item {
                let name = child
                    .child_by_field_id(field_ids().name)
                    .map_or_default(|name_node| name_node.text(self.src).to_owned());
                let body = child.child_by_field_id(field_ids().body);
                // Where macros are in textual scope. An out-of-line module's file is
                // unknown under a `#[path]` or inside an inline module.
                if body.is_some() || !(has_path || self.in_inline_mod) {
                    let proto_package =
                        body.and_then(|inline_body| include_proto_package(inline_body, self.src));
                    self.hir.mod_decls.push(
                        ModDecl::new(name.clone(), body.is_some(), macro_use, child.span())
                            .with_include_proto(proto_package)
                            .with_cfg_test(mod_is_test),
                    );
                } else {
                    // A module whose file its name alone does not give: recorded under the
                    // path that does ([`MOD_AT_PATH`], [`MOD_NESTED`]), a name no path
                    // spells, so that the file of a test-only one is test code as any other
                    // `#[cfg(test)] mod name;`'s is, and one also compiled outside tests is
                    // known to be.
                    let located = match &path_attr {
                        Some(written) if !self.in_inline_mod && !written.is_empty() => {
                            Some(format!("{MOD_AT_PATH}{written}"))
                        }
                        None => Some(format!("{MOD_NESTED}{}/{name}", self.mod_path.join("/"))),
                        Some(_) => None,
                    };
                    if let Some(spec) = located {
                        self.hir.mod_decls.push(
                            ModDecl::new(spec, false, false, child.span())
                                .with_cfg_test(mod_is_test),
                        );
                    }
                }
                if let Some(inline_body) = body {
                    let outer = mem::replace(&mut self.in_inline_mod, true);
                    let outer_mod = self.ctx.current_mod.replace(child.span());
                    self.mod_path.push(name);
                    self.items(inline_body, &Scope::default(), mod_is_test);
                    drop(self.mod_path.pop());
                    self.ctx.current_mod = outer_mod;
                    self.in_inline_mod = outer;
                }
            } else if scope.owner.is_none() {
                self.module_fallback_item(child, item_is_test, macro_export);
            } else {
                // Other items do not lower directly here.
            }
        }
    }

    /// Lowers module-level macro definitions, macro-declared types, and trait aliases.
    fn module_fallback_item(&mut self, child: AstNode<'_>, item_is_test: bool, macro_export: bool) {
        let ks = kinds();
        let kind = child.kind_id();
        if kind == ks.macro_definition {
            self.macro_rules(child, item_is_test, macro_export);
        } else if kind == ks.macro_invocation {
            self.macro_type_decls(child);
        } else if child.is_error() {
            self.trait_alias_item(child);
        } else {
            // Other module-level items do not lower directly here.
        }
    }

    /// Emits `TypeDecl`s for `struct`/`enum` declarations inside item-level macro invocations.
    fn macro_type_decls(&mut self, node: AstNode<'_>) {
        for (is_enum, name) in macro_declared_types(node, self.src) {
            let qualified = self.block_qualified(&name);
            if !self.type_indices.contains_key(&qualified) {
                let ty_kind = if is_enum {
                    TypeKind::Enum
                } else {
                    TypeKind::Struct
                };
                self.push_type(TypeDecl::new(
                    qualified,
                    ty_kind,
                    Vec::new(),
                    Vec::new(),
                    Vec::new(),
                    None,
                    node.span(),
                ));
            }
        }
    }

    /// Emits a `TypeKind::Interface` declaration for a Rust trait alias (`pub trait A = B + C;`).
    fn trait_alias_item(&mut self, node: AstNode<'_>) {
        let Some((name, bound_paths)) = parse_trait_alias(node.text(self.src)) else {
            return;
        };
        let qualified = self.block_qualified(&name);
        if self.type_indices.contains_key(&qualified) {
            return;
        }
        let node_span = node.span();
        let mut fields = Vec::new();
        for bound_path in &bound_paths {
            if let Some(trait_text) = self.lower_derive_trait(bound_path)
                && !fields.iter().any(|existing: &Field| {
                    existing.name.is_none() && existing.type_name == trait_text
                })
            {
                fields.push(Field::new(None, trait_text, node_span));
            }
        }
        if node.text(self.src).trim_start().starts_with("pub") {
            let _: bool = self.pub_traits.insert(qualified.clone());
        }
        self.push_type(TypeDecl::new(
            qualified,
            TypeKind::Interface,
            Vec::new(),
            fields,
            Vec::new(),
            None,
            node_span,
        ));
    }

    /// Returns `true` when `text` is a foreign `Serialize`/`Deserialize` supertype (e.g.
    /// `serde.Serialize`) rather than a workspace trait.
    fn is_foreign_serde_supertype(&self, text: &str) -> bool {
        let short = text.rsplit('.').next().unwrap_or(text);
        matches!(short, "Serialize" | "Deserialize") && self.is_external(text)
    }

    /// Returns `true` when `text` should NOT be emitted as a fallback supertype on a type or
    /// trait: empty, `#`-tagged, stdlib marker/derive traits not declared in the workspace, or
    /// foreign `serde::Serialize`/`Deserialize`.
    fn is_filtered_supertype(&self, text: &str) -> bool {
        if text.is_empty() || text.contains('#') || self.is_foreign_serde_supertype(text) {
            return true;
        }
        let short = text.rsplit('.').next().unwrap_or(text);
        let is_local_or_internal =
            self.ctx.local_types.contains(short) || self.ctx.is_internal_alias(short);
        if is_marker_bound(short) && !is_local_or_internal {
            return true;
        }
        is_std_prefixed(text)
    }

    /// Lowers a `#[derive(...)]` trait path into a supertype string when it is a non-marker,
    /// non-stdlib, non-foreign-serde trait.
    fn lower_derive_trait(&mut self, derive_path: &str) -> Option<String> {
        let segments: Vec<String> = derive_path
            .split("::")
            .filter(|seg| !seg.is_empty())
            .map(str::to_owned)
            .collect();
        let (raw_last, parents) = segments.split_last()?;
        // Unconstrained-generic derive macros follow the `Trait_` convention (`Clone_`,
        // `Copy_`, `Eq_`, `Dupe_`): they implement `Trait`, not a separate trait `Trait_`.
        let last_owned;
        let last: &String = if let Some(stripped) = raw_last.strip_suffix('_')
            && !stripped.is_empty()
            && !self.ctx.local_types.contains(raw_last)
        {
            last_owned = stripped.to_owned();
            &last_owned
        } else {
            raw_last
        };
        let is_local_or_internal =
            self.ctx.local_types.contains(last) || self.ctx.is_internal_alias(last);
        if is_marker_bound(last) && !is_local_or_internal {
            return None;
        }
        let text = if parents.is_empty() {
            if let Some((real, module)) = self
                .ctx
                .external
                .get(raw_last)
                .and_then(|full| full.split_last())
                .map(|(real, module)| (real.clone(), module.to_vec()))
            {
                if module.first().is_some_and(|root| is_std_root(root)) {
                    return None;
                }
                let target_name = real
                    .strip_suffix('_')
                    .filter(|stripped| !stripped.is_empty())
                    .unwrap_or(&real);
                self.external_type_text(&module, target_name)
            } else {
                let real = self
                    .ctx
                    .internal_real_name(last)
                    .map(str::to_owned)
                    .or_else(|| self.mod_fn_callee(&[], last))
                    .unwrap_or_else(|| last.clone());
                if prelude_module(&real).is_some()
                    && !self.ctx.local_types.contains(&real)
                    && !self.ctx.is_internal_alias(&real)
                {
                    return None;
                }
                real
            }
        } else {
            match self.ctx.resolve_path(parents) {
                PathRoot::External(root) => {
                    if is_std_root(&root) {
                        return None;
                    }
                    let expanded = self.ctx.expand_external(parents);
                    if expanded.first().is_some_and(|first| is_std_root(first)) {
                        return None;
                    }
                    self.external_type_text(&expanded, last)
                }
                PathRoot::Internal(_) => self.mod_fn_callee(parents, last).unwrap_or_else(|| {
                    self.ctx
                        .module_path_spec(parents, self.in_inline_mod)
                        .map_or_else(
                            || last.clone(),
                            |spec| self.module_call_callee(&spec, last, Span::new(1, 1, 0, 0)),
                        )
                }),
                PathRoot::SelfType | PathRoot::Unknown => return None,
            }
        };
        let raw_short = text.rsplit('.').next().unwrap_or(&text);
        let short = raw_short.strip_suffix("#ext").unwrap_or(raw_short);
        if self.is_external(&text) && is_external_std_derive(short) {
            return None;
        }
        (!self.is_filtered_supertype(&text)).then_some(text)
    }

    /// Appends non-marker derived traits from `derives` as supertype fields on a type.
    fn push_derived_traits(&mut self, derives: &[String], span: Span, fields: &mut Vec<Field>) {
        for derive_path in derives {
            if let Some(trait_text) = self.lower_derive_trait(derive_path)
                && !fields
                    .iter()
                    .any(|existing| existing.name.is_none() && existing.type_name == trait_text)
            {
                fields.push(Field::new(None, trait_text, span));
            }
        }
    }

    /// Extracts a `struct_item` (named or tuple fields).
    fn struct_item(&mut self, node: AstNode<'_>, outer: &Scope, derives: &[String]) {
        let fs = field_ids();
        let (Some(name), body_opt) = two_fields(node, fs.name, fs.body) else {
            return;
        };
        let name_text = self.block_qualified(name.text(self.src));
        if !self.block_path.is_empty() {
            let _: bool = self.block_items.insert(name_text.clone());
        }
        let mut scope = self.generic_scope(node, outer, Some(&name_text));
        self.name_unbound_params(&mut scope);
        let mut fields = Vec::new();
        if let Some(body) = body_opt {
            self.field_list(body, "", &scope, &mut fields);
            self.note_field_signatures((&name_text, node), body, "", &scope);
            if !self.block_path.is_empty() {
                self.record_block_struct_fields(&name_text, body, &scope);
            }
        }
        let node_span = node.span();
        self.push_derived_traits(derives, node_span, &mut fields);
        self.push_type(TypeDecl::new(
            name_text,
            TypeKind::Struct,
            type_param_names(node, self.src),
            fields,
            Vec::new(),
            None,
            node_span,
        ));
    }

    /// Types fields of an unbounded type parameter of a struct or enum as the bare
    /// parameter (`f: F` is `F`), which the core substitutes with the argument of the
    /// receiver's type (`self: Map<Parser>`). A parameter that shares its name with a type
    /// this file declares or imports keeps its `#generic` marker, so it never resolves to
    /// that type. Under a crate glob import (`use super::*`) any name may be a crate type,
    /// so only the conventional parameter names (`I`, `CB`, `P1`) are named.
    fn name_unbound_params(&self, scope: &mut Scope) {
        for (param, bound) in &mut scope.generics {
            if bound.is_none()
                && (!self.ctx.has_internal_glob || is_conventional_param(param))
                && !self.ctx.local_types.contains(param)
                && !self.ctx.is_internal_alias(param)
                && !self.ctx.external.contains_key(param)
            {
                *bound = Some(param.clone());
            }
        }
    }

    /// Lowers a `field_declaration_list` or `ordered_field_declaration_list` into fields
    /// named `<prefix><name>` (or `<prefix><index>` for positional fields).
    fn field_list(&mut self, body: AstNode<'_>, prefix: &str, scope: &Scope, out: &mut Vec<Field>) {
        let ks = kinds();
        let mut position: u32 = 0;
        for child in body.named_children() {
            let kind = child.kind_id();
            if kind == ks.field_declaration {
                let fs = field_ids();
                let (Some(field_name), Some(ty_node)) = two_fields(child, fs.name, fs.type_kw)
                else {
                    continue;
                };
                let mut ty = self.lower_type(ty_node, scope);
                if !ty.text.is_empty()
                    && !ty.text.contains(['#', '<', ' '])
                    && !is_std_prefixed(&ty.text)
                    && prelude_module(&ty.text).is_none()
                    && let Some(with_args) = self.bound_args_text(ty_node, &ty.text, scope)
                {
                    ty.text = with_args;
                }
                let full = format!("{prefix}{}", field_name.text(self.src));
                push_field(&full, &ty, child.span(), out);
            } else if kind == ks.visibility_modifier
                || kind == ks.attribute_item
                || kind == ks.line_comment
                || kind == ks.block_comment
            {
                // Skip non-field children.
            } else {
                let mut ty = self.lower_type(child, scope);
                if !ty.text.is_empty()
                    && !ty.text.contains(['#', '<', ' '])
                    && !is_std_prefixed(&ty.text)
                    && prelude_module(&ty.text).is_none()
                    && let Some(with_args) = self.bound_args_text(child, &ty.text, scope)
                {
                    ty.text = with_args;
                }
                let full = format!("{prefix}{position}");
                push_field(&full, &ty, child.span(), out);
                position = position.saturating_add(1);
            }
        }
    }

    /// Extracts an `enum_item`; variant payloads become `Variant#<index|name>` fields.
    fn enum_item(&mut self, node: AstNode<'_>, outer: &Scope, derives: &[String]) {
        let fs = field_ids();
        let (Some(name), body_opt) = two_fields(node, fs.name, fs.body) else {
            return;
        };
        let name_text = self.block_qualified(name.text(self.src));
        if !self.block_path.is_empty() {
            let _: bool = self.block_items.insert(name_text.clone());
        }
        let mut scope = self.generic_scope(node, outer, Some(&name_text));
        self.name_unbound_params(&mut scope);
        let mut fields = Vec::new();
        let variant_kind = kinds().enum_variant;
        if let Some(body) = body_opt {
            for variant in body.named_children() {
                if variant.kind_id() == variant_kind
                    && let (Some(variant_name), Some(payload)) =
                        two_fields(variant, fs.name, fs.body)
                {
                    let prefix = format!("{}#", variant_name.text(self.src));
                    self.field_list(payload, &prefix, &scope, &mut fields);
                    self.note_field_signatures((&name_text, node), payload, &prefix, &scope);
                }
            }
        }
        let node_span = node.span();
        self.push_derived_traits(derives, node_span, &mut fields);
        self.push_type(TypeDecl::new(
            name_text,
            TypeKind::Enum,
            type_param_names(node, self.src),
            fields,
            Vec::new(),
            None,
            node_span,
        ));
    }

    /// Extracts a `trait_item`: required methods, supertraits, and default methods.
    #[expect(
        clippy::too_many_lines,
        reason = "collects supertraits, associated bounds, method signatures, and default bodies"
    )]
    fn trait_item(&mut self, node: AstNode<'_>, outer: &Scope, is_test: bool) {
        let Some(name) = node.child_by_field_id(field_ids().name) else {
            return;
        };
        let ks = kinds();
        let name_text = self.block_qualified(name.text(self.src));
        if !self.block_path.is_empty() {
            let _: bool = self.block_items.insert(name_text.clone());
        }
        let mut scope = self.generic_scope(node, outer, Some(&name_text));
        scope.owner = Some(name_text.clone());
        scope.self_text = Some(name_text.clone());
        scope.in_trait = true;
        scope.trait_decl = true;

        let mut fields = Vec::new();
        if let Some(bounds) = node.child_by_field_id(field_ids().bounds) {
            for_each_named_child(bounds, |bound| {
                if bound.kind_id() != ks.lifetime && bound.kind_id() != ks.removed_trait_bound {
                    let ty = self.lower_type(bound, &scope);
                    let is_local =
                        !self.is_external(&ty.text) && !self.is_filtered_supertype(&ty.text);
                    if is_local {
                        fields.push(Field::new(None, ty.text, bound.span()));
                    }
                }
            });
        }
        if fields.is_empty()
            && node.has_error()
            && let Some((_, bound_paths)) = parse_trait_alias(node.text(self.src))
        {
            for bound_path in &bound_paths {
                if let Some(trait_text) = self.lower_derive_trait(bound_path)
                    && !fields.iter().any(|existing: &Field| {
                        existing.name.is_none() && existing.type_name == trait_text
                    })
                {
                    fields.push(Field::new(None, trait_text, node.span()));
                }
            }
        }
        self.inherit_supertrait_assocs(&name_text, &mut fields, &mut scope, node.span());

        let mut methods = Vec::new();
        let mut method_sigs = Vec::new();
        if let Some(body) = node.child_by_field_id(field_ids().body) {
            // Collect bounded associated types (`type Iter: ParallelIterator;` or
            // `type Ref<'a>: Deref<Target = T>;`) first so method signatures and default
            // bodies resolve `Self::Iter` / `Self::Ref`.
            for child in body.named_children() {
                if let Some((assoc_name, assoc_bounds)) = self.assoc_type_bounds(child, &scope) {
                    if let Some(first_bound) = assoc_bounds.first() {
                        drop(
                            scope.assoc_bounds.insert(
                                ("Self".to_owned(), assoc_name.clone()),
                                first_bound.clone(),
                            ),
                        );
                        fields.push(Field::new(
                            Some(format!("#assoc.{assoc_name}")),
                            first_bound.clone(),
                            child.span(),
                        ));
                    }
                    drop(
                        self.trait_assoc_bounds
                            .insert((name_text.clone(), assoc_name), assoc_bounds),
                    );
                } else if let Some((assoc_name, target)) = self.assoc_deref_target(child, &scope) {
                    drop(
                        scope
                            .assoc_bounds
                            .insert(("Self".to_owned(), assoc_name), target),
                    );
                } else if let Some((assoc_name, elem)) = self.assoc_index_output(child, &scope) {
                    fields.push(Field::new(
                        Some(format!("#assoc.{assoc_name}")),
                        format!("slice<{elem}>"),
                        child.span(),
                    ));
                    drop(
                        self.trait_assoc_elems
                            .insert((name_text.clone(), assoc_name), elem),
                    );
                } else if child.kind_id() == ks.const_item
                    && let (Some(const_name), Some(ty_node)) =
                        two_fields(child, field_ids().name, field_ids().type_kw)
                {
                    let ty = self.lower_type(ty_node, &scope);
                    push_field(const_name.text(self.src), &ty, child.span(), &mut fields);
                } else {
                    // Other trait items do not define bounded associated types or constants.
                }
            }
            for child in body.named_children() {
                if child.kind_id() == ks.function_signature_item
                    && let Some(fn_name) = child.child_by_field_id(field_ids().name)
                {
                    let method = fn_name.text(self.src).to_owned();
                    let arity = child
                        .child_by_field_id(field_ids().parameters)
                        .map_or(0, |list| {
                            list.named_children()
                                .filter(|param| {
                                    param.kind_id() == ks.parameter
                                        && !is_self_param(*param, self.src)
                                })
                                .count()
                        });
                    let returns = self.return_types(child, &scope);
                    method_sigs.push(
                        MethodSig::new(method.clone(), vec![ERASED_PARAM.to_owned(); arity])
                            .with_return_types(returns),
                    );
                    methods.push(method);
                }
            }
        }

        if has_visibility(node)
            && node
                .child_by_field_id(field_ids().body)
                .is_some_and(|body| {
                    body.named_children()
                        .any(|child| child.kind_id() == ks.function_item)
                })
        {
            let _: bool = self.pub_traits.insert(name_text.clone());
        }
        self.push_type(
            TypeDecl::new(
                name_text,
                TypeKind::Interface,
                type_param_names(node, self.src),
                fields,
                methods,
                None,
                node.span(),
            )
            .with_method_sigs(method_sigs),
        );

        if let Some(body) = node.child_by_field_id(field_ids().body) {
            scope.is_test = is_test;
            self.items(body, &scope, is_test);
        }
    }

    /// Inherits `#assoc.<Name>` bounds from supertraits already declared in this file
    /// (`trait UnindexedConsumer<I>: Consumer<I>` inherits `type Reducer: Reducer<_>`).
    fn inherit_supertrait_assocs(
        &mut self,
        trait_name: &str,
        fields: &mut Vec<Field>,
        scope: &mut Scope,
        span: Span,
    ) {
        let super_names: Vec<String> = fields
            .iter()
            .filter(|field| field.name.is_none())
            .map(|field| field.type_name.clone())
            .collect();
        let mut inherited = Vec::new();
        for super_name in &super_names {
            if let Some(super_decl) = self
                .hir
                .types
                .iter()
                .find(|decl| decl.kind == TypeKind::Interface && decl.name == *super_name)
            {
                for field in &super_decl.fields {
                    if let Some(assoc_name) = field
                        .name
                        .as_deref()
                        .and_then(|field_name| field_name.strip_prefix("#assoc."))
                    {
                        let all_bounds = self
                            .trait_assoc_bounds
                            .get(&(super_name.clone(), assoc_name.to_owned()))
                            .cloned()
                            .unwrap_or_else(|| vec![field.type_name.clone()]);
                        inherited.push((
                            assoc_name.to_owned(),
                            field.type_name.clone(),
                            all_bounds,
                        ));
                    }
                }
            }
        }
        for (assoc_name, bound_ty, all_bounds) in inherited {
            let _: &mut String = scope
                .assoc_bounds
                .entry(("Self".to_owned(), assoc_name.clone()))
                .or_insert_with(|| bound_ty.clone());
            let _: &mut Vec<String> = self
                .trait_assoc_bounds
                .entry((trait_name.to_owned(), assoc_name.clone()))
                .or_insert(all_bounds);
            fields.push(Field::new(
                Some(format!("#assoc.{assoc_name}")),
                bound_ty,
                span,
            ));
        }
    }

    /// Extracts a `type_item` alias (`type Foo = Bar;`).
    fn type_alias(&mut self, node: AstNode<'_>, outer: &Scope) {
        let fs = field_ids();
        let (Some(name), ty_node) = two_fields(node, fs.name, fs.type_kw) else {
            return;
        };
        let scope = self.generic_scope(node, outer, None);
        let lowered = ty_node.map(|tn| self.lower_type(tn, &scope));
        let qualified_name = self.block_qualified(name.text(self.src));
        if !self.block_path.is_empty() {
            let _: bool = self.block_items.insert(qualified_name.clone());
        }
        if let Some(target) = ty_node {
            self.note_alias_signature((&qualified_name, node), target, &scope);
        }
        let err_type = ty_node.and_then(|tn| self.result_err_type(tn, &scope, false));
        let node_span = node.span();
        // `type Result<T> = result::Result<T, Error>` depends on `Error`: the crate types
        // named inside the target are fields of the alias.
        let mut fields = Vec::new();
        let mut seen: BTreeSet<String> = BTreeSet::new();
        if let Some(err_ty) = err_type
            && !err_ty.is_empty()
            && err_ty != "#unknown"
        {
            fields.push(Field::new(Some(ERR.to_owned()), err_ty.clone(), node_span));
            let _: bool = seen.insert(err_ty);
        }
        let type_params = type_param_names(node, self.src);
        if let Some(ty) = &lowered {
            if let Some(elem) = ty.elem.as_deref()
                && !elem.text.is_empty()
                && !elem.text.contains('#')
            {
                fields.push(Field::new(
                    Some(ELEM.to_owned()),
                    elem.text.clone(),
                    node_span,
                ));
                let _: bool = seen.insert(elem.text.clone());
                // For a concrete alias of a same-file single-param generic struct
                // (`type SyntaxObject = RawSyntaxObject<TokenType<InternedString>>`),
                // instantiate the struct's type-parameter fields with the concrete argument.
                if type_params.is_empty() {
                    self.instantiate_alias_generic_fields(&ty.text, elem, node_span, &mut fields);
                }
            }
            for (ref_idx, reference) in ty.refs.iter().enumerate() {
                if *reference != ty.text && seen.insert(reference.clone()) {
                    fields.push(Field::new(
                        Some(format!("#ref{ref_idx}")),
                        reference.clone(),
                        node_span,
                    ));
                }
            }
        }
        let alias_target = lowered.map(|ty| {
            // Peel outer std smart-pointer wrappers from `alias_target` (`type Foo<T> =
            // Rc<RefCell<T>>` -> `RefCell`) so index-level alias chains resolve cleanly.
            let mut raw_target = ty.text.as_str();
            while let Some(open) = raw_target.find('<')
                && raw_target.ends_with('>')
                && matches!(raw_target.get(..open), Some("Arc" | "Rc" | "Box" | "Pin"))
                && let Some(inner) =
                    raw_target.get(open.saturating_add(1)..raw_target.len().saturating_sub(1))
            {
                raw_target = inner;
            }
            let target_text = raw_target.to_owned();
            if let Some(param) = target_text.strip_suffix("#generic")
                && type_params.iter().any(|tp| tp == param)
            {
                param.to_owned()
            } else {
                // For a concrete alias of a same-file generic alias (`type AstExprP<P> =
                // Spanned<ExprP<P>>; type AstExpr = AstExprP<NoPayload>;`), resolve through
                // the intermediate alias so callers see `Spanned<ExprP>` directly.
                if type_params.is_empty()
                    && let Some(resolved) = self.resolve_same_file_alias_target(&target_text)
                {
                    return resolved;
                }
                if !target_text.is_empty()
                    && !target_text.contains(['#', '<', ' '])
                    && !is_std_prefixed(&target_text)
                    && (prelude_module(&target_text).is_none()
                        || self.ctx.local_types.contains(&target_text)
                        || self.ctx.is_internal_alias(&target_text))
                    && let Some(rhs) = ty_node
                    && let Some(with_args) = self.bound_args_text(rhs, &target_text, &scope)
                {
                    return with_args;
                }
                target_text
            }
        });
        self.push_type(TypeDecl::new(
            qualified_name,
            TypeKind::Alias,
            type_params,
            fields,
            Vec::new(),
            alias_target,
            node_span,
        ));
    }

    /// Records field `RTy`s for a block-local struct so intra-block inference resolves them
    /// without polluting file-level `Decls`.
    fn record_block_struct_fields(&mut self, owner: &str, body: AstNode<'_>, scope: &Scope) {
        let ks = kinds();
        let fs = field_ids();
        let mut pos: u32 = 0;
        for child in body.named_children() {
            let kind = child.kind_id();
            if kind == ks.field_declaration {
                if let (Some(field_name), Some(ty_node)) = two_fields(child, fs.name, fs.type_kw) {
                    let ty = self.rty_type(ty_node, scope, None);
                    drop(self.block_decls.insert(
                        (owner.to_owned(), field_name.text(self.src).to_owned()),
                        Some(ty),
                    ));
                }
            } else if !(kind == ks.visibility_modifier
                || kind == ks.attribute_item
                || kind == ks.line_comment
                || kind == ks.block_comment)
            {
                let ty = self.rty_type(child, scope, None);
                drop(
                    self.block_decls
                        .insert((owner.to_owned(), pos.to_string()), Some(ty)),
                );
                pos = pos.saturating_add(1);
            } else {
                // Non-field child.
            }
        }
    }

    /// When a concrete alias (`type Concrete = GenericAlias<Arg>;`) targets a same-file
    /// generic alias whose own `alias_target` carries concrete type arguments (`Wrapper<Inner>`),
    /// returns that target directly so callers inherit the concrete wrapper arguments.
    fn resolve_same_file_alias_target(&self, target_name: &str) -> Option<String> {
        let decl = self.hir.types.iter().find(|decl| {
            decl.kind == TypeKind::Alias && decl.name == target_name && !decl.type_params.is_empty()
        })?;
        let target = decl.alias_target.as_deref()?;
        (target.contains('<') && !target.contains('#')).then(|| target.to_owned())
    }

    /// Instantiates generic-parameter fields of a same-file generic struct for a concrete
    /// `type Alias = GenericStruct<Arg>` declaration (`RawSyntaxObject<TokenType<InternedString>>`).
    fn instantiate_alias_generic_fields(
        &self,
        target_name: &str,
        arg_ty: &Ty,
        span: Span,
        fields: &mut Vec<Field>,
    ) {
        let Some(target_decl) = self.hir.types.iter().find(|decl| {
            decl.name == target_name && decl.kind == TypeKind::Struct && decl.type_params.len() == 1
        }) else {
            return;
        };
        let Some(param_name) = target_decl.type_params.first() else {
            return;
        };
        let generic_marker = format!("{param_name}#generic");
        let existing_names: BTreeSet<String> = fields
            .iter()
            .filter_map(|field| field.name.clone())
            .collect();
        let instantiated = if let Some(inner) = arg_ty.elem.as_deref()
            && !arg_ty.text.is_empty()
            && !arg_ty.text.contains(['#', '<', ' '])
            && !self.is_external(&arg_ty.text)
            && !inner.text.is_empty()
            && !inner.text.contains(['#', '<', ' '])
            && !self.is_external(&inner.text)
        {
            let mut copy = arg_ty.clone();
            copy.text = format!("{}<{}>", arg_ty.text, inner.text);
            Some(copy)
        } else {
            None
        };
        let effective_arg = instantiated.as_ref().unwrap_or(arg_ty);
        for field in &target_decl.fields {
            let Some(field_name) = field.name.as_deref() else {
                continue;
            };
            if field_name.starts_with('#') || existing_names.contains(field_name) {
                continue;
            }
            if field.type_name == *param_name || field.type_name == generic_marker {
                push_field(field_name, effective_arg, span, fields);
            }
        }
    }

    /// Extracts methods inside an `impl` block (inherent, trait, or blanket impl).
    #[expect(
        clippy::too_many_lines,
        reason = "resolves impl owner, generic scope, trait impl, and associated items in one pass"
    )]
    fn impl_item(&mut self, node: AstNode<'_>, is_test: bool) {
        let Some(mut info) = impl_owner(node, self.src) else {
            return;
        };
        let fs = field_ids();
        let (impl_type_node, impl_trait_node, impl_body_node) =
            three_fields(node, fs.type_kw, fs.trait_kw, fs.body);
        // `impl Sink for UTF8` inside `mod sinks` is on that module's `sinks.UTF8`; inside a
        // fn/const block, a bare single-segment name declared in that block resolves to `fn.Type`
        // (never qualifying `crate::Foo` or external/file-level types).
        if !self.block_path.is_empty()
            && info.blanket_param.is_none()
            && impl_type_node.is_some_and(|ty_node| {
                let segs = path_segments(peel_impl_type(ty_node, self.src, &[]), self.src);
                segs.len() == 1
            })
            && let Some(qualified) = self.resolve_block_type(&info.owner).map(str::to_owned)
        {
            info.owner = qualified;
        } else {
            info.owner = self.mod_qualified(&info.owner);
        }
        let mut scope = self.generic_scope(node, &Scope::default(), None);
        scope.owner_is_ref = info.owner_is_ref;
        let mut raw_impl_owner: Option<String> = None;
        let self_text = match info.blanket_param.as_deref() {
            Some(param) => scope
                .generics
                .get(param)
                .cloned()
                .flatten()
                .unwrap_or_else(|| info.owner.clone()),
            // `Self` of an impl on a foreign type (`impl AsDisplay for Path`) or a module-qualified
            // type whose short name collides with a local type/trait (`impl Foo for sub::Foo`)
            // preserves its lowered path so `self` resolves to the target type rather than local.
            None => impl_type_node
                .map(|ty_node| self.lower_type(ty_node, &scope).text)
                .filter(|text| {
                    self.is_external(text)
                        || (text.contains("::") && self.ctx.local_types.contains(&info.owner))
                })
                .unwrap_or_else(|| {
                    info.owner
                        .strip_prefix("dyn ")
                        .unwrap_or(&info.owner)
                        .to_owned()
                }),
        };
        let normalized_self = normalize_impl_owner_path(&self_text);
        let matches_hir_qualified = self
            .hir
            .types
            .iter()
            .any(|decl| decl.name == normalized_self);
        if info.blanket_param.is_none()
            && self_text.contains("::")
            && !self.is_external(&self_text)
            && (matches_hir_qualified
                || (self.ctx.local_types.contains(&info.owner)
                    && impl_trait_node
                        .is_some_and(|tr| path_segments(tr, self.src).last() == Some(&info.owner))))
        {
            raw_impl_owner = Some(self_text.clone());
            info.owner = normalized_self;
        }
        // RUST-6: `impl Describe for crate::a::Config` in a file that imports another
        // `Config` (`use crate::b::Config`): the bare name would mean the import, so the
        // owner keeps the path the impl names (normalized `a.Config` for node IDs).
        let impl_path = impl_type_node
            .map(|ty_node| self.lower_type(ty_node, &scope).text)
            .filter(|text| {
                text.contains("::")
                    && text.split('<').next().unwrap_or(text).rsplit("::").next()
                        == Some(info.owner.as_str())
                    && !self.is_external(text)
            });
        if info.blanket_param.is_none()
            && let Some(path) = impl_path
            && !self.ctx.local_types.contains(&info.owner)
            && self.ctx.is_internal_alias(&info.owner)
        {
            let raw = path.split('<').next().unwrap_or(&path);
            raw_impl_owner = Some(raw.to_owned());
            info.owner = normalize_impl_owner_path(raw);
        }
        scope.owner = Some(info.owner.clone());
        if info.blanket_param.is_none()
            && let Some(ty_node) = impl_type_node
        {
            if !is_std_prefixed(&self_text) {
                scope.self_value = self.bound_args_text(ty_node, &self_text, &scope);
            }
            if scope.self_value.is_none() && info.owner.starts_with("dyn ") {
                scope.self_value = Some(self_text.clone());
            }
            let target_ty = self.lower_type(ty_node, &scope);
            if let Some(elem) = target_ty
                .elem
                .as_deref()
                .map(|inner| inner.text.clone())
                .filter(|text| !text.is_empty() && text != "#unknown")
            {
                scope.self_elem = Some(elem);
            }
            if let Some(err) = target_ty
                .err
                .filter(|text| !text.is_empty() && text != "#unknown")
            {
                scope.self_err = Some(err);
            }
            scope.self_tuple_elems = target_ty
                .tuple_elems
                .iter()
                .take(MAX_TUPLE_ELEMS)
                .map(|elem| elem.text.clone())
                .collect();
            self.impl_field_specializations(ty_node, &info.owner, &mut scope);
        }
        scope.self_text = Some(raw_impl_owner.unwrap_or(self_text));
        if let Some(param) = info.blanket_param.as_deref()
            && let Some(param_bounds) = scope.bounds.get(param).cloned()
        {
            scope.self_bounds = param_bounds;
        }
        scope.is_test = is_test;
        scope.in_trait = impl_trait_node.is_some();
        scope.blanket_impl = info.blanket_param.is_some();
        if let Some(trait_node) = impl_trait_node {
            self.record_impl_trait(node, trait_node, &info, &mut scope);
        }
        if let Some(body) = impl_body_node {
            if info.blanket_param.is_none() {
                if scope.in_trait {
                    self.impl_assoc_types(body, &info.owner, &mut scope);
                }
                let const_kind = kinds().const_item;
                for item in body.named_children() {
                    if item.kind_id() == const_kind
                        && let (Some(const_name), Some(ty_node)) =
                            two_fields(item, fs.name, fs.type_kw)
                    {
                        let ty = self.lower_type(ty_node, &scope);
                        let mut const_fields = Vec::new();
                        push_field(
                            const_name.text(self.src),
                            &ty,
                            item.span(),
                            &mut const_fields,
                        );
                        for field in const_fields {
                            self.assoc_fields.push((info.owner.clone(), field));
                        }
                    }
                }
            }
            self.items(body, &scope, is_test);
        }
    }

    /// Records the implemented trait on `scope` and emits supertype/blanket-trait edges.
    fn record_impl_trait(
        &mut self,
        node: AstNode<'_>,
        trait_node: AstNode<'_>,
        info: &ImplInfo,
        scope: &mut Scope,
    ) {
        let ty = self.lower_type(trait_node, scope);
        // Every member of a trait impl records its trait, a std one (`Clone#ext`) and a
        // blanket impl's included: a member without one is inherent.
        if !ty.text.is_empty() {
            scope.impl_trait = Some(ty.text.clone());
        }
        // `impl Trait for T`: T declares Trait as a supertype, so dispatch is nominal. A
        // trait of another crate (`uhdiff_core__language.Adapter`) is kept: the core
        // binds it when that crate is in the workspace. std/marker traits and foreign
        // `serde::Serialize`/`Deserialize` are not.
        if self.is_filtered_supertype(&ty.text) {
            return;
        }
        if let Some(param) = info.blanket_param.as_deref() {
            // Blanket `impl<T: BoundTrait> TargetTrait for T`: every implementer of
            // `BoundTrait` also implements `TargetTrait`, so record `BoundTrait` -> `TargetTrait`.
            if let Some(Some(raw_bound)) = scope.generics.get(param) {
                let bound = if matches!(
                    raw_bound.as_str(),
                    "Iterator"
                        | "core.Iterator"
                        | "core.Iterator#ext"
                        | "std.iter.Iterator"
                        | "core.iter.Iterator"
                ) {
                    "Iterator"
                } else {
                    raw_bound.as_str()
                };
                if !bound.is_empty()
                    && !bound.contains('#')
                    && (!self.is_external(bound) || bound == "Iterator")
                    && !bound.starts_with("func(")
                    && bound != ty.text
                {
                    if bound == "Iterator" && !self.is_external(&ty.text) {
                        self.hir
                            .stdlib_blanket_traits
                            .push((bound.to_owned(), ty.text.clone()));
                    }
                    self.impl_traits.push((
                        bound.to_owned(),
                        bound.to_owned(),
                        Field::new(None, ty.text, trait_node.span()),
                    ));
                }
            } else if scope.bounds.get(param).is_none_or(Vec::is_empty)
                && !ty.text.is_empty()
                && !self.is_external(&ty.text)
            {
                // Unconstrained blanket `impl<T> Trait for T {}`: every type implements `Trait`
                // whenever `Trait` is in scope at the call site.
                self.hir.unconstrained_blanket_traits.push(ty.text);
            } else {
                // Constrained by multiple bounds or external trait.
            }
        } else {
            // The owner as this file's scope names it (`ExtendedFloat` through
            // `use super::float::ExtendedFloat`, or `pkg.Engine` for a cross-crate
            // workspace type), for a declaration elsewhere; none for an impl on a stdlib type.
            let self_type = scope.self_text.clone().unwrap_or_default();
            let owner_text = if is_std_prefixed(&self_type) {
                String::new()
            } else {
                node.child_by_field_id(field_ids().type_kw)
                    .map_or_else(String::new, |ty_node| self.lower_type(ty_node, scope).text)
            };
            let is_stdlib_owner = is_std_prefixed(&self_type)
                || (!self.ctx.local_types.contains(&info.owner)
                    && !self.ctx.is_internal_alias(&info.owner)
                    && (self.is_external(&self_type)
                        || prelude_module(&info.owner).is_some()
                        || body::is_std_non_trait_type(&info.owner)
                        || matches!(
                            info.owner.as_str(),
                            "slice"
                                | "str"
                                | "bool"
                                | "char"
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
                        )));
            if is_stdlib_owner && !ty.text.is_empty() && !self.is_external(&ty.text) {
                self.hir
                    .stdlib_blanket_traits
                    .push((info.owner.clone(), ty.text.clone()));
            }
            if let Some(dyn_trait) = info.owner.strip_prefix("dyn ") {
                self.impl_traits.push((
                    dyn_trait.to_owned(),
                    owner_text.clone(),
                    Field::new(None, ty.text.clone(), trait_node.span()),
                ));
            }
            self.impl_traits.push((
                info.owner.clone(),
                owner_text,
                Field::new(None, ty.text, trait_node.span()),
            ));
        }
    }

    /// For `impl<A: Parser> ... for Choice<(A,)>` or `Choice<[A; N]>` where
    /// `struct Choice<List> { parser: List }`, populates `scope.self_field_tuple_elems` and
    /// `scope.self_field_elems` for each generic field specialized to a tuple or container type.
    fn impl_field_specializations(&mut self, ty_node: AstNode<'_>, owner: &str, scope: &mut Scope) {
        let base = peel_impl_type(ty_node, self.src, &[]);
        let Some(list) = base.child_by_field_id(field_ids().type_arguments) else {
            return;
        };
        let Some(decl) = self.hir.types.iter().find(|decl| decl.name == owner) else {
            return;
        };
        let type_params = decl.type_params.clone();
        let fields: Vec<(String, String)> = decl
            .fields
            .iter()
            .filter_map(|field| Some((field.name.clone()?, field.type_name.clone())))
            .collect();
        let ks = kinds();
        let mut arg_idx: usize = 0;
        let mut type_out = Vec::new();
        let mut tuple_out = Vec::new();
        let mut elem_out = Vec::new();
        let mut elem_tuple_out = Vec::new();
        for_each_named_child(list, |arg| {
            let arg_kind = arg.kind_id();
            if arg_kind == ks.lifetime || arg_kind == ks.type_binding || ks.is_literal(arg_kind) {
                return;
            }
            let lowered = self.lower_type(arg, scope);
            if let Some(param_name) = type_params.get(arg_idx) {
                let generic_key = format!("{param_name}#generic");
                if !lowered.text.is_empty()
                    && !lowered.text.contains('#')
                    && !scope.generics.contains_key(&lowered.text)
                {
                    for (field_name, field_ty) in &fields {
                        if field_ty == param_name || *field_ty == generic_key {
                            type_out.push((field_name.clone(), lowered.text.clone()));
                        }
                    }
                }
                if !lowered.tuple_elems.is_empty() {
                    let elems: Vec<String> = lowered
                        .tuple_elems
                        .iter()
                        .take(MAX_TUPLE_ELEMS)
                        .map(|elem| elem.text.clone())
                        .collect();
                    for (field_name, field_ty) in &fields {
                        if field_ty == param_name || *field_ty == generic_key {
                            tuple_out.push((field_name.clone(), elems.clone()));
                        }
                    }
                }
                if let Some(elem) = lowered
                    .elem
                    .as_deref()
                    .filter(|inner| !inner.text.is_empty() && inner.text != "#unknown")
                {
                    if !elem.tuple_elems.is_empty() {
                        let elems: Vec<String> = elem
                            .tuple_elems
                            .iter()
                            .take(MAX_TUPLE_ELEMS)
                            .map(|inner| inner.text.clone())
                            .collect();
                        for (field_name, field_ty) in &fields {
                            if field_ty == param_name || *field_ty == generic_key {
                                elem_tuple_out.push((field_name.clone(), elems.clone()));
                            }
                        }
                    }
                    for (field_name, field_ty) in &fields {
                        if field_ty == param_name || *field_ty == generic_key {
                            elem_out.push((field_name.clone(), elem.text.clone()));
                        }
                    }
                }
            }
            arg_idx = arg_idx.saturating_add(1);
        });
        scope.self_field_types = type_out;
        scope.self_field_tuple_elems = tuple_out;
        scope.self_field_elems = elem_out;
        scope.self_field_elem_tuples = elem_tuple_out;
    }

    /// The impl target `Map<F, G>` as `owner<args>`, each type argument lowered in `scope`
    /// (a parameter becomes its bound), when some argument lowers to a crate-local type.
    /// An argument the core could not split (`Vec<u8>`, `(A, B)`) or that names nothing
    /// local stays positional as `_`.
    pub(crate) fn bound_args_text(
        &mut self,
        ty_node: AstNode<'_>,
        owner: &str,
        scope: &Scope,
    ) -> Option<String> {
        let base = peel_impl_type(ty_node, self.src, &[]);
        let list = base.child_by_field_id(field_ids().type_arguments)?;
        let ks = kinds();
        let mut args: Vec<String> = Vec::new();
        let mut any_local = false;
        for_each_named_child(list, |arg| {
            let arg_kind = arg.kind_id();
            if arg_kind == ks.lifetime || arg_kind == ks.type_binding || ks.is_literal(arg_kind) {
                return;
            }
            let mut raw_text = self.lower_type(arg, scope).text;
            if !raw_text.is_empty()
                && !raw_text.contains(['#', '<', ' '])
                && !is_std_prefixed(&raw_text)
                && prelude_module(&raw_text).is_none()
                && let Some(nested) = self.bound_args_text(arg, &raw_text, scope)
                && !nested
                    .split(['<', '>', ',', ' '])
                    .any(|part| !part.is_empty() && scope.generics.contains_key(part))
            {
                raw_text = nested;
            }
            let text = raw_text
                .strip_suffix("#generic")
                .filter(|param| scope.generics.contains_key(*param))
                .unwrap_or(&raw_text);
            if text.is_empty() || text.contains('#') || is_std_prefixed(text) {
                args.push("_".to_owned());
            } else {
                any_local = true;
                args.push(text.to_owned());
            }
        });
        any_local.then(|| format!("{owner}<{}>", args.join(", ")))
    }

    /// Appends lowered generic type arguments (`Wrapper<Inner>`) to `ty.text` when `node` is a
    /// non-std generic type with at least one concrete/workspace type argument.
    fn attach_bound_args(&mut self, node: AstNode<'_>, ty: &mut Ty, scope: &Scope) {
        if ty.text.is_empty()
            || ty.text.contains(['#', '<', ' '])
            || is_std_prefixed(&ty.text)
            || prelude_module(&ty.text).is_some()
        {
            return;
        }
        let peeled_name = path_segments(peel_impl_type(node, self.src, &[]), self.src)
            .last()
            .cloned();
        if peeled_name.as_deref() == ty.text.rsplit('.').next()
            && let Some(with_args) = self.bound_args_text(node, &ty.text, scope)
        {
            ty.text = with_args;
        }
    }

    /// All in-repo trait bounds of a trait's bounded associated type (`type Struct: FromId + AsId;`),
    /// returning `(assoc_name, bounds)` when at least one in-repo bound is present.
    fn assoc_type_bounds(
        &mut self,
        item: AstNode<'_>,
        scope: &Scope,
    ) -> Option<(String, Vec<String>)> {
        let ks = kinds();
        if item.kind_id() != ks.associated_type {
            return None;
        }
        let name = item.child_by_field_id(field_ids().name)?;
        let bounds = item.child_by_field_id(field_ids().bounds)?;
        let mut out = Vec::new();
        for bound in bounds.named_children() {
            if bound.kind_id() == ks.lifetime {
                continue;
            }
            let text = self.lower_type(bound, scope).text;
            if !text.is_empty()
                && !text.contains(['#', '<', ' '])
                && !is_methodless_bound(&text)
                && !self.is_external(&text)
                && !out.contains(&text)
            {
                out.push(text);
            }
        }
        (!out.is_empty()).then(|| (name.text(self.src).to_owned(), out))
    }

    /// Extracts `(assoc_name, Target)` when an associated type is bounded by
    /// `Deref<Target = U>` or `DerefMut<Target = U>` (`type Ref<'a>: Deref<Target = T>;`).
    fn assoc_deref_target(&mut self, item: AstNode<'_>, scope: &Scope) -> Option<(String, String)> {
        let ks = kinds();
        if item.kind_id() != ks.associated_type {
            return None;
        }
        let name = item.child_by_field_id(field_ids().name)?;
        let bounds = item.child_by_field_id(field_ids().bounds)?;
        for bound in bounds.named_children() {
            if bound.kind_id() != ks.generic_type {
                continue;
            }
            let segs = path_segments(bound, self.src);
            if !segs
                .last()
                .is_some_and(|last| matches!(last.as_str(), "Deref" | "DerefMut"))
            {
                continue;
            }
            let Some(args) = bound.child_by_field_id(field_ids().type_arguments) else {
                continue;
            };
            for arg in args.named_children() {
                if arg.kind_id() == ks.type_binding
                    && arg
                        .child_by_field_id(field_ids().name)
                        .is_some_and(|n| n.text(self.src) == "Target")
                    && let Some(ty_node) = arg.child_by_field_id(field_ids().type_kw)
                {
                    let target = self.lower_type(ty_node, scope).text;
                    if !target.is_empty() && target != "#unknown" {
                        return Some((name.text(self.src).to_owned(), target));
                    }
                }
            }
        }
        None
    }

    /// Extracts `(assoc_name, Output)` when an associated type is bounded by
    /// `Index<_, Output = U>` or `IndexMut<_, Output = U>`.
    fn assoc_index_output(&mut self, item: AstNode<'_>, scope: &Scope) -> Option<(String, String)> {
        let ks = kinds();
        if item.kind_id() != ks.associated_type {
            return None;
        }
        let name = item.child_by_field_id(field_ids().name)?;
        let bounds = item.child_by_field_id(field_ids().bounds)?;
        for bound in bounds.named_children() {
            if bound.kind_id() != ks.generic_type {
                continue;
            }
            let segs = path_segments(bound, self.src);
            if !segs
                .last()
                .is_some_and(|last| matches!(last.as_str(), "Index" | "IndexMut"))
            {
                continue;
            }
            let Some(args) = bound.child_by_field_id(field_ids().type_arguments) else {
                continue;
            };
            for arg in args.named_children() {
                if arg.kind_id() == ks.type_binding
                    && arg
                        .child_by_field_id(field_ids().name)
                        .is_some_and(|n| n.text(self.src) == "Output")
                    && let Some(ty_node) = arg.child_by_field_id(field_ids().type_kw)
                {
                    let output = self.lower_type(ty_node, scope).text;
                    if !output.is_empty() && output != "#unknown" && !output.contains(['#', ' ']) {
                        return Some((name.text(self.src).to_owned(), output));
                    }
                }
            }
        }
        None
    }

    /// Records the associated types of a trait impl (`type State = App;`) as
    /// DAG-only references of the implementing type and binds `Self::<Assoc>` in `scope`.
    #[expect(
        clippy::too_many_lines,
        reason = "handles Iterator::Item, Deref::Target bases, and general associated types"
    )]
    fn impl_assoc_types(&mut self, body: AstNode<'_>, owner: &str, scope: &mut Scope) {
        let ks = kinds();
        let type_item_kind = ks.type_item;
        let const_item_kind = ks.const_item;
        for item in body.named_children() {
            let item_kind = item.kind_id();
            if item_kind == const_item_kind {
                if let (Some(name), Some(ty_node)) = (
                    item.child_by_field_id(field_ids().name),
                    item.child_by_field_id(field_ids().type_kw),
                ) {
                    let mut ty = self.lower_type(ty_node, scope);
                    self.attach_bound_args(ty_node, &mut ty, scope);
                    let const_name = name.text(self.src);
                    if !ty.text.is_empty() && ty.text != "#unknown" {
                        let mut const_fields = Vec::new();
                        push_field(const_name, &ty, item.span(), &mut const_fields);
                        for field in const_fields {
                            self.assoc_fields.push((owner.to_owned(), field));
                        }
                    }
                }
                continue;
            }
            if item_kind != type_item_kind {
                continue;
            }
            let (Some(name), Some(ty_node)) = (
                item.child_by_field_id(field_ids().name),
                item.child_by_field_id(field_ids().type_kw),
            ) else {
                continue;
            };
            let ty = self.lower_type(ty_node, scope);
            let assoc_name = name.text(self.src);
            if !ty.text.is_empty() && ty.text != "#unknown" && !ty.text.ends_with("#generic") {
                drop(
                    scope
                        .assoc_bounds
                        .insert(("Self".to_owned(), assoc_name.to_owned()), ty.text.clone()),
                );
                drop(scope.self_assocs.insert(assoc_name.to_owned(), ty.clone()));
            }
            let is_iter_impl = scope.impl_trait.as_deref().is_some_and(|trait_text| {
                let base = trait_text
                    .strip_suffix("#ext")
                    .unwrap_or(trait_text)
                    .rsplit(['.', ':'])
                    .next()
                    .unwrap_or(trait_text);
                is_iterator_trait(base)
            });
            let is_deref_impl = scope.impl_trait.as_deref().is_some_and(|trait_text| {
                let base = trait_text
                    .strip_suffix("#ext")
                    .unwrap_or(trait_text)
                    .rsplit(['.', ':'])
                    .next()
                    .unwrap_or(trait_text);
                matches!(base, "Deref" | "DerefMut")
            });
            let is_index_impl = scope.impl_trait.as_deref().is_some_and(|trait_text| {
                let base = trait_text
                    .strip_suffix("#ext")
                    .unwrap_or(trait_text)
                    .rsplit(['.', ':'])
                    .next()
                    .unwrap_or(trait_text);
                matches!(base, "Index" | "IndexMut")
            });
            if ((is_iter_impl && assoc_name == "Item") || (is_index_impl && assoc_name == "Output"))
                && !ty.text.is_empty()
                && ty.text != "#unknown"
                && !ty.text.ends_with("#generic")
            {
                let item_ty = unwrap_fallible(ty.clone()).text;
                if !item_ty.is_empty() && item_ty != "#unknown" && !item_ty.ends_with("#generic") {
                    drop(self.iter_items.insert(owner.to_owned(), item_ty));
                }
            } else if is_deref_impl && assoc_name == "Target" {
                let deref_elem = ty
                    .elem
                    .as_deref()
                    .map(|elem| elem.text.as_str())
                    .filter(|text| {
                        !text.is_empty() && *text != "#unknown" && !text.ends_with("#generic")
                    })
                    .or_else(|| {
                        (!ty.text.is_empty()
                            && ty.text != "#unknown"
                            && !ty.text.ends_with("#generic")
                            && !is_std_prefixed(&ty.text))
                        .then_some(ty.text.as_str())
                    });
                if let Some(elem_text) = deref_elem {
                    let _: &mut String = self
                        .iter_items
                        .entry(owner.to_owned())
                        .or_insert_with(|| elem_text.to_owned());
                }
                let raw_target_ident = ty_node.text(self.src).trim();
                let deref_target = if scope.generics.is_empty() {
                    ty.text.clone()
                } else if scope.generics.contains_key(raw_target_ident) {
                    raw_target_ident.to_owned()
                } else {
                    let raw_target = ty.text.strip_suffix("#generic").unwrap_or(&ty.text);
                    if scope.generics.contains_key(raw_target) {
                        self.unmark_generic_return(ty.text.clone(), scope)
                    } else if ty.text.contains("#generic") {
                        ty.text.replace("#generic", "")
                    } else {
                        ty.text.clone()
                    }
                };
                let is_stdlib_prelude = prelude_module(&deref_target).is_some()
                    && !self.ctx.local_types.contains(&deref_target)
                    && !self.ctx.is_internal_alias(&deref_target);
                if !deref_target.is_empty()
                    && deref_target != owner
                    && !deref_target.contains('#')
                    && !is_std_prefixed(&deref_target)
                    && !is_primitive(&deref_target)
                    && !is_stdlib_prelude
                    && !matches!(deref_target.as_str(), "slice" | "slice_u8" | "pointer")
                {
                    self.impl_traits.push((
                        owner.to_owned(),
                        String::new(),
                        Field::new(None, deref_target, item.span()),
                    ));
                }
            } else {
                // Other associated types do not determine `#elem`.
            }
            let mut fields = Vec::new();
            push_field(
                &format!("#assoc.{assoc_name}"),
                &ty,
                item.span(),
                &mut fields,
            );
            for field in fields {
                if !field.type_name.contains('#')
                    && !is_std_prefixed(&field.type_name)
                    && !field.type_name.is_empty()
                {
                    self.assoc_fields.push((owner.to_owned(), field));
                }
            }
        }
    }

    /// Returns the callee name for a call of function `name` through the crate-internal
    /// module `module` (`super::take(..)`): the path itself, bound by a synthesized
    /// [`Import`] of `name` from `module`, so the core resolves it in the module's file (and
    /// through its re-exports) rather than as a same-named function of this file.
    pub(crate) fn module_call_callee(&mut self, module: &str, name: &str, span: Span) -> String {
        let callee = format!("{module}::{name}");
        if self.path_calls.insert(callee.clone()) {
            self.hir.imports.push(Import::new(
                module.to_owned(),
                Some(name.to_owned()),
                Some(callee.clone()),
                false,
                span,
            ));
        }
        callee
    }

    /// Like [`Self::module_call_callee`], but uses a `::`-free alias (`super__take`) so
    /// expression chains (`super__take()`) are not split on `::` by the core resolver.
    pub(crate) fn module_chain_callee(&mut self, module: &str, name: &str, span: Span) -> String {
        let alias = format!("{}__{name}", module.replace("::", "__"));
        if self.path_calls.insert(alias.clone()) {
            self.hir.imports.push(Import::new(
                module.to_owned(),
                Some(name.to_owned()),
                Some(alias.clone()),
                false,
                span,
            ));
        }
        alias
    }

    /// Emits a `macro_rules!` as a callable that its invocations call, and lowers the
    /// calls each transcriber spells (those not built from metavariables) as its calls.
    /// A macro named like a function of the file is skipped: a bare call could not tell
    /// the two namespaces apart.
    fn macro_rules(&mut self, node: AstNode<'_>, is_test: bool, is_macro_export: bool) {
        let Some(name_node) = node.child_by_field_id(field_ids().name) else {
            return;
        };
        let name = name_node.text(self.src).to_owned();
        if self.ctx.local_fns.contains(&name) {
            return;
        }
        let rule_kind = kinds().macro_rule;
        let mut static_return_types = Vec::new();
        for_each_named_child(node, |rule| {
            if rule.kind_id() == rule_kind
                && let Some(right) = rule.child_by_field_id(field_ids().right)
                && let Some(static_ty) =
                    self.extract_macro_static_type(right.text(self.src), node.span())
                && !static_return_types.contains(&static_ty)
            {
                static_return_types.push(static_ty);
            }
        });
        let visibility = if is_macro_export {
            Visibility::Public
        } else {
            Visibility::File
        };
        let callable_idx = self.push_callable(
            Callable::new(
                name.clone(),
                CallableKind::Macro,
                None,
                Vec::new(),
                Vec::new(),
                static_return_types,
                node.span(),
            )
            .with_visibility(visibility)
            .with_test(is_test),
        );
        let _: bool = self.macros.insert(name);
        for_each_named_child(node, |rule| {
            if rule.kind_id() == rule_kind
                && let Some(right) = rule.child_by_field_id(field_ids().right)
            {
                body::lower_transcriber(self, callable_idx, right, node.span());
            }
        });
    }

    /// Scans a `macro_rules!` transcriber for a template `static $var: Type = ...;` or
    /// `const $var: Type = ...;` declaration and returns the lowered base type name.
    #[expect(
        clippy::too_many_lines,
        reason = "token-level scan for static/const metavariable declarations and path lowering"
    )]
    fn extract_macro_static_type(&mut self, transcriber: &str, span: Span) -> Option<String> {
        let bytes = transcriber.as_bytes();
        let mut idx: usize = 0;
        while idx < bytes.len() {
            let cur = idx;
            let Some(tail) = transcriber.get(cur..) else {
                idx = cur.saturating_add(1);
                continue;
            };
            let kw_len = if tail.starts_with("static") {
                6
            } else if tail.starts_with("const") {
                5
            } else {
                idx = idx.saturating_add(1);
                continue;
            };
            let prev_ok = idx == 0
                || bytes
                    .get(idx.saturating_sub(1))
                    .is_none_or(|byte| !byte.is_ascii_alphanumeric() && *byte != b'_');
            let after_kw = idx.saturating_add(kw_len);
            let next_ok = bytes.get(after_kw).is_some_and(u8::is_ascii_whitespace);
            if !prev_ok || !next_ok {
                idx = idx.saturating_add(1);
                continue;
            }
            let Some(rest) = transcriber.get(after_kw..).map(str::trim_start) else {
                idx = after_kw;
                continue;
            };
            let Some(after_dollar) = rest.strip_prefix('$') else {
                idx = after_kw;
                continue;
            };
            let name_len = after_dollar
                .bytes()
                .take_while(|byte| byte.is_ascii_alphanumeric() || *byte == b'_')
                .count();
            if name_len == 0 {
                idx = after_kw;
                continue;
            }
            let Some(after_name) = after_dollar.get(name_len..).map(str::trim_start) else {
                idx = after_kw;
                continue;
            };
            let Some(after_colon) = after_name.strip_prefix(':') else {
                idx = after_kw;
                continue;
            };
            if after_colon.starts_with(':') {
                idx = after_kw;
                continue;
            }
            let ty_raw = after_colon.trim_start();
            let path_len = ty_raw
                .bytes()
                .take_while(|byte| {
                    byte.is_ascii_alphanumeric() || matches!(*byte, b'_' | b':' | b'$')
                })
                .count();
            let Some(path_str) = (path_len > 0).then(|| ty_raw.get(..path_len)).flatten() else {
                idx = after_kw;
                continue;
            };
            let segs: Vec<&str> = path_str.split("::").filter(|seg| !seg.is_empty()).collect();
            let Some((&last, parents)) = segs.split_last() else {
                idx = after_kw;
                continue;
            };
            if last.starts_with('$') || !last.starts_with(|ch: char| ch.is_ascii_uppercase()) {
                idx = after_kw;
                continue;
            }
            if parents.first() == Some(&"$crate") {
                let mut crate_parents: Vec<String> = vec!["crate".to_owned()];
                crate_parents.extend(
                    parents
                        .get(1..)
                        .into_iter()
                        .flatten()
                        .copied()
                        .map(str::to_owned),
                );
                if let Some(spec) = self
                    .ctx
                    .module_path_spec(&crate_parents, self.in_inline_mod)
                {
                    return Some(self.module_chain_callee(&spec, last, span));
                }
                return Some(last.to_owned());
            }
            if parents.is_empty() {
                if let Some(real) = self.ctx.internal_real_name(last) {
                    return Some(real.to_owned());
                }
                return Some(last.to_owned());
            }
            let parent_strings: Vec<String> = parents.iter().copied().map(str::to_owned).collect();
            match self.ctx.resolve_path(&parent_strings) {
                PathRoot::Internal(_) => {
                    if let Some(spec) = self
                        .ctx
                        .module_path_spec(&parent_strings, self.in_inline_mod)
                    {
                        return Some(self.module_chain_callee(&spec, last, span));
                    }
                    return Some(last.to_owned());
                }
                PathRoot::External(root) if !is_std_root(&root) => {
                    let expanded = self.ctx.expand_external(&parent_strings);
                    if !expanded.first().is_some_and(|first| is_std_root(first)) {
                        return Some(self.external_type_text(&expanded, last));
                    }
                }
                PathRoot::External(_) | PathRoot::SelfType | PathRoot::Unknown => {}
            }
            idx = after_kw;
        }
        None
    }

    /// Binds a file-scope static/const declared by an item-level macro invocation
    /// (`static_foo!(MY_STATIC: T = ...)` or `interner!(INTERNER, ...)`), typing it from the
    /// macro's extracted template static type (`#macro_<name>()`).
    #[expect(
        clippy::too_many_lines,
        reason = "parses optional attributes, visibility, static/const keyword, name, and explicit type"
    )]
    fn macro_static_item(&mut self, node: AstNode<'_>, file_span: Span) {
        let Some(mac_node) = node.child_by_field_id(field_ids().macro_kw) else {
            return;
        };
        let mac_segs = path_segments(mac_node, self.src);
        let Some(mac_name) = mac_segs.last() else {
            return;
        };
        let Some(token_tree) = node
            .named_children()
            .find(|child| child.kind_id() == kinds().token_tree)
        else {
            return;
        };
        let raw = token_tree.text(self.src);
        if mac_name == "thread_local"
            && let Some(synthetic) = body::infer::wrap_thread_local_mod(raw)
        {
            let ks = kinds();
            let fs = field_ids();
            let node_span = node.span();
            let parsed_ok = parse_with(&synthetic, |parsed| {
                let root_node = AstNode::new(parsed.root_node());
                if root_node.has_error() {
                    return false;
                }
                let Some(mod_body) = find_kind(root_node, ks.declaration_list) else {
                    return false;
                };
                let mut emitted = false;
                for child in mod_body.named_children() {
                    if child.kind_id() == ks.static_item
                        && let (Some(name_node), Some(ty_node)) =
                            two_fields(child, fs.name, fs.type_kw)
                    {
                        let ty = body::lower_synthetic_type_text(
                            &self.ctx,
                            &self.block_scopes,
                            ty_node.text(&synthetic),
                        );
                        self.push_typed_binding_in(
                            name_node.text(&synthetic),
                            &ty,
                            None,
                            file_span,
                            node_span,
                        );
                        emitted = true;
                    }
                }
                emitted
            })
            .unwrap_or(false);
            if parsed_ok {
                return;
            }
        }
        let inner = raw
            .strip_prefix(['(', '[', '{'])
            .and_then(|stripped| stripped.strip_suffix([')', ']', '}']))
            .unwrap_or(raw)
            .trim_start();
        let mut rest = inner;
        if let Some(after_at) = rest.strip_prefix('@') {
            let tag_len = after_at
                .bytes()
                .take_while(|byte| byte.is_ascii_alphanumeric() || *byte == b'_')
                .count();
            if let Some(after_tag) = after_at.get(tag_len..) {
                rest = after_tag.trim_start();
            }
        }
        while rest.starts_with("#[") {
            let Some(close) = rest.find(']') else {
                break;
            };
            rest = rest
                .get(close.saturating_add(1)..)
                .unwrap_or_default()
                .trim_start();
        }
        if let Some(after_pub) = rest.strip_prefix("pub")
            && after_pub
                .bytes()
                .next()
                .is_some_and(|byte| byte.is_ascii_whitespace() || byte == b'(')
        {
            let mut after = after_pub.trim_start();
            if after.starts_with('(')
                && let Some(close) = after.find(')')
                && let Some(after_vis) = after.get(close.saturating_add(1)..)
            {
                after = after_vis.trim_start();
            }
            rest = after;
        }
        let mut saw_static_or_const = false;
        for kw in ["static", "const"] {
            if let Some(after_kw) = rest.strip_prefix(kw)
                && after_kw
                    .bytes()
                    .next()
                    .is_some_and(|byte| byte.is_ascii_whitespace())
            {
                rest = after_kw.trim_start();
                saw_static_or_const = true;
                break;
            }
        }
        let ident_len = rest
            .bytes()
            .take_while(|byte| byte.is_ascii_alphanumeric() || *byte == b'_')
            .count();
        let Some(ident) = (ident_len > 0).then(|| rest.get(..ident_len)).flatten() else {
            return;
        };
        let is_const_style = ident.bytes().any(|byte| byte.is_ascii_uppercase())
            && ident
                .bytes()
                .all(|byte| byte.is_ascii_uppercase() || byte.is_ascii_digit() || byte == b'_');
        let Some(after_ident) = rest.get(ident_len..).map(str::trim_start) else {
            return;
        };
        if !is_const_style
            || !after_ident.starts_with([':', ',', '='])
            || after_ident.starts_with("::")
        {
            return;
        }
        if saw_static_or_const && let Some(after_colon) = after_ident.strip_prefix(':') {
            let raw_ty = after_colon.split('=').next().unwrap_or_default().trim();
            if let Some((base_ty, elem_ty)) = parse_macro_static_type(raw_ty) {
                self.push_binding(Binding::new(
                    ident.to_owned(),
                    BindingSource::ExplicitType { type_name: base_ty },
                    None,
                    file_span,
                    node.span(),
                ));
                if let Some(elem) = elem_ty {
                    self.push_binding(Binding::new(
                        format!("{ident}{ELEM}"),
                        BindingSource::ExplicitType { type_name: elem },
                        None,
                        file_span,
                        node.span(),
                    ));
                }
                return;
            }
        }
        self.push_binding(Binding::new(
            ident.to_owned(),
            BindingSource::CallReturn {
                expr: format!("#macro_{mac_name}()"),
                return_index: 0,
            },
            None,
            file_span,
            node.span(),
        ));
    }

    /// Extracts a `function_item` (free function or method) and walks its body.
    #[expect(
        clippy::too_many_lines,
        reason = "lowers generics, params, return types, body, and self/ref bindings in one pass"
    )]
    fn function(&mut self, node: AstNode<'_>, outer: &Scope) {
        let fs = field_ids();
        let (Some(name_node), params_list, ret_node, body_opt) =
            four_fields(node, fs.name, fs.parameters, fs.return_type, fs.body)
        else {
            return;
        };
        let ks = kinds();
        let mut scope = self.generic_scope(node, outer, None);
        scope.has_pin_self = false;
        let mut params = Vec::new();
        let mut param_tys = Vec::new();
        let mut param_patterns = Vec::new();
        let mut ref_params = BTreeSet::new();
        let mut has_self = false;
        let mut consumes_self = false;
        if let Some(list) = params_list {
            for_each_named_child(list, |child| {
                if is_self_param(child, self.src) {
                    has_self = true;
                    let trimmed = child.text(self.src).trim();
                    if trimmed.starts_with('&') {
                        let _: bool = ref_params.insert("self".to_owned());
                    } else if matches!(trimmed, "self" | "mut self") {
                        consumes_self = true;
                    } else if let Some(ty_node) = child.child_by_field_id(fs.type_kw)
                        && path_segments(ty_node, self.src)
                            .last()
                            .is_some_and(|seg| seg == "Pin")
                    {
                        scope.has_pin_self = true;
                    } else {
                        // Other typed receiver (`self: Box<Self>`, `self: Arc<Self>`).
                    }
                    return;
                }
                if child.kind_id() != ks.parameter {
                    return;
                }
                let (Some(ty_node), pat_node) = two_fields(child, fs.type_kw, fs.pattern) else {
                    return;
                };
                let mut ty = self.lower_type(ty_node, &scope);
                let name = pat_node.and_then(|pat| pattern_ident(pat, self.src));
                // A trait method's parameter spelled through `Self` (`Self::State`, `&Self`)
                // is left empty: each impl spells it differently (`R::State`, `i64`), and
                // an empty base type accepts any override.
                let (param_type, param_bounds) = if scope.trait_decl
                    && mentions_self(ty_node, self.src)
                    && !ty.text.starts_with("func(")
                {
                    (String::new(), Vec::new())
                } else {
                    (ty.text.clone(), ty.bounds.clone())
                };
                params.push(Param::new(name.clone(), param_type).with_bounds(param_bounds));
                let peeled_name = path_segments(peel_impl_type(ty_node, self.src, &[]), self.src)
                    .last()
                    .cloned();
                if !ty.text.is_empty()
                    && !ty.text.contains(['#', '<', ' '])
                    && !is_std_prefixed(&ty.text)
                    && prelude_module(&ty.text).is_none()
                    && peeled_name.as_deref() == ty.text.rsplit('.').next()
                    && let Some(with_args) = self.bound_args_text(ty_node, &ty.text, &scope)
                {
                    ty.text = with_args;
                }
                if let Some(param_name) = name {
                    let bound_name = local_binding_name(&param_name);
                    if ty_node.kind_id() == ks.reference_type {
                        let _: bool = ref_params.insert(bound_name.clone());
                    }
                    param_tys.push((bound_name, ty));
                } else if let Some(pat) = pat_node
                    && pat.kind_id() == ks.tuple_pattern
                    && !ty.tuple_elems.is_empty()
                {
                    for (idx, sub_pat) in pat.named_children().enumerate() {
                        let Some(elem_ty) = ty.tuple_elems.get(idx) else {
                            break;
                        };
                        if let Some(sub_name) = pattern_ident(sub_pat, self.src) {
                            param_tys.push((local_binding_name(&sub_name), elem_ty.clone()));
                        } else if sub_pat.text(self.src) != "_" {
                            let synth = format!("#p{}", param_patterns.len());
                            param_patterns.push((sub_pat, synth.clone()));
                            param_tys.push((synth, elem_ty.clone()));
                        } else {
                            // Wildcard tuple element binds no local name.
                        }
                    }
                } else if let Some(pat) = pat_node
                    && pat.text(self.src) != "_"
                {
                    let synth = format!("#p{}", param_patterns.len());
                    param_patterns.push((pat, synth.clone()));
                    param_tys.push((synth, ty));
                } else {
                    // Wildcard parameter (`_: T`) binds no local name.
                }
            });
        }

        let own_type_params = type_param_names(node, self.src);
        let clear_method_generics =
            scope.owner.is_some() && !scope.trait_decl && !scope.blanket_impl;
        let return_types = ret_node.map_or_else(Vec::new, |ret| {
            if !clear_method_generics || (own_type_params.is_empty() && scope.generics.is_empty()) {
                self.lower_return_types(ret, &scope)
            } else {
                let mut ret_scope = scope.clone();
                for slot in ret_scope.generics.values_mut() {
                    *slot = None;
                }
                self.lower_return_types(ret, &ret_scope)
            }
        });

        let kind = if scope.owner.is_some() {
            CallableKind::Method
        } else {
            CallableKind::Function
        };
        let short_name = name_node.text(self.src);
        if let Some(owner) = scope.owner.as_deref()
            && !scope.trait_decl
            && !scope.blanket_impl
            && matches!(short_name, "iter" | "into_iter" | "items")
            && let Some(ret) = ret_node
        {
            let ret_ty = self.lower_type(ret, &scope);
            if let Some(elem) = ret_ty.elem.as_deref()
                && !elem.tuple_elems.is_empty()
            {
                let elems: Vec<String> = elem
                    .tuple_elems
                    .iter()
                    .take(MAX_TUPLE_ELEMS)
                    .map(|item| item.text.clone())
                    .collect();
                let _: &mut Vec<String> = self
                    .iter_tuple_items
                    .entry(owner.to_owned())
                    .or_insert(elems);
            }
        }
        let name = self.callable_name(scope_prefix_owner(&scope), short_name);
        let type_params = bounded_type_params(&own_type_params, &scope);
        let node_span = node.span();
        // PIPE-10: the item's outer attributes (`#[inline]`, `#[cfg(..)]`, `#[test]`) are part
        // of its definition, as Python decorators and Java annotations are, so an edit to them
        // changes the function. Doc comments stay outside, like Java's Javadoc.
        let def_span = self
            .attr_start
            .take()
            .filter(|attr| attr.end_byte <= node_span.start_byte)
            .map_or(node_span, |attr| {
                Span::new(
                    attr.start_line,
                    node_span.end_line,
                    attr.start_byte,
                    node_span.end_byte,
                )
            });
        let c_abi_export = scope.c_abi_export.clone().filter(|sym| sym != &name);
        let callable_idx = self.push_callable(
            Callable::new(
                name.clone(),
                kind,
                scope.owner.clone(),
                type_params,
                params,
                return_types,
                def_span,
            )
            .with_test(scope.is_test)
            // A trait's associated function (`fn from_error_kind(..) -> Self`) is not
            // static: `E::from_error_kind(..)` on a type parameter runs each implementer's.
            .with_static(!has_self && scope.owner.is_some() && !scope.in_trait)
            .with_consumes_self(consumes_self)
            .with_owner_is_ref(scope.owner_is_ref && scope.owner.is_some())
            .with_c_exported(scope.is_c_exported)
            .with_c_abi_export(c_abi_export)
            .with_visibility(self.visibility(node, &scope))
            .with_body(body_opt.is_some())
            .with_implements(
                scope
                    .impl_trait
                    .clone()
                    .filter(|_| scope.owner.is_some() && scope.fn_prefix.is_none()),
            ),
        );
        self.note_fn_signature(node, &scope, callable_idx);
        if let Some(owner) = scope.owner.as_deref()
            && self.block_items.contains(owner)
        {
            let key = (owner.to_owned(), short_name.to_owned());
            if self.block_decls.contains_key(&key) {
                drop(self.block_decls.insert(key, None));
            } else {
                let ret = ret_node.map_or(RTy::Unit, |ret| self.rty_type(ret, &scope, None));
                drop(self.block_decls.insert(key, Some(ret)));
            }
        }

        let Some(body) = body_opt else {
            return;
        };
        let scope_span = body.span();
        if has_self
            && let Some(self_text) = scope.self_value.as_deref().or(scope.self_text.as_deref())
        {
            self.push_binding(
                Binding::new(
                    "self".to_owned(),
                    BindingSource::ExplicitType {
                        type_name: self_text.to_owned(),
                    },
                    Some(callable_idx),
                    scope_span,
                    node_span,
                )
                .with_bounds(scope.self_bounds.clone()),
            );
            if let Some(self_elem) = &scope.self_elem {
                self.push_binding(Binding::new(
                    format!("self{ELEM}"),
                    BindingSource::ExplicitType {
                        type_name: self_elem.clone(),
                    },
                    Some(callable_idx),
                    scope_span,
                    node_span,
                ));
            }
            if let Some(self_err) = &scope.self_err {
                self.push_binding(Binding::new(
                    format!("self{ERR}"),
                    BindingSource::ExplicitType {
                        type_name: self_err.clone(),
                    },
                    Some(callable_idx),
                    scope_span,
                    node_span,
                ));
            }
            for (tuple_idx, elem_ty) in scope.self_tuple_elems.iter().enumerate() {
                if !elem_ty.is_empty() && elem_ty != "#unknown" {
                    self.push_binding(Binding::new(
                        format!("self#{tuple_idx}"),
                        BindingSource::ExplicitType {
                            type_name: elem_ty.clone(),
                        },
                        Some(callable_idx),
                        scope_span,
                        node_span,
                    ));
                }
            }
            for (field_name, field_ty) in &scope.self_field_types {
                self.push_binding(Binding::new(
                    format!("self.{field_name}"),
                    BindingSource::ExplicitType {
                        type_name: field_ty.clone(),
                    },
                    Some(callable_idx),
                    scope_span,
                    node_span,
                ));
            }
            for (field_name, elem_ty) in &scope.self_field_elems {
                self.push_binding(Binding::new(
                    format!("self#{field_name}{ELEM}"),
                    BindingSource::ExplicitType {
                        type_name: elem_ty.clone(),
                    },
                    Some(callable_idx),
                    scope_span,
                    node_span,
                ));
            }
            for (field_name, elem_tys) in &scope.self_field_elem_tuples {
                for (tuple_idx, elem_ty) in elem_tys.iter().enumerate() {
                    if !elem_ty.is_empty() && elem_ty != "#unknown" {
                        self.push_binding(Binding::new(
                            format!("self#{field_name}{ELEM}#{tuple_idx}"),
                            BindingSource::ExplicitType {
                                type_name: elem_ty.clone(),
                            },
                            Some(callable_idx),
                            scope_span,
                            node_span,
                        ));
                    }
                }
            }
            for (field_name, elem_tys) in &scope.self_field_tuple_elems {
                for (tuple_idx, elem_ty) in elem_tys.iter().enumerate() {
                    if !elem_ty.is_empty() && elem_ty != "#unknown" {
                        self.push_binding(Binding::new(
                            format!("self#{field_name}#{tuple_idx}"),
                            BindingSource::ExplicitType {
                                type_name: elem_ty.clone(),
                            },
                            Some(callable_idx),
                            scope_span,
                            node_span,
                        ));
                    }
                }
            }
        }
        for (param_name, ty) in &param_tys {
            self.push_typed_binding(param_name, ty, callable_idx, scope_span, node_span);
        }
        let param_bind_span = Span::new(
            scope_span.start_byte,
            scope_span.start_byte,
            scope_span.start_line,
            scope_span.start_line,
        );
        let mut body_scope = scope;
        let mut nested = Vec::new();
        collect_nested_fns(body, self.src, &mut nested);
        for short in nested {
            let qualified = format!("{name}.{short}");
            drop(body_scope.nested_fns.insert(short, qualified));
        }
        let mut walker = BodyWalker::new(self, callable_idx, &body_scope, scope_span, ref_params);
        for (pat, synth) in param_patterns {
            walker.bind_param_pattern(pat, &synth, scope_span, param_bind_span);
        }
        walker.walk(body, scope_span);
    }

    /// Lowers a function's return type into the core's return-type slots: [0] the declared
    /// type, [1] it with `Option`/`Result`/`Poll` peeled (what `?` and `unwrap` yield),
    /// [2] the element type of [1] (what `for` iterates), [3] the `E` of a `Result<T, E>`,
    /// and `[4..4 + MAX_TUPLE_ELEMS]` the tuple element types when [1] is a tuple `(A, B)`.
    fn return_types(&mut self, node: AstNode<'_>, scope: &Scope) -> Vec<String> {
        node.child_by_field_id(field_ids().return_type)
            .map_or_else(Vec::new, |ret| self.lower_return_types(ret, scope))
    }

    /// Lowers a pre-extracted `return_type` node into the core's return-type slots.
    #[expect(
        clippy::too_many_lines,
        reason = "populates full, peeled, element, error, and tuple-element return slots"
    )]
    fn lower_return_types(&mut self, ret: AstNode<'_>, scope: &Scope) -> Vec<String> {
        let ks = kinds();
        let ret_scope;
        let is_generic_std_wrapper_impl = !scope.generics.is_empty()
            && scope.owner.as_deref().is_some_and(|owner| {
                matches!(
                    owner,
                    "Arc" | "Rc" | "Box" | "Option" | "Result" | "Vec" | "Cow" | "Pin"
                )
            });
        let active_scope = if scope.trait_decl || scope.blanket_impl || is_generic_std_wrapper_impl
        {
            let mut cloned = scope.clone();
            cloned.self_text = Some("Self".to_owned());
            ret_scope = cloned;
            &ret_scope
        } else {
            scope
        };
        let mut full = self.lower_type(ret, active_scope);
        let was_fallible = is_fallible_ty(&full);
        if !was_fallible {
            self.attach_bound_args(ret, &mut full, active_scope);
        }
        let full_text = self.unmark_generic_return(full.text.clone(), active_scope);
        let mut peeled = unwrap_fallible(full);
        let fallback_self = active_scope.self_text.as_deref().unwrap_or("Self");
        normalize_return_self(&mut peeled, fallback_self);
        let peeled_base = peeled
            .text
            .split('<')
            .next()
            .unwrap_or(&peeled.text)
            .rsplit(['.', ':'])
            .next()
            .unwrap_or(&peeled.text);
        let elem_raw = if was_fallible && !is_collection_or_iter_base(peeled_base) {
            peeled.text.clone()
        } else {
            peeled
                .elem
                .as_deref()
                .map_or_else(|| peeled.text.clone(), |elem| elem.text.clone())
        };
        // The `Option`/`Result` wrapping each tuple element (`(Option<Node>, u32)`), kept in
        // the slots after the peeled elements so a destructured `Option` stays one.
        let tuple_wrappers: Vec<String> = peeled
            .tuple_elems
            .iter()
            .take(MAX_TUPLE_ELEMS)
            .map(|elem| {
                let last = elem.text.rsplit(['.', ':']).next().unwrap_or("");
                let base = last.strip_suffix("#ext").unwrap_or(last);
                if elem.elem.is_some() && matches!(base, "Option" | "Result") {
                    base.to_owned()
                } else {
                    String::new()
                }
            })
            .collect();
        let mut tuple_elems: Vec<String> = if !peeled.tuple_elems.is_empty() {
            peeled
                .tuple_elems
                .into_iter()
                .take(MAX_TUPLE_ELEMS)
                .map(|elem| {
                    let unwrapped = unwrap_fallible(elem);
                    self.unmark_generic_return(unwrapped.text, active_scope)
                })
                .collect()
        } else if let Some(elem) = peeled.elem.as_deref()
            && !elem.tuple_elems.is_empty()
        {
            elem.tuple_elems
                .iter()
                .take(MAX_TUPLE_ELEMS)
                .map(|item| {
                    let unwrapped = unwrap_fallible(item.clone());
                    self.unmark_generic_return(unwrapped.text, active_scope)
                })
                .collect()
        } else {
            Vec::new()
        };
        // Custom `*Result<A, B, ..>` type aliases (e.g. `type IResult<I, O, E> =
        // Result<(I, O), Err<E>>`): slots 4.. are only read when callers destructure
        // `let (a, b) = f()?;`, so populate them from the alias's type arguments.
        if tuple_elems.is_empty() && ret.kind_id() == ks.generic_type {
            let segs = path_segments(ret, self.src);
            if let Some(last) = segs.last()
                && last.ends_with("Result")
                && last != "Result"
                && let Some(arg_list) = ret.child_by_field_id(field_ids().type_arguments)
            {
                let mut type_args = Vec::new();
                for_each_named_child(arg_list, |arg| {
                    let arg_kind = arg.kind_id();
                    if arg_kind != ks.lifetime
                        && arg_kind != ks.type_binding
                        && !ks.is_literal(arg_kind)
                    {
                        type_args.push(self.lower_type(arg, scope));
                    }
                });
                if let Some(first) = type_args.first()
                    && !first.tuple_elems.is_empty()
                {
                    tuple_elems = first
                        .tuple_elems
                        .iter()
                        .take(MAX_TUPLE_ELEMS)
                        .map(|elem| self.unmark_generic_return(elem.text.clone(), scope))
                        .collect();
                } else if type_args.len() == 4 {
                    // 4-arg Result alias (`PResult<Mode, I, O, E> = Result<(I, Mode::Out<O>), Err<E>>`):
                    // skip the leading mode parameter to reach `(I, O)`.
                    tuple_elems = type_args
                        .into_iter()
                        .skip(1)
                        .take(2)
                        .map(|arg| self.unmark_generic_return(arg.text, scope))
                        .collect();
                } else if type_args.len() >= 2 {
                    tuple_elems = type_args
                        .into_iter()
                        .take(2)
                        .map(|arg| self.unmark_generic_return(arg.text, scope))
                        .collect();
                } else {
                    // Single-arg Result alias with non-tuple payload.
                }
            }
        }
        let peeled_text = self.unmark_generic_return(peeled.text, scope);
        let elem_text = self.unmark_generic_return(elem_raw, scope);
        let mut types = vec![full_text, peeled_text, elem_text];
        let err = self.result_err_type(ret, scope, true);
        if let Some(err_ty) = err {
            types.push(err_ty);
        } else if !tuple_elems.is_empty() {
            types.push(String::new());
        } else {
            // No error type and no tuple elements.
        }
        let elem_count = tuple_elems.len();
        types.extend(tuple_elems);
        if tuple_wrappers.len() == elem_count && tuple_wrappers.iter().any(|w| !w.is_empty()) {
            types.resize(TUPLE_WRAPPER_SLOT, String::new());
            types.extend(tuple_wrappers);
        }
        types
    }

    /// Strips the `#generic` marker from a return type (`T#generic` -> `T`) when `T` is not
    /// shadowed by a type this file declares or imports, so the core can substitute it from
    /// receiver or call-site type arguments (`Ref::deref(&self) -> &'a T`).
    fn unmark_generic_return(&self, text: String, scope: &Scope) -> String {
        let Some(param) = text.strip_suffix("#generic") else {
            return text;
        };
        if (scope.in_trait && scope.generics.contains_key(param))
            || ((!self.ctx.has_internal_glob || is_conventional_param(param))
                && !self.ctx.local_types.contains(param)
                && !self.ctx.is_internal_alias(param)
                && !self.ctx.external.contains_key(param))
        {
            param.to_owned()
        } else {
            text
        }
    }

    /// Returns the lowered `E` of a `Result<T, E>` (or 3-arg `*Result<I, O, E>`) type node,
    /// optionally preserving generic arguments on error wrappers (`Err<E>`).
    fn result_err_type(
        &mut self,
        node: AstNode<'_>,
        scope: &Scope,
        with_args: bool,
    ) -> Option<String> {
        let ks = kinds();
        if node.kind_id() != ks.generic_type {
            return None;
        }
        let segments = path_segments(node, self.src);
        let last = segments.last().map(String::as_str)?;
        let is_std_result = last == "Result";
        if !last.ends_with("Result") {
            return None;
        }
        let arg_list = node.child_by_field_id(field_ids().type_arguments)?;
        let args: Vec<AstNode<'_>> = arg_list
            .named_children()
            .filter(|arg| {
                let arg_kind = arg.kind_id();
                arg_kind != ks.lifetime && arg_kind != ks.type_binding && !ks.is_literal(arg_kind)
            })
            .collect();
        let err = if is_std_result && let [_, err_node] = args.as_slice() {
            *err_node
        } else if args.len() == 3
            && let Some(&err_node) = args.get(2)
        {
            err_node
        } else if args.len() == 4
            && let Some(&err_node) = args.get(3)
        {
            err_node
        } else if args.len() == 1 {
            return self.hir.types.iter().find_map(|decl| {
                (decl.kind == TypeKind::Alias && decl.name == last)
                    .then(|| {
                        decl.fields
                            .iter()
                            .find(|field| field.name.as_deref() == Some(ERR))
                            .map(|field| field.type_name.clone())
                    })
                    .flatten()
            });
        } else {
            return None;
        };
        let lowered = self.lower_type(err, scope);
        if with_args
            && !lowered.text.is_empty()
            && !lowered.text.contains(['#', '<', ' '])
            && !is_std_prefixed(&lowered.text)
            && let Some(with_args_text) = self.bound_args_text(err, &lowered.text, scope)
        {
            return Some(with_args_text);
        }
        Some(self.unmark_generic_return(lowered.text, scope))
    }

    /// Lowers an item declared inside the body of callable `callable_idx` (a nested `fn`,
    /// or a type and its `impl`s): Rust items in a block see no `Self` or generics of the
    /// enclosing function, only its nested functions.
    pub(crate) fn body_item(&mut self, node: AstNode<'_>, callable_idx: usize, outer: &Scope) {
        let ks = kinds();
        let kind = node.kind_id();
        if kind == ks.function_item {
            let Some(enclosing) = self.hir.callables.get(callable_idx) else {
                return;
            };
            let scope = Scope {
                owner: enclosing.owner_type.clone(),
                fn_prefix: Some(enclosing.name.clone()),
                nested_fns: outer.nested_fns.clone(),
                is_test: outer.is_test,
                ..Scope::default()
            };
            let saved_block_path = mem::take(&mut self.block_path);
            self.function(node, &scope);
            self.block_path = saved_block_path;
        } else if kind == ks.impl_item {
            self.impl_item(node, outer.is_test);
        } else if kind == ks.trait_item {
            self.trait_item(node, &Scope::default(), outer.is_test);
        } else if kind == ks.struct_item || kind == ks.union_item {
            self.struct_item(node, &Scope::default(), &[]);
        } else if kind == ks.enum_item {
            self.enum_item(node, &Scope::default(), &[]);
        } else if kind == ks.type_item {
            self.type_alias(node, &Scope::default());
        } else {
            // Other body items are not lowered here.
        }
    }

    /// The visibility of item `node`: `pub` is public; `pub(crate)`, `pub(super)` and
    /// `pub(in ..)` stay inside the crate; private items are visible to their module and its
    /// descendants, i.e. this file unless it declares child module files. Trait items are as
    /// visible as the trait (unknown here).
    fn visibility(&self, node: AstNode<'_>, scope: &Scope) -> Visibility {
        if scope.in_trait {
            return Visibility::Unknown;
        }
        let vis_kind = kinds().visibility_modifier;
        let modifier = node
            .named_children()
            .find(|child| child.kind_id() == vis_kind)
            .map(|child| collapse_spaces(child.text(self.src)));
        match modifier.as_deref() {
            Some("pub") => Visibility::Public,
            Some("pub(self)") | None if !self.ctx.has_child_mod_files => Visibility::File,
            _ => Visibility::Module,
        }
    }

    /// Emits a binding with an explicit type plus its synthetic `#elem` companions.
    pub(crate) fn push_typed_binding(
        &mut self,
        name: &str,
        ty: &Ty,
        callable_idx: usize,
        scope_span: Span,
        span: Span,
    ) {
        self.push_typed_binding_in(name, ty, Some(callable_idx), scope_span, span);
    }

    /// Emits a binding with an explicit type plus its synthetic `#elem` companions under
    /// `enclosing_callable` (`None` at file scope).
    pub(crate) fn push_typed_binding_in(
        &mut self,
        name: &str,
        ty: &Ty,
        enclosing_callable: Option<usize>,
        scope_span: Span,
        span: Span,
    ) {
        let mut current = Some(ty);
        let mut binding_name = name.to_owned();
        let mut depth: u8 = 0;
        while let Some(level) = current
            && depth <= ELEM_DEPTH
        {
            if depth == 0 || !matches!(level.text.as_str(), "#unknown" | "_") {
                let source = if level.text.ends_with("#assoc") {
                    BindingSource::FieldAccess {
                        expr: level.text.clone(),
                    }
                } else {
                    BindingSource::ExplicitType {
                        type_name: level.text.clone(),
                    }
                };
                self.push_binding(
                    Binding::new(
                        binding_name.clone(),
                        source,
                        enclosing_callable,
                        scope_span,
                        span,
                    )
                    .with_bounds(level.bounds.clone()),
                );
            }
            if let Some(key_ty) = level.map_key.as_deref()
                && !key_ty.text.is_empty()
                && key_ty.text != "#unknown"
            {
                self.push_binding(Binding::new(
                    format!("{binding_name}{KEY}"),
                    BindingSource::ExplicitType {
                        type_name: key_ty.text.clone(),
                    },
                    enclosing_callable,
                    scope_span,
                    span,
                ));
            }
            for (tuple_idx, elem_ty) in level.tuple_elems.iter().take(MAX_TUPLE_ELEMS).enumerate() {
                if !elem_ty.text.is_empty() && elem_ty.text != "#unknown" {
                    self.push_binding(Binding::new(
                        format!("{binding_name}#{tuple_idx}"),
                        BindingSource::ExplicitType {
                            type_name: elem_ty.text.clone(),
                        },
                        enclosing_callable,
                        scope_span,
                        span,
                    ));
                }
            }
            binding_name.push_str(ELEM);
            current = level.elem.as_deref();
            depth = depth.saturating_add(1);
        }
        if let Some(err_ty) = &ty.err {
            self.push_binding(Binding::new(
                format!("{name}{ERR}"),
                BindingSource::ExplicitType {
                    type_name: err_ty.clone(),
                },
                enclosing_callable,
                scope_span,
                span,
            ));
        }
    }

    /// Builds the generic scope of an item from its type parameters and `where` clause.
    #[expect(
        clippy::too_many_lines,
        reason = "collects inline/where bounds, parameterized bounds, and AsRef/Borrow targets"
    )]
    fn generic_scope(
        &mut self,
        node: AstNode<'_>,
        outer: &Scope,
        self_name: Option<&str>,
    ) -> Scope {
        let ks = kinds();
        let mut scope = outer.clone();
        if let Some(name) = self_name {
            scope.self_text = Some(name.to_owned());
        }
        let mut bounds: Vec<(String, AstNode<'_>)> = Vec::new();
        if let Some(list) = node.child_by_field_id(field_ids().type_parameters) {
            for_each_named_child(list, |child| {
                let kind = child.kind_id();
                let param_name = if kind == ks.type_parameter {
                    child.child_by_field_id(field_ids().name)
                } else if kind == ks.constrained_type_parameter {
                    child.child_by_field_id(field_ids().left)
                } else if kind == ks.type_identifier {
                    Some(child)
                } else {
                    None
                };
                let Some(param_node) = param_name else {
                    return;
                };
                let param = param_node.text(self.src).to_owned();
                drop(scope.generics.insert(param.clone(), None));
                if let Some(bound_list) = child.child_by_field_id(field_ids().bounds) {
                    bounds.push((param, bound_list));
                }
            });
        }
        let mut assoc_bounds: Vec<(Vec<(String, String)>, AstNode<'_>)> = Vec::new();
        collect_where_predicates(node, self.src, &scope, &mut bounds, &mut assoc_bounds);
        let mut all_bounds: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for (param, bound_list) in bounds.clone() {
            let current_is_local = scope
                .generics
                .get(&param)
                .and_then(Option::as_deref)
                .is_some_and(|text| !text.contains('#') && !is_std_prefixed(text));
            let has_prior = scope.generics.get(&param).is_some_and(Option::is_some);
            let mut chosen: Option<String> = None;
            for_each_named_child(bound_list, |bound| {
                let bound_kind = bound.kind_id();
                let is_fn_bound =
                    bound_kind == ks.function_type || bound_kind == ks.higher_ranked_trait_bound;
                let names = path_segments(bound, self.src);
                if bound_kind == ks.lifetime
                    || bound_kind == ks.removed_trait_bound
                    || (!is_fn_bound && names.last().is_none_or(|last| is_methodless_bound(last)))
                {
                    return;
                }
                let ty = self.lower_type(bound, &scope);
                if ty.text.is_empty() || ty.text == "#unknown" {
                    return;
                }
                if !is_fn_bound
                    && matches!(
                        names.last().map(String::as_str),
                        Some("AsRef" | "AsMut" | "Borrow" | "BorrowMut")
                    )
                    && let Some(inner) = ty.elem.as_deref()
                    && !inner.text.is_empty()
                    && inner.text != "#unknown"
                    && !scope.generic_as_ref.contains_key(&param)
                {
                    drop(scope.generic_as_ref.insert(param.clone(), inner.clone()));
                }
                if !is_fn_bound
                    && !ty.text.contains(['#', '<', ' '])
                    && !is_std_prefixed(&ty.text)
                    && prelude_module(&ty.text).is_none()
                    && !scope.generic_bound_args.contains_key(&param)
                    && let Some(with_args) = self.bound_args_text(bound, &ty.text, &scope)
                {
                    drop(scope.generic_bound_args.insert(param.clone(), with_args));
                }
                all_bounds
                    .entry(param.clone())
                    .or_default()
                    .push(ty.text.clone());
                // The first internal bound types the parameter, else the first usable one.
                if current_is_local
                    || (!is_fn_bound && names.last().is_none_or(|last| is_marker_bound(last)))
                    || self.is_foreign_serde_supertype(&ty.text)
                    || chosen
                        .as_ref()
                        .is_some_and(|text| !text.contains('#') && !is_std_prefixed(text))
                {
                    return;
                }
                let ty_is_local = !ty.text.contains('#') && !is_std_prefixed(&ty.text);
                if ty_is_local || (!has_prior && chosen.is_none()) {
                    chosen = Some(ty.text);
                }
            });
            if !current_is_local && chosen.is_some() {
                drop(scope.generics.insert(param, chosen));
            }
        }
        for (param, list) in all_bounds {
            if list.len() > 1 {
                drop(scope.bounds.insert(param, list));
            }
        }
        // Second pass for `T: IntoIterator<Item = (K, V)>` / `Iterator<Item = U>` bounds after
        // all type parameter bounds (`K: Trait`, `V: Trait`) have been recorded into `scope`.
        for (param, bound_list) in &bounds {
            for_each_named_child(*bound_list, |bound| {
                if bound.kind_id() == ks.generic_type
                    && path_segments(bound, self.src)
                        .last()
                        .is_some_and(|last| is_iterator_trait(last))
                    && let Some(args) = bound.child_by_field_id(field_ids().type_arguments)
                {
                    for arg in args.named_children() {
                        if arg.kind_id() == ks.type_binding
                            && arg
                                .child_by_field_id(field_ids().name)
                                .is_some_and(|n| n.text(self.src) == "Item")
                            && let Some(item_node) = arg.child_by_field_id(field_ids().type_kw)
                        {
                            let item_ty = self.lower_type(item_node, &scope);
                            if !item_ty.tuple_elems.is_empty() {
                                let elems: Vec<String> = item_ty
                                    .tuple_elems
                                    .iter()
                                    .take(MAX_TUPLE_ELEMS)
                                    .map(|elem| elem.text.clone())
                                    .collect();
                                drop(scope.generic_iter_elem_tuples.insert(param.clone(), elems));
                            } else if !item_ty.text.is_empty()
                                && item_ty.text != "#unknown"
                                && !item_ty.text.ends_with("#generic")
                            {
                                drop(
                                    scope
                                        .assoc_bounds
                                        .insert((param.clone(), "Item".to_owned()), item_ty.text),
                                );
                            } else {
                                // Unusable or generic Item bound.
                            }
                        }
                    }
                }
            });
        }
        self.record_assoc_where_bounds(&assoc_bounds, &mut scope);
        scope
    }

    /// Records usable bounds from `where` predicates on associated types (`<F as
    /// Parser<I>>::Error: ContextError<I>`, `F::Error: ContextError<I>`).
    fn record_assoc_where_bounds(
        &mut self,
        predicates: &[(Vec<(String, String)>, AstNode<'_>)],
        scope: &mut Scope,
    ) {
        let ks = kinds();
        for (keys, bound_list) in predicates {
            let mut chosen: Option<String> = None;
            for bound in bound_list.named_children() {
                let bound_kind = bound.kind_id();
                let names = path_segments(bound, self.src);
                if bound_kind == ks.lifetime
                    || bound_kind == ks.removed_trait_bound
                    || names.last().is_none_or(|last| is_marker_bound(last))
                {
                    continue;
                }
                let ty = self.lower_type(bound, scope);
                if ty.text.is_empty() || ty.text == "#unknown" {
                    continue;
                }
                let is_local = !ty.text.contains('#') && !self.is_external(&ty.text);
                if is_local {
                    chosen = Some(ty.text);
                    break;
                }
                if chosen.is_none() {
                    chosen = Some(ty.text);
                }
            }
            if let Some(bound_text) = chosen {
                for key in keys {
                    drop(scope.assoc_bounds.insert(key.clone(), bound_text.clone()));
                }
            }
        }
    }

    /// Lowers a type node into a [`Ty`].
    pub(crate) fn lower_type(&mut self, node: AstNode<'_>, scope: &Scope) -> Ty {
        let ks = kinds();
        let kind = node.kind_id();
        if kind == ks.reference_type {
            node.child_by_field_id(field_ids().type_kw)
                .map_or_else(Ty::default, |inner| self.lower_type(inner, scope))
        } else if kind == ks.pointer_type {
            // `*mut T`: `ptr.add(1)` is a `core::primitive::pointer` method, not one of `T`;
            // the element is the pointee (what `*ptr` yields).
            let pointee = node.child_by_field_id(field_ids().type_kw).map(|inner| {
                let mut ty = self.lower_type(inner, scope);
                if !ty.text.is_empty()
                    && !ty.text.contains(['#', '<', ' '])
                    && !is_std_prefixed(&ty.text)
                    && prelude_module(&ty.text).is_none()
                    && let Some(with_args) = self.bound_args_text(inner, &ty.text, scope)
                {
                    ty.text = with_args;
                }
                ty
            });
            self.note_external_root("pointer");
            Ty {
                text: "pointer".to_owned(),
                refs: pointee.as_ref().map_or_else(Vec::new, |ty| ty.refs.clone()),
                elem: pointee.map(Box::new),
                map_key: None,
                tuple_elems: Vec::new(),
                err: None,
                bounds: Vec::new(),
            }
        } else if kind == ks.array_type {
            let elem = node.child_by_field_id(field_ids().element).map(|inner| {
                let mut ty = self.lower_type(inner, scope);
                self.attach_bound_args(inner, &mut ty, scope);
                ty
            });
            let refs = elem
                .as_ref()
                .map_or_else(Vec::new, |inner| inner.refs.clone());
            let text = if node.child_by_field_id(field_ids().length).is_none()
                && elem.as_ref().is_some_and(|inner| inner.text == "u8")
            {
                "slice_u8".to_owned()
            } else {
                "slice".to_owned()
            };
            Ty {
                text,
                elem: elem.map(Box::new),
                map_key: None,
                tuple_elems: Vec::new(),
                err: None,
                refs,
                bounds: Vec::new(),
            }
        } else if kind == ks.tuple_type {
            // `&(dyn StdError + Send + 'static)`: parentheses around one type, not a tuple.
            if node.named_child_count() == 1
                && !node
                    .text(self.src)
                    .trim_end_matches(')')
                    .trim_end()
                    .ends_with(',')
            {
                node.named_child(0)
                    .map_or_else(Ty::default, |inner| self.lower_type(inner, scope))
            } else {
                self.lower_tuple_type(node, scope)
            }
        } else if kind == ks.primitive_type {
            let name = node.text(self.src);
            // `x: u32` -> `x.saturating_add()` is a `core::primitive` method.
            self.note_external_root(name);
            Ty::plain(name)
        } else if kind == ks.function_type {
            self.lower_fn_type(node, scope)
        } else if kind == ks.higher_ranked_trait_bound {
            node.child_by_field_id(field_ids().type_kw)
                .map_or_else(Ty::default, |inner| self.lower_type(inner, scope))
        } else if kind == ks.abstract_type || kind == ks.dynamic_type {
            node.child_by_field_id(field_ids().trait_kw)
                .or_else(|| node.named_child(0))
                .map_or_else(Ty::default, |inner| self.lower_trait_object(inner, scope))
        } else if kind == ks.bounded_type || kind == ks.trait_bounds {
            self.lower_trait_bounds(node, scope)
        } else if kind == ks.type_identifier
            || kind == ks.scoped_type_identifier
            || kind == ks.generic_type
            || kind == ks.identifier
            || kind == ks.scoped_identifier
        {
            self.lower_named(node, scope)
        } else {
            Ty::plain("#unknown")
        }
    }

    /// Lowers a `bounded_type` / `trait_bounds` list (`UnwindSafe + FnOnce(&mut S) -> R`),
    /// preferring callable bounds (`Fn*`), then non-marker bounds, then the first non-lifetime bound.
    fn lower_trait_bounds(&mut self, node: AstNode<'_>, scope: &Scope) -> Ty {
        let ks = kinds();
        let mut fn_bound = None;
        let mut usable_bound = None;
        let mut fallback_bound = None;
        for child in node.named_children() {
            let child_kind = child.kind_id();
            if child_kind == ks.lifetime || child_kind == ks.removed_trait_bound {
                continue;
            }
            let is_fn_like = child_kind == ks.function_type
                || child_kind == ks.higher_ranked_trait_bound
                || ((child_kind == ks.dynamic_type || child_kind == ks.abstract_type)
                    && child
                        .child_by_field_id(field_ids().trait_kw)
                        .or_else(|| child.named_child(0))
                        .is_some_and(|inner| {
                            let ik = inner.kind_id();
                            ik == ks.function_type || ik == ks.higher_ranked_trait_bound
                        }));
            if is_fn_like {
                fn_bound = Some(child);
                break;
            }
            if fallback_bound.is_none() {
                fallback_bound = Some(child);
            }
            if usable_bound.is_none() {
                let segs = path_segments(child, self.src);
                if segs
                    .last()
                    .is_some_and(|last| !is_methodless_bound(last) && !is_marker_bound(last))
                {
                    usable_bound = Some(child);
                }
            }
        }
        fn_bound
            .or(usable_bound)
            .or(fallback_bound)
            .map_or_else(Ty::default, |inner| self.lower_trait_object(inner, scope))
    }

    /// Lowers a multi-element tuple type (`(A, B)`), recording its element types.
    fn lower_tuple_type(&mut self, node: AstNode<'_>, scope: &Scope) -> Ty {
        let mut refs = Vec::new();
        let mut tuple_elems = Vec::new();
        for_each_named_child(node, |child| {
            let mut lowered = self.lower_type(child, scope);
            if !lowered.text.is_empty()
                && !lowered.text.contains(['#', '<', ' '])
                && !is_std_prefixed(&lowered.text)
                && prelude_module(&lowered.text).is_none()
                && let Some(with_args) = self.bound_args_text(child, &lowered.text, scope)
            {
                lowered.text = with_args;
            }
            refs.extend(lowered.refs.clone());
            tuple_elems.push(lowered);
        });
        Ty {
            text: "tuple#builtin".to_owned(),
            elem: None,
            map_key: None,
            tuple_elems,
            err: None,
            refs,
            bounds: Vec::new(),
        }
    }

    /// Lowers a function type (`fn(&Foo) -> Bar`, `impl Fn(Foo) -> Bar`, `dyn FnMut(Foo)`):
    /// emits `"func(P0, P1) -> Ret"` so the core can extract parameter types for closures and
    /// return types for function-pointer fields, while still recording crate-type `refs`.
    fn lower_fn_type(&mut self, node: AstNode<'_>, scope: &Scope) -> Ty {
        let param_kind = kinds().parameter;
        let mut refs = Vec::new();
        let mut param_texts = Vec::new();
        if let Some(params) = node.child_by_field_id(field_ids().parameters) {
            for_each_named_child(params, |param| {
                let ty_node = if param.kind_id() == param_kind {
                    param.child_by_field_id(field_ids().type_kw)
                } else {
                    Some(param)
                };
                if let Some(inner) = ty_node {
                    let lowered_param = self.lower_type(inner, scope);
                    refs.extend(lowered_param.refs);
                    let param_text = if lowered_param.text == "pointer"
                        && let Some(pointee) = lowered_param
                            .elem
                            .as_deref()
                            .filter(|elem| !elem.text.is_empty() && elem.text != "#unknown")
                    {
                        format!("*{}", pointee.text)
                    } else {
                        lowered_param.text
                    };
                    param_texts.push(param_text);
                }
            });
        }
        let ret_suffix = node
            .child_by_field_id(field_ids().return_type)
            .and_then(|ret| {
                let lowered_ret = self.lower_type(ret, scope);
                refs.extend(lowered_ret.refs.clone());
                let full_text = self.unmark_generic_return(lowered_ret.text.clone(), scope);
                let peeled = unwrap_fallible(lowered_ret);
                let peeled_text = self.unmark_generic_return(peeled.text.clone(), scope);
                let elem_raw = peeled
                    .elem
                    .as_deref()
                    .map_or_else(|| peeled.text.clone(), |elem| elem.text.clone());
                let elem_text = self.unmark_generic_return(elem_raw, scope);
                let err_text = self.result_err_type(ret, scope, true);
                format_fn_return(&full_text, &peeled_text, &elem_text, err_text.as_deref())
            });
        let params_joined = param_texts.join(", ");
        let text = ret_suffix.map_or_else(
            || format!("func({params_joined})"),
            |ret_part| format!("func({params_joined}) -> {ret_part}"),
        );
        Ty {
            text,
            elem: None,
            map_key: None,
            tuple_elems: Vec::new(),
            err: None,
            refs,
            bounds: Vec::new(),
        }
    }

    /// Lowers the trait of an `impl Trait` / `dyn Trait` type.
    fn lower_trait_object(&mut self, node: AstNode<'_>, scope: &Scope) -> Ty {
        let ks = kinds();
        if node.kind_id() == ks.function_type {
            return self.lower_fn_type(node, scope);
        }
        let segments = path_segments(node, self.src);
        if segments
            .last()
            .is_some_and(|last| matches!(last.as_str(), "Future" | "IntoFuture"))
            && let Some(args) = node.child_by_field_id(field_ids().type_arguments)
        {
            for arg in args.named_children() {
                if arg.kind_id() == ks.type_binding
                    && arg
                        .child_by_field_id(field_ids().name)
                        .is_some_and(|n| n.text(self.src) == "Output")
                    && let Some(bound_ty) = arg.child_by_field_id(field_ids().type_kw)
                {
                    return self.lower_type(bound_ty, scope);
                }
            }
        }
        if segments.last().is_some_and(|last| is_iterator_trait(last)) {
            let mut elem = None;
            if let Some(args) = node.child_by_field_id(field_ids().type_arguments) {
                for arg in args.named_children() {
                    if arg.kind_id() == ks.type_binding
                        && let Some(bound_ty) = arg.child_by_field_id(field_ids().type_kw)
                    {
                        elem = Some(self.lower_type(bound_ty, scope));
                    }
                }
            }
            self.note_external_root("core");
            let refs = elem
                .as_ref()
                .map_or_else(Vec::new, |inner| inner.refs.clone());
            return Ty {
                text: "core.Iterator#ext".to_owned(),
                elem: elem.map(Box::new),
                map_key: None,
                tuple_elems: Vec::new(),
                err: None,
                refs,
                bounds: Vec::new(),
            };
        }
        self.lower_type(node, scope)
    }

    /// Lowers a (possibly generic, possibly path-qualified) named type.
    #[expect(
        clippy::too_many_lines,
        reason = "handles generic args, assoc bounds, wrappers, and path qualification in one pass"
    )]
    fn lower_named(&mut self, node: AstNode<'_>, scope: &Scope) -> Ty {
        let segments = path_segments(node, self.src);
        let Some((name, parents)) = segments.split_last() else {
            return Ty::plain("#unknown");
        };
        let ks = kinds();
        let mut args = Vec::new();
        if node.kind_id() == ks.generic_type
            && let Some(arg_list) = node.child_by_field_id(field_ids().type_arguments)
        {
            for_each_named_child(arg_list, |arg| {
                let arg_kind = arg.kind_id();
                if arg_kind != ks.lifetime
                    && arg_kind != ks.type_binding
                    && !ks.is_literal(arg_kind)
                {
                    let mut lowered_arg = self.lower_type(arg, scope);
                    self.attach_bound_args(arg, &mut lowered_arg, scope);
                    args.push(lowered_arg);
                }
            });
        }
        let mut refs: Vec<String> = args.iter().flat_map(|arg| arg.refs.clone()).collect();
        let err = if matches!(name.as_str(), "Result" | "Either") && args.len() == 2 {
            args.get(1)
                .map(|arg| arg.text.clone())
                .filter(|text| !text.is_empty() && text != "#unknown")
        } else {
            None
        };

        if parents.is_empty() {
            if name == "Self" {
                return Ty::plain(scope.self_text.as_deref().unwrap_or("Self"));
            }
            if let Some(ty) = scope.generic_ty(name) {
                return ty;
            }
            if let Some(qualified) = self.resolve_block_type(name).map(str::to_owned) {
                refs.push(qualified.clone());
                let map_key = map_key_type(&qualified, &args);
                let elem = container_elem(&qualified, args);
                return Ty {
                    text: qualified,
                    elem,
                    map_key,
                    tuple_elems: Vec::new(),
                    err,
                    refs,
                    bounds: Vec::new(),
                };
            }
            let real_wrapper_name = self.ctx.external_real_name(name).unwrap_or(name);
            let is_std_wrapper = is_transparent_wrapper(real_wrapper_name)
                && !self.ctx.local_types.contains(name.as_str())
                && (is_external_transparent_wrapper(real_wrapper_name)
                    || (!self.ctx.is_internal_alias(name)
                        && self
                            .ctx
                            .external
                            .get(name.as_str())
                            .and_then(|segs| segs.first())
                            .is_none_or(|root| is_std_root(root))));
            if is_std_wrapper {
                let inner = args.into_iter().next().unwrap_or_default();
                return if is_smart_pointer_wrapper(real_wrapper_name)
                    && !scope.generics.contains_key(&inner.text)
                {
                    wrap_smart_pointer(real_wrapper_name, inner)
                } else {
                    inner
                };
            }
            // Re-exported std smart pointers (`use crate::sync::Arc;` where `sync` re-exports
            // `std::sync::Arc`) or in-repo generic `Arc<T>`: preserve `Arc<Inner>` so core
            // resolves an in-repo `struct Arc<T>` with type args OR unwraps std `Arc<Inner>`.
            if is_smart_pointer_wrapper(name)
                && !self.ctx.local_types.contains(name.as_str())
                && self.ctx.is_internal_alias(name)
                && let Some(inner) = args.first().filter(|arg| !arg.text.is_empty()).cloned()
            {
                return wrap_smart_pointer(name, inner);
            }
            if !self.ctx.local_types.contains(name.as_str())
                && let Some((real, module)) = self
                    .ctx
                    .external
                    .get(name)
                    .and_then(|full| full.split_last())
                    .map(|(real, module)| (real.clone(), module.to_vec()))
            {
                let text = self.external_type_text(&module, &real);
                let map_key = map_key_type(&real, &args);
                let elem = container_elem(&real, args);
                let mut ty = Ty::new(text, elem, refs);
                ty.map_key = map_key;
                ty.err = err;
                return ty;
            }
            let real = self
                .ctx
                .internal_real_name(name)
                .filter(|real| *real == name || !self.ctx.local_types.contains(*real))
                .map(str::to_owned)
                .or_else(|| self.mod_fn_callee(parents, name))
                .unwrap_or_else(|| name.clone());
            // `Err<E>` inside `Result<(I, O), Err<E>>`: a generic type this file declares is
            // still a type the enclosing one depends on. An imported one is not named: the
            // core may bind a re-export of a foreign type (`use crate::Response`, an
            // `http::Response`) to a same-named crate type.
            let declared = self.ctx.local_types.contains(name.as_str());
            let map_key = map_key_type(&real, &args);
            let elem = container_elem(&real, args);
            if elem.is_some() || matches!(real.as_str(), "Option" | "Result") {
                if declared && elem.is_some() {
                    refs.push(real.clone());
                }
                return Ty {
                    text: real,
                    elem,
                    map_key,
                    tuple_elems: Vec::new(),
                    err,
                    refs,
                    bounds: Vec::new(),
                };
            }
            refs.push(real.clone());
            return Ty {
                text: real,
                elem: None,
                map_key: None,
                tuple_elems: Vec::new(),
                err: None,
                refs,
                bounds: Vec::new(),
            };
        }

        // `R::State` on a generic `R`: its `where`-clause bound if any, else the associated
        // type's trait bound (when `R: Trait` is in scope), else an associated type.
        if let [param] = parents
            && (param == "Self" || scope.generics.contains_key(param))
        {
            let owner_trait = if param == "Self" {
                scope
                    .owner
                    .as_deref()
                    .or(scope.self_text.as_deref())
                    .filter(|sym| *sym != "Self" && !sym.contains(['#', '<', ' ']))
            } else {
                scope
                    .generics
                    .get(param)
                    .and_then(Option::as_deref)
                    .filter(|sym| !sym.contains(['#', '<', ' ']))
            };
            if let Some(trait_bound) = owner_trait
                && let Some(elem) = self
                    .trait_assoc_elems
                    .get(&(trait_bound.to_owned(), name.clone()))
            {
                return Ty::new(
                    "slice".to_owned(),
                    Some(Box::new(Ty::plain(elem))),
                    vec![elem.clone()],
                );
            }
            if let Some(bound) = scope.assoc_bounds.get(&(param.clone(), name.clone())) {
                return Ty::plain(bound);
            }
            if let Some(trait_bound) = owner_trait {
                if let Some(assoc_bounds) = self
                    .trait_assoc_bounds
                    .get(&(trait_bound.to_owned(), name.clone()))
                    && let Some(first) = assoc_bounds.first()
                {
                    let mut ty = Ty::plain(first);
                    if assoc_bounds.len() > 1 {
                        ty.bounds.clone_from(assoc_bounds);
                    }
                    return ty;
                }
                if param != "Self" && !scope.bounds.contains_key(param) {
                    return Ty::plain(&format!("{trait_bound}.{name}#assoc"));
                }
            }
            return Ty::plain(&format!("{param}.{name}#assoc"));
        }
        // `<F as Parser<I>>::Error`: its `where`-clause bound if any, else `Parser.Error#assoc`.
        if node.kind_id() == ks.scoped_type_identifier
            && node
                .child_by_field_id(field_ids().path)
                .is_some_and(|path| path.kind_id() == ks.bracketed_type)
            && let Some(trait_name) = parents.last()
        {
            if let Some(bound) = scope.assoc_bounds.get(&(trait_name.clone(), name.clone())) {
                return Ty::plain(bound);
            }
            let real_trait = self
                .ctx
                .internal_real_name(trait_name)
                .unwrap_or(trait_name);
            return Ty::plain(&format!("{real_trait}.{name}#assoc"));
        }
        match self.ctx.resolve_path(parents) {
            PathRoot::Internal(_) => {
                if is_external_transparent_wrapper(name)
                    && !self.ctx.local_types.contains(name.as_str())
                    && args.first().is_some_and(|arg| !arg.text.is_empty())
                {
                    return args.into_iter().next().unwrap_or_default();
                }
                // `sealed_client::Sealed`: a type of an inline `mod` of this file is named
                // through its module (see `collect_mod_items`).
                let text = self.mod_fn_callee(parents, name).unwrap_or_else(|| {
                    // `role::Client`: the `Client` of that module (an import of it), not
                    // any `Client` of the crate.
                    self.ctx
                        .module_path_spec(parents, self.in_inline_mod)
                        .map_or_else(
                            || name.clone(),
                            |spec| self.module_call_callee(&spec, name, node.span()),
                        )
                });
                refs.push(text.clone());
                let map_key = map_key_type(name, &args);
                let elem = container_elem(name, args);
                Ty {
                    text,
                    elem,
                    map_key,
                    tuple_elems: Vec::new(),
                    err,
                    refs,
                    bounds: Vec::new(),
                }
            }
            PathRoot::External(_) => {
                let module = self.ctx.expand_external(parents);
                if is_transparent_wrapper(name)
                    && (is_external_transparent_wrapper(name)
                        || module.first().is_some_and(|root| is_std_root(root))
                        || is_smart_pointer_wrapper(name))
                {
                    let inner = args.into_iter().next().unwrap_or_default();
                    return if is_smart_pointer_wrapper(name)
                        && !scope.generics.contains_key(&inner.text)
                    {
                        wrap_smart_pointer(name, inner)
                    } else {
                        inner
                    };
                }
                let text = self.external_type_text(&module, name);
                let map_key = map_key_type(name, &args);
                let elem = container_elem(name, args);
                let mut ty = Ty::new(text, elem, refs);
                ty.map_key = map_key;
                ty.err = err;
                ty
            }
            PathRoot::SelfType => scope.self_assocs.get(name).cloned().unwrap_or_else(|| {
                scope
                    .assoc_bounds
                    .get(&("Self".to_owned(), name.clone()))
                    .map_or_else(
                        || Ty::plain(&format!("Self.{name}#assoc")),
                        |bound| Ty::plain(bound),
                    )
            }),
            PathRoot::Unknown => Ty::plain(&format!("Self.{name}#assoc")),
        }
    }
}

/// Parses a simple type annotation (`Context`, `RefCell<LocalData>`, `std::cell::Cell<Foo>`)
/// from a macro-wrapped `static NAME: Ty = ...` item into `(base_short_name, optional_elem_name)`.
fn parse_macro_static_type(raw: &str) -> Option<(String, Option<String>)> {
    let trimmed = raw.trim().trim_start_matches('&').trim();
    let no_mut = trimmed.strip_prefix("mut").map_or(trimmed, str::trim_start);
    let (head, arg_part) = no_mut
        .split_once('<')
        .map_or((no_mut, None), |(before, after)| {
            (before.trim(), after.strip_suffix('>').map(str::trim))
        });
    let base = head.rsplit("::").next()?.trim();
    if base.is_empty()
        || !base
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
        || !base.as_bytes().first().is_some_and(u8::is_ascii_uppercase)
    {
        return None;
    }
    let elem = arg_part.and_then(|inner| {
        let first = inner.split(',').next()?.trim();
        let first_base = first.split('<').next()?.rsplit("::").next()?.trim();
        (!first_base.is_empty()
            && first_base
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
            && first_base
                .as_bytes()
                .first()
                .is_some_and(u8::is_ascii_uppercase))
        .then(|| first_base.to_owned())
    });
    Some((base.to_owned(), elem))
}

/// Formats the return-type part of a lowered function type (`Error` or
/// `(Option, Ref, Ref)`), returning `None` when the return type is unknown or generic.
fn format_fn_return(
    full_text: &str,
    peeled_text: &str,
    elem_text: &str,
    err_text: Option<&str>,
) -> Option<String> {
    if full_text.is_empty() || full_text == "#unknown" || full_text == "tuple#builtin" {
        return None;
    }
    if let Some(err_ty) = err_text {
        return Some(format!(
            "({full_text}, {peeled_text}, {elem_text}, {err_ty})"
        ));
    }
    if full_text == peeled_text && peeled_text == elem_text {
        Some(full_text.to_owned())
    } else {
        Some(format!("({full_text}, {peeled_text}, {elem_text})"))
    }
}

/// Pushes a field plus its `#elem` companions and DAG-only `#ref` fields.
fn push_field(name: &str, ty: &Ty, span: Span, out: &mut Vec<Field>) {
    let mut covered: Vec<String> = Vec::new();
    let mut current = Some(ty);
    let mut field_name = name.to_owned();
    let mut depth: u8 = 0;
    while let Some(level) = current
        && depth <= ELEM_DEPTH
    {
        out.push(Field::new(
            Some(field_name.clone()),
            level.text.clone(),
            span,
        ));
        covered.push(level.text.clone());
        if let Some(key_ty) = level.map_key.as_deref()
            && !key_ty.text.is_empty()
            && key_ty.text != "#unknown"
        {
            out.push(Field::new(
                Some(format!("{field_name}{KEY}")),
                key_ty.text.clone(),
                span,
            ));
            covered.push(key_ty.text.clone());
        }
        for (tuple_idx, elem_ty) in level.tuple_elems.iter().take(MAX_TUPLE_ELEMS).enumerate() {
            if !elem_ty.text.is_empty() && elem_ty.text != "#unknown" {
                out.push(Field::new(
                    Some(format!("{field_name}#{tuple_idx}")),
                    elem_ty.text.clone(),
                    span,
                ));
                covered.push(elem_ty.text.clone());
            }
        }
        field_name.push_str(ELEM);
        current = level.elem.as_deref();
        depth = depth.saturating_add(1);
    }
    if let Some(err_ty) = &ty.err {
        out.push(Field::new(
            Some(format!("{name}{ERR}")),
            err_ty.clone(),
            span,
        ));
        covered.push(err_ty.clone());
    }
    let mut seen: BTreeSet<&str> = BTreeSet::new();
    for (ref_idx, reference) in ty.refs.iter().enumerate() {
        if covered.contains(reference) || !seen.insert(reference.as_str()) {
            continue;
        }
        out.push(Field::new(
            Some(format!("{name}#ref{ref_idx}")),
            reference.clone(),
            span,
        ));
    }
}

/// Returns the key type of a map named `name` with type `args`.
fn map_key_type(name: &str, args: &[Ty]) -> Option<Box<Ty>> {
    if (!is_map_type(name) && !name.ends_with("Map")) || args.len() < 2 {
        return None;
    }
    args.first().cloned().map(Box::new)
}

/// Returns the element type of a container named `name` with type `args`.
fn container_elem(name: &str, args: Vec<Ty>) -> Option<Box<Ty>> {
    if is_map_type(name) || (name.ends_with("Map") && args.len() >= 2) {
        return args.into_iter().nth(1).map(Box::new);
    }
    if name.ends_with("Map") || args.is_empty() {
        return None;
    }
    let first = args.into_iter().next()?;
    // `SmallVec<[T; N]>` / `ArrayVec<[T; N]>` pass an array type as their sole type argument.
    if first.text == "slice"
        && let Some(inner) = first.elem
    {
        return Some(inner);
    }
    Some(Box::new(first))
}

/// Whether `ty` is a fallible wrapper (`Option`, `Result`, `Poll`, or `*Result` alias) that
/// [`unwrap_fallible`] peels.
fn is_fallible_ty(ty: &Ty) -> bool {
    let base = ty.text.rsplit(['.', ':']).next().unwrap_or("");
    let base_clean = base.strip_suffix("#ext").unwrap_or(base);
    matches!(ty.text.as_str(), "Option" | "Result" | "Poll" | "pointer")
        || (ty.elem.is_some() && base_clean.ends_with("Result"))
        || (is_external_text(&ty.text) && matches!(base_clean, "Result" | "Option" | "Poll"))
}

/// Whether `base` is a collection, iterator, or smart-pointer wrapper whose generic type
/// argument represents an element type (rather than an unrelated configuration/marker parameter
/// on a user struct inside `Option<Struct<C>>`).
fn is_collection_or_iter_base(base: &str) -> bool {
    let clean = base.strip_suffix("#ext").unwrap_or(base);
    matches!(
        clean,
        "slice"
            | "Vec"
            | "SmallVec"
            | "TinyVec"
            | "ArrayVec"
            | "VecDeque"
            | "LinkedList"
            | "HashSet"
            | "BTreeSet"
            | "IndexSet"
            | "HashMap"
            | "BTreeMap"
            | "IndexMap"
            | "Iterator"
            | "IntoIterator"
            | "ExactSizeIterator"
            | "DoubleEndedIterator"
            | "Option"
            | "Result"
            | "Poll"
            | "Box"
            | "Arc"
            | "Rc"
            | "Cow"
            | "Ref"
            | "RefMut"
            | "MutexGuard"
            | "RwLockReadGuard"
            | "RwLockWriteGuard"
            | "MappedMutexGuard"
            | "MappedRwLockReadGuard"
            | "MappedRwLockWriteGuard"
    ) || clean.ends_with("Map")
        || clean.ends_with("Set")
        || clean.ends_with("Vec")
        || clean.ends_with("Iter")
        || clean.ends_with("Iterator")
        || clean.ends_with("Slice")
}

/// Peels `Option`/`Result`/`Poll` layers off a return type (callers use `?`, `unwrap`, `ready!`).
fn unwrap_fallible(ty: Ty) -> Ty {
    let mut current = ty;
    for _ in 0..3_u8 {
        let base = current.text.rsplit(['.', ':']).next().unwrap_or("");
        let base_clean = base.strip_suffix("#ext").unwrap_or(base);
        let is_fallible = matches!(
            current.text.as_str(),
            "Option" | "Result" | "Poll" | "pointer"
        ) || (current.elem.is_some() && base_clean.ends_with("Result"))
            || (is_external_text(&current.text)
                && matches!(base_clean, "Result" | "Option" | "Poll"));
        if !is_fallible {
            break;
        }
        match current.elem {
            Some(inner) => current = *inner,
            None => return Ty::plain("()"),
        }
    }
    current
}

/// A type parameter name no crate would give a type: one or two ASCII capitals, or a
/// capital and digits (`I`, `CB`, `P1`).
fn is_conventional_param(name: &str) -> bool {
    let mut chars = name.chars();
    chars.next().is_some_and(|first| first.is_ascii_uppercase())
        && name.len() <= 2
        && chars.all(|rest| rest.is_ascii_uppercase() || rest.is_ascii_digit())
}

/// Whether an item carries a visibility modifier (`pub`, `pub(crate)`).
fn has_visibility(node: AstNode<'_>) -> bool {
    let vis_kind = kinds().visibility_modifier;
    node.named_children()
        .any(|child| child.kind_id() == vis_kind)
}

/// A scope's enclosing-function prefix and whether it has an owner type.
fn scope_prefix_owner(scope: &Scope) -> (Option<&str>, bool) {
    (scope.fn_prefix.as_deref(), scope.owner.is_some())
}

/// The items of a file's inline `mod` bodies, see [`collect_mod_items`].
#[derive(Default)]
struct ModItems {
    /// Types in `pub` inline `mod` bodies, qualified by their module path (`sinks.UTF8`).
    types: BTreeSet<String>,
    /// Types in private inline `mod` bodies (`mod imp { pub struct Foo; }`), kept bare when
    /// publicly re-exported at file scope (`pub use imp::Foo;` / `pub use imp::*;`).
    hidden_types: BTreeSet<String>,
    /// Functions of inline modules, qualified and bare (`scalar.iadd`, `iadd`).
    hidden_fns: Vec<(String, String)>,
    /// How many free functions of the file (in any module) carry each bare name.
    fn_counts: BTreeMap<String, u32>,
    /// Qualified inline-module item names publicly re-exported at file scope (`pub use imp::foo;`).
    pub_reexport_items: BTreeSet<String>,
    /// Qualified inline-module paths publicly glob-re-exported at file scope (`pub use imp::*;`).
    pub_reexport_globs: BTreeSet<String>,
}

/// Collects the types declared in the inline `mod` bodies under `node`, qualified by their
/// module path (`sinks.UTF8`), and the functions of every inline module (`scalar.iadd`,
/// `v2.setup`, `tests.setup`); the lowerer qualifies such a function only when another free
/// function of the file shares its name, so a unique name keeps typing chains. Other files
/// reach a qualified one through its module path (`crate::lib::v2::setup`, `use
/// crate::tests::setup`), which the core resolves into the inline module of the file. A type
/// of a `#[cfg(test)]` module keeps its bare name: other files import its helpers by name
/// (`use crate::tests::TempDir`).
fn collect_mod_items(
    node: AstNode<'_>,
    src: &str,
    (path, hidden): (&mut Vec<String>, Option<bool>),
    out: &mut ModItems,
) {
    let ks = kinds();
    let mut pending_cfg_test = false;
    for child in node.named_children() {
        let kind = child.kind_id();
        if kind == ks.attribute_item {
            pending_cfg_test |= is_cfg_test_attr(child.text(src));
            continue;
        }
        let cfg_test = mem::take(&mut pending_cfg_test);
        if kind == ks.use_declaration && path.is_empty() && has_visibility(child) && !cfg_test {
            if let Some(arg) = child.child_by_field_id(field_ids().argument) {
                for entry in collect_use_tree_entries(arg, src) {
                    let segs = entry
                        .segments
                        .strip_prefix(&["self".to_owned()])
                        .unwrap_or(&entry.segments);
                    if entry.is_glob && !segs.is_empty() {
                        let _: bool = out.pub_reexport_globs.insert(segs.join("."));
                    } else if !entry.is_glob && segs.len() >= 2 {
                        let _: bool = out.pub_reexport_items.insert(segs.join("."));
                    } else {
                        // Single-segment non-glob import does not re-export an inline module item.
                    }
                }
            }
            continue;
        }
        if kind == ks.mod_item {
            if let Some(mod_name) = child
                .child_by_field_id(field_ids().name)
                .map(|name_node| name_node.text(src).to_owned())
                && let Some(body) = child.child_by_field_id(field_ids().body)
            {
                // `None` under `#[cfg(test)]`: nothing below it is hidden.
                let below =
                    hidden.and_then(|outer| (!cfg_test).then(|| outer || !has_visibility(child)));
                path.push(mod_name);
                collect_mod_items(body, src, (&mut *path, below), out);
                drop(path.pop());
            }
        } else if kind == ks.function_item {
            if let Some(name_text) = child
                .child_by_field_id(field_ids().name)
                .map(|name_node| name_node.text(src).to_owned())
            {
                let count = out.fn_counts.entry(name_text.clone()).or_default();
                *count = count.saturating_add(1);
                // RUST-1: a function of an inline module is qualified by its module path when
                // its bare name is shared, so a production `setup()` never reaches the test
                // module's (or `pub mod v2`'s) `setup`. Other files reach it through
                // `crate::lib::v2::setup`, which the core resolves into the inline module.
                if !path.is_empty() {
                    let qualified = format!("{}.{name_text}", path.join("."));
                    out.hidden_fns.push((qualified, name_text));
                }
            }
        } else if (kind == ks.struct_item
            || kind == ks.union_item
            || kind == ks.enum_item
            || kind == ks.trait_item
            || kind == ks.type_item)
            && hidden.is_some()
            && !path.is_empty()
        {
            if let Some(name_node) = child.child_by_field_id(field_ids().name) {
                let qualified = format!("{}.{}", path.join("."), name_node.text(src));
                if hidden == Some(true) {
                    let _: bool = out.hidden_types.insert(qualified);
                } else {
                    let _: bool = out.types.insert(qualified);
                }
            }
        } else {
            // Other items do not need module qualification.
        }
    }
}

/// Collects the names of the function items declared in a function body (not in nested
/// function or `impl` bodies), skipping bodies that contain no `"fn"` token and walking
/// the rest with a single reusable `TreeCursor`.
fn collect_nested_fns(body: AstNode<'_>, src: &str, out: &mut Vec<String>) {
    if !body.text(src).contains("fn") {
        return;
    }
    let ks = kinds();
    let mut cursor = body.walk();
    if !cursor.goto_first_child() {
        return;
    }
    let mut depth: usize = 1;
    loop {
        let raw = cursor.node();
        let kind = raw.kind_id();
        if kind == ks.function_item {
            if let Some(name) = AstNode::new(raw).child_by_field_id(field_ids().name) {
                out.push(name.text(src).to_owned());
            }
        } else if raw.is_named()
            && kind != ks.impl_item
            && kind != ks.trait_item
            && kind != ks.mod_item
            && kind != ks.closure_expression
            && kind != ks.use_declaration
            && kind != ks.attribute_item
            && kind != ks.inner_attribute_item
            && kind != ks.token_tree
            && kind != ks.macro_invocation
            && kind != ks.macro_definition
            && kind != ks.string_literal
            && kind != ks.raw_string_literal
            && kind != ks.line_comment
            && kind != ks.block_comment
            && kind != ks.type_arguments
            && kind != ks.type_parameters
            && cursor.goto_first_child()
        {
            depth = depth.saturating_add(1);
            continue;
        } else {
            // Leaf, anonymous token, or pruned subtree.
        }
        while !cursor.goto_next_sibling() {
            if depth <= 1 || !cursor.goto_parent() {
                return;
            }
            depth = depth.saturating_sub(1);
        }
    }
}

/// Returns the bound identifier of a simple parameter or `let` pattern (`x`, `mut x`, `&x`).
pub(crate) fn pattern_ident(pat: AstNode<'_>, src: &str) -> Option<String> {
    let ks = kinds();
    let kind = pat.kind_id();
    if kind == ks.identifier || kind == ks.shorthand_field_identifier {
        let text = pat.text(src);
        (text != "_").then(|| text.to_owned())
    } else if kind == ks.mut_pattern || kind == ks.reference_pattern || kind == ks.ref_pattern {
        for child in pat.named_children() {
            if child.kind_id() != ks.mutable_specifier {
                return pattern_ident(child, src);
            }
        }
        None
    } else {
        None
    }
}

/// Returns the generic type parameter names of an item.
pub(crate) fn type_param_names(node: AstNode<'_>, src: &str) -> Vec<String> {
    let mut params = Vec::new();
    let Some(list) = node.child_by_field_id(field_ids().type_parameters) else {
        return params;
    };
    let ks = kinds();
    for_each_named_child(list, |child| {
        let kind = child.kind_id();
        let name = if kind == ks.type_identifier {
            Some(child)
        } else if kind == ks.type_parameter {
            child.child_by_field_id(field_ids().name)
        } else if kind == ks.constrained_type_parameter {
            child.child_by_field_id(field_ids().left)
        } else {
            None
        };
        if let Some(name_node) = name {
            params.push(name_node.text(src).to_owned());
        }
    });
    params
}

/// Computes the normalized owner of an `impl` block.
///
/// `impl Foo<T>` -> `Foo`, `impl Tr for &Foo` -> `Foo`, `impl Tr for dyn Error + Send` ->
/// `dyn Error`, and a blanket `impl<T: Bound> Tr for T` -> `Tr`.
pub(crate) fn impl_owner(node: AstNode<'_>, src: &str) -> Option<ImplInfo> {
    let type_node = node.child_by_field_id(field_ids().type_kw)?;
    let ks = kinds();
    let owner_is_ref = type_node.kind_id() == ks.reference_type;
    let generics = type_param_names(node, src);
    let trait_name = node
        .child_by_field_id(field_ids().trait_kw)
        .and_then(|trait_node| path_segments(trait_node, src).last().cloned());
    let base = peel_impl_type(type_node, src, &generics);
    let base_kind = base.kind_id();
    let owner = if base_kind == ks.dynamic_type || base_kind == ks.bounded_type {
        let dyn_trait = dyn_trait_name(base, src).unwrap_or_else(|| "dyn".to_owned());
        if trait_name.is_none() {
            dyn_trait
        } else {
            format!("dyn {dyn_trait}")
        }
    } else if base_kind == ks.array_type {
        slice_owner_name(base, src, &generics)
    } else if base_kind == ks.tuple_type {
        "tuple".to_owned()
    } else if base_kind == ks.type_identifier
        || base_kind == ks.scoped_type_identifier
        || base_kind == ks.generic_type
    {
        let name = path_segments(base, src).last().cloned()?;
        if generics.contains(&name) {
            return Some(ImplInfo {
                owner: trait_name.unwrap_or_else(|| name.clone()),
                blanket_param: Some(name),
                owner_is_ref,
            });
        }
        name
    } else {
        base.text(src).trim().to_owned()
    };
    Some(ImplInfo {
        owner,
        blanket_param: None,
        owner_is_ref,
    })
}

/// Normalizes a module-qualified `impl` owner path (`crate::a::Config` -> `a.Config`,
/// `sub::Foo` -> `sub.Foo`) for [`Callable::owner_type`].
fn normalize_impl_owner_path(raw: &str) -> String {
    let mut trimmed = raw.trim();
    while let Some(rest) = trimmed
        .strip_prefix("crate::")
        .or_else(|| trimmed.strip_prefix("self::"))
        .or_else(|| trimmed.strip_prefix("super::"))
    {
        trimmed = rest;
    }
    trimmed.replace("::", ".")
}

/// Normalizes a slice/array `impl` target (`[u8]`, `[T]`, `[u8; 4]`) into an owner name
/// without a leading `[` (which `normalize_type_name` strips to `""`). A generic element
/// parameter (`impl<T> Trait for [T]`) normalizes to `"slice"` so it matches `&[T]`.
fn slice_owner_name(node: AstNode<'_>, src: &str, generics: &[String]) -> String {
    let prefix = if node.child_by_field_id(field_ids().length).is_some() {
        "array"
    } else {
        "slice"
    };
    let elem = node
        .child_by_field_id(field_ids().element)
        .map(|inner| inner.text(src).trim())
        .filter(|text| {
            !text.is_empty()
                && !generics.iter().any(|param| param == text)
                && text
                    .chars()
                    .all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
        });
    elem.map_or_else(|| prefix.to_owned(), |name| format!("{prefix}_{name}"))
}

/// Whether a parameter node is a `self` receiver (`&self`, `mut self: Pin<&mut Self>`).
fn is_self_param(param: AstNode<'_>, src: &str) -> bool {
    let ks = kinds();
    let kind = param.kind_id();
    if kind == ks.self_parameter {
        return true;
    }
    kind == ks.parameter
        && param
            .child_by_field_id(field_ids().pattern)
            .is_some_and(|pat| is_self_pattern(pat, src))
}

/// Whether `pat` is `self` or `mut self`.
fn is_self_pattern(pat: AstNode<'_>, src: &str) -> bool {
    let ks = kinds();
    let kind = pat.kind_id();
    if kind == ks.self_kw {
        true
    } else if kind == ks.identifier {
        pat.text(src) == "self"
    } else if kind == ks.mut_pattern {
        pat.named_children()
            .any(|child| is_self_pattern(child, src))
    } else {
        false
    }
}

/// Collects generic and associated-type `where`-clause predicates on `node`.
fn collect_where_predicates<'tree>(
    node: AstNode<'tree>,
    src: &str,
    scope: &Scope,
    bounds: &mut Vec<(String, AstNode<'tree>)>,
    assoc_bounds: &mut Vec<(Vec<(String, String)>, AstNode<'tree>)>,
) {
    let where_kind = kinds().where_clause;
    for_each_named_child(node, |clause| {
        if clause.kind_id() == where_kind {
            for_each_named_child(clause, |pred| {
                if let Some(raw_left) = pred.child_by_field_id(field_ids().left)
                    && let Some(bound_list) = pred.child_by_field_id(field_ids().bounds)
                {
                    let left = if raw_left.kind_id() == kinds().higher_ranked_trait_bound {
                        raw_left
                            .child_by_field_id(field_ids().type_kw)
                            .unwrap_or(raw_left)
                    } else {
                        raw_left
                    };
                    let left_text = left.text(src).to_owned();
                    if scope.generics.contains_key(&left_text) {
                        bounds.push((left_text, bound_list));
                    } else {
                        let keys = assoc_where_keys(left, src);
                        if !keys.is_empty() {
                            assoc_bounds.push((keys, bound_list));
                        }
                    }
                }
            });
        }
    });
}

/// Extracts `(owner, assoc)` lookup keys from an associated-type `where` predicate left-hand
/// side (`<F as Parser<I>>::Error` -> `[("Parser", "Error"), ("F", "Error")]`,
/// `F::Error` -> `[("F", "Error")]`).
fn assoc_where_keys(left: AstNode<'_>, src: &str) -> Vec<(String, String)> {
    let ks = kinds();
    let target = if left.kind_id() == ks.generic_type {
        let Some(inner) = left.child_by_field_id(field_ids().type_kw) else {
            return Vec::new();
        };
        inner
    } else {
        left
    };
    if target.kind_id() != ks.scoped_type_identifier {
        return Vec::new();
    }
    let (Some(path), Some(name)) = (
        target.child_by_field_id(field_ids().path),
        target.child_by_field_id(field_ids().name),
    ) else {
        return Vec::new();
    };
    let assoc = name.text(src).to_owned();
    let mut keys = Vec::new();
    if path.kind_id() == ks.bracketed_type
        && let Some(qual) = path.named_child(0)
        && qual.kind_id() == ks.qualified_type
    {
        if let Some(alias) = qual.child_by_field_id(field_ids().alias)
            && let Some(trait_name) = path_segments(alias, src).last().cloned()
        {
            keys.push((trait_name, assoc.clone()));
        }
        if let Some(ty) = qual.child_by_field_id(field_ids().type_kw)
            && let Some(param) = path_segments(ty, src).last().cloned()
        {
            keys.push((param, assoc));
        }
        return keys;
    }
    let segs = path_segments(path, src);
    if let [param] = segs.as_slice() {
        keys.push((param.clone(), assoc));
    }
    keys
}

/// Whether the type `node` mentions `Self` (`&Self`, `Self::Item`, `Option<Self>`).
fn mentions_self(node: AstNode<'_>, src: &str) -> bool {
    node.text(src)
        .split(|ch: char| !ch.is_alphanumeric() && ch != '_')
        .any(|word| word == "Self")
}

/// Strips references, pointers, and std transparent wrappers (`Box<T>`, `Rc<T>`, `Arc<T>`,
/// `Pin<T>`, `Cow<T>`, `ManuallyDrop<T>`) from an `impl` target type.
/// Peels leading `&`/`*` reference/pointer layers and, when wrapping a concrete (non-generic)
/// type, transparent smart-pointer wrappers (`Box<T>`, `Rc<T>`, `Arc<T>`, `Pin<T>`, `Cow<T>`,
/// `ManuallyDrop<T>`) from an `impl` target type.
fn peel_impl_type<'tree>(node: AstNode<'tree>, src: &str, generics: &[String]) -> AstNode<'tree> {
    let ks = kinds();
    let mut current = node;
    loop {
        let cur_kind = current.kind_id();
        if (cur_kind == ks.reference_type || cur_kind == ks.pointer_type)
            && let Some(inner) = current.child_by_field_id(field_ids().type_kw)
        {
            current = inner;
            continue;
        }
        if cur_kind == ks.generic_type
            && let Some(last) = path_segments(current, src).last()
            && is_impl_transparent_wrapper(last)
            && let Some(arg_list) = current.child_by_field_id(field_ids().type_arguments)
            && let Some(first_ty) = arg_list.named_children().find(|arg| {
                let arg_kind = arg.kind_id();
                arg_kind != ks.lifetime && arg_kind != ks.type_binding && !ks.is_literal(arg_kind)
            })
        {
            let inner = peel_impl_type(first_ty, src, generics);
            let is_generic_param = inner.kind_id() == ks.type_identifier
                && generics.iter().any(|param| param == inner.text(src));
            let is_builtin_target =
                inner.kind_id() == ks.array_type || inner.kind_id() == ks.primitive_type;
            if !is_generic_param && !is_builtin_target {
                current = inner;
                continue;
            }
        }
        break;
    }
    current
}

/// Returns the principal trait name of a `dyn Trait + ...` type.
fn dyn_trait_name(node: AstNode<'_>, src: &str) -> Option<String> {
    if node.kind_id() == kinds().dynamic_type {
        let inner = node
            .child_by_field_id(field_ids().trait_kw)
            .or_else(|| node.named_child(0))?;
        return path_segments(inner, src).last().cloned();
    }
    for child in node.named_children() {
        if let Some(name) = dyn_trait_name(child, src) {
            return Some(name);
        }
    }
    None
}

/// Whether a lowered type string names a type of another crate (see the module docs):
/// crate-local types are lowered to bare names, never dotted.
pub(crate) fn is_external_text(text: &str) -> bool {
    text.contains("#ext") || (text.contains('.') && !text.contains('#'))
}

/// The type parameters of a function, each with its workspace trait bound (`"T: Buf"`)
/// when it has one, followed by the bounded parameters of the enclosing `impl`
/// (`impl<T: Buf> Buf for Take<T>`): the core types a receiver of type `T` (`self.inner`)
/// as its bound.
fn bounded_type_params(own: &[String], scope: &Scope) -> Vec<String> {
    let bound_of = |param: &str| {
        scope
            .generics
            .get(param)
            .and_then(Option::as_deref)
            .filter(|bound| {
                !bound.contains('#') && !is_external_text(bound) && !bound.starts_with("func(")
            })
    };
    let mut out: Vec<String> = own
        .iter()
        .map(|param| {
            bound_of(param).map_or_else(|| param.clone(), |bound| format!("{param}: {bound}"))
        })
        .collect();
    for param in scope.generics.keys() {
        if !own.contains(param)
            && let Some(bound) = bound_of(param)
        {
            out.push(format!("{param}: {bound}"));
        }
    }
    out
}

/// Whether `root` is a standard-library crate.
pub(crate) fn is_std_root(root: &str) -> bool {
    matches!(root, "std" | "core" | "alloc" | "proc_macro")
}

/// Removes all whitespace from `text` (`pub( crate )` -> `pub(crate)`).
fn collapse_spaces(text: &str) -> String {
    text.chars().filter(|ch| !ch.is_whitespace()).collect()
}

#[cfg(test)]
mod tests {
    use uhdiff_hir::hir::{BindingSource, CallableKind, TypeKind};

    // These tests pin the chain model: the names a receiver gets where expression typing
    // has nothing to say (a type declared in another file). Expression typing has its own
    // tests in `infer.rs`, `std_sigs.rs` and `tests/synthetic_rust.rs`.
    use crate::body::infer::chain_model_file as file;

    #[test]
    fn extracts_rust_imports_types_impls_bindings_and_calls() {
        let source = concat!(
            "use std::collections::{HashMap, HashSet as Set};\n",
            "use crate::util::*;\n",
            "use crate::store::Store;\n",
            "\n",
            "struct Server<T> { store: Store<T>, items: Vec<Item> }\n",
            "trait Runner { fn run(&self); }\n",
            "\n",
            "impl<T> Server<T> {\n",
            "    fn run(&self, items: Vec<Item>) -> usize {\n",
            "        let st = self.store;\n",
            "        for item in items {\n",
            "            item.process();\n",
            "        }\n",
            "        build::<i32>(st)\n",
            "    }\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let internal: Vec<_> = hir
            .imports
            .iter()
            .filter(|import| import.path.starts_with("crate"))
            .map(|import| {
                (
                    import.path.as_str(),
                    import.symbol.as_deref(),
                    import.is_glob,
                )
            })
            .collect();
        assert_eq!(
            internal,
            [
                ("crate::store", Some("Store"), false),
                ("crate::util", None, true)
            ],
            "a crate-internal type is imported, and so is a module glob"
        );
        assert_eq!(hir.imports[0].path, "std::collections");
        assert_eq!(hir.imports[0].symbol.as_deref(), Some("HashMap"));
        assert_eq!(hir.imports[1].alias.as_deref(), Some("Set"));

        assert_eq!(hir.types.len(), 2);
        assert_eq!(hir.types[0].kind, TypeKind::Struct);
        assert_eq!(hir.types[0].type_params, ["T"]);
        assert!(
            hir.types[0]
                .fields
                .iter()
                .any(|field| field.name.as_deref() == Some("items#elem")
                    && field.type_name == "Item")
        );
        assert_eq!(hir.types[1].kind, TypeKind::Interface);
        assert_eq!(hir.types[1].methods, ["run"]);

        assert_eq!(hir.callables.len(), 2);
        assert_eq!(hir.callables[0].owner_type.as_deref(), Some("Runner"));
        assert!(
            !hir.callables[0].has_body,
            "a trait method signature is a requirement"
        );
        assert_eq!(hir.callables[1].kind, CallableKind::Method);
        assert_eq!(hir.callables[1].owner_type.as_deref(), Some("Server"));
        assert!(hir.callables[1].has_body);

        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "st"
                && binding.source
                    == BindingSource::FieldAccess {
                        expr: "self.store".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "item"
                && binding.source
                    == BindingSource::FieldAccess {
                        expr: "items#elem".to_owned(),
                    }
        }));

        let build = hir
            .calls
            .iter()
            .find(|call| call.callee == "build")
            .expect("turbofish call");
        assert_eq!(build.type_args, ["i32"]);
    }

    #[test]
    fn lowers_nested_fns_const_blocks_and_err_payloads() {
        let source = concat!(
            "struct V;\n",
            "struct E;\n",
            "impl E { fn handle(self) {} }\n",
            "impl V {\n",
            "    fn try_grow(&mut self) -> Result<(), E> { Ok(()) }\n",
            "    fn insert(&mut self) {\n",
            "        fn assert_failed() {}\n",
            "        assert_failed();\n",
            "        if let Err(error) = self.try_grow() { error.handle(); }\n",
            "    }\n",
            "}\n",
            "const _: () = { struct Hidden; impl Hidden { fn provide(&self) {} } };\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let nested = hir
            .callables
            .iter()
            .find(|callable| callable.name == "insert.assert_failed")
            .expect("nested fn is a callable qualified by its enclosing fn");
        assert_eq!(nested.owner_type.as_deref(), Some("V"));
        assert!(
            hir.calls
                .iter()
                .any(|call| call.callee == "insert.assert_failed" && call.qualifier.is_none())
        );

        assert!(
            hir.callables
                .iter()
                .any(|callable| callable.name == "provide"
                    && callable.owner_type.as_deref() == Some("_#L12.Hidden"))
        );

        let try_grow = hir
            .callables
            .iter()
            .find(|callable| callable.name == "try_grow")
            .expect("try_grow");
        assert_eq!(try_grow.return_types.get(3).map(String::as_str), Some("E"));
        assert!(hir.bindings.iter().any(|binding| {
            matches!(
                &binding.source,
                BindingSource::CallReturn {
                    expr: _,
                    return_index: 3,
                }
            )
        }));
    }

    #[test]
    fn macro_rules_are_callables_whose_invocations_and_fixed_calls_are_edges() {
        let source = concat!(
            "fn helper() {}\n",
            "macro_rules! get {\n",
            "    ($this:ident, $ty:ty) => {{\n",
            "        $this.advance();\n",
            "        <$ty>::parse();\n",
            "        $crate::helper()\n",
            "    }};\n",
            "    ($($x:expr),*) => { helper($($x),*) };\n",
            "}\n",
            "fn run(buf: u8) { get!(buf, u8); }\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let names: Vec<_> = hir
            .callables
            .iter()
            .map(|call| call.name.as_str())
            .collect();
        assert_eq!(names, ["helper", "get", "run"]);
        let calls: Vec<_> = hir
            .calls
            .iter()
            .map(|call| {
                (
                    call.enclosing_callable,
                    call.callee.as_str(),
                    call.span.start_line,
                )
            })
            .collect();
        assert!(
            hir.calls.iter().any(|call| {
                call.enclosing_callable == Some(1)
                    && call.callee == "helper"
                    && call.qualifier.as_deref() == Some("crate")
                    && call.qualifier_is_path
                    && call.span.start_line == 6
            }),
            "expected crate::helper call on line 6: {calls:?}"
        );
        assert!(calls.contains(&(Some(2), "get", 10)));
        assert!(
            !calls
                .iter()
                .any(|(_, callee, _)| matches!(*callee, "advance" | "parse")),
            "calls built from metavariables are dropped: {calls:?}"
        );
    }

    #[test]
    fn emits_trait_requirements_impl_supertypes_and_internal_fn_imports() {
        let source = concat!(
            "use crate::util::helper;\n",
            "use super::Thing;\n",
            "trait Shape { fn area(&self, scale: u32) -> u64; fn same(&self, other: &Self); }\n",
            "struct Square;\n",
            "impl Shape for Square {\n",
            "    fn area(&self, scale: u32) -> u64 { helper() }\n",
            "    fn same(&self, other: &Self) {}\n",
            "}\n",
            "trait Make { fn make() -> Self; }\n",
            "impl Make for Square { fn make() -> Self { Square } }\n",
            "impl Square { fn new() -> Self { Square } }\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let import = hir
            .imports
            .iter()
            .find(|import| import.symbol.as_deref() == Some("helper"))
            .expect("internal fn import");
        assert_eq!(import.path, "crate::util");
        assert!(
            hir.imports
                .iter()
                .any(|other| other.path == "super" && other.symbol.as_deref() == Some("Thing"))
        );

        let area = hir
            .callables
            .iter()
            .find(|callable| callable.name == "area" && !callable.has_body)
            .expect("bodyless trait requirement");
        assert_eq!(area.owner_type.as_deref(), Some("Shape"));
        assert_eq!(area.return_types.first().map(String::as_str), Some("u64"));
        assert_eq!(
            area.params.first().map(|param| param.type_name.as_str()),
            Some("u32")
        );

        let square = hir
            .types
            .iter()
            .find(|decl| decl.name == "Square")
            .expect("Square");
        assert!(
            square
                .fields
                .iter()
                .any(|field| field.name.is_none() && field.type_name == "Shape"),
            "`impl Shape for Square` makes Square a nominal Shape"
        );

        // `T::make()` on a `T: Make` runs each implementer's `make`; `Square::new` is static.
        let is_static = |owner: &str, name: &str| {
            hir.callables
                .iter()
                .find(|callable| {
                    callable.name == name && callable.owner_type.as_deref() == Some(owner)
                })
                .map(|callable| callable.is_static)
        };
        assert_eq!(is_static("Make", "make"), Some(false));
        assert_eq!(is_static("Square", "make"), Some(false));
        assert_eq!(is_static("Square", "new"), Some(true));
    }
}

#[cfg(test)]
mod import_tests {
    use uhdiff_hir::hir::BindingSource;

    // As in `tests` above: the chain model alone.
    use crate::body::infer::chain_model_file as file;
    use crate::context::internal_import_candidates;

    #[test]
    fn extern_crates_are_imports_and_external_paths_keep_their_qualifier() {
        let source = concat!(
            "pub extern crate helper_searcher as searcher;\n",
            "extern crate log;\n",
            "fn run() { helper::searcher::MmapChoice::auto(); std::mem::take(&mut 1); }\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let imports: Vec<_> = hir
            .imports
            .iter()
            .map(|import| (import.path.as_str(), import.alias.as_deref()))
            .collect();
        assert!(imports.contains(&("helper_searcher", Some("searcher"))));
        assert!(imports.contains(&("log", None)));
        let calls: Vec<_> = hir
            .calls
            .iter()
            .map(|call| (call.qualifier.as_deref(), call.callee.as_str()))
            .collect();
        assert!(calls.contains(&(Some("helper::searcher::MmapChoice"), "auto")));
        // A std path keeps its module (`std::mem`, aliased `std__mem`), not the crate root.
        assert!(calls.contains(&(Some("std__mem"), "take")));
        assert!(!calls.contains(&(Some("std"), "take")));
    }

    /// XL3-2: `use pb::x_client::XClient;` through a module that includes generated code
    /// is an import (spelled from the file module), as `use crate::pb::..` is; a path
    /// through an ordinary inline module names an item of this file and is none.
    #[test]
    fn a_use_through_a_generated_inline_module_is_an_import() {
        let source = concat!(
            "pub mod pb { tonic::include_proto!(\"chat.v1\"); }\n",
            "mod plain { pub struct Local; pub mod deep { pub struct Deeper; } }\n",
            "use pb::chat_client::ChatClient;\n",
            "use pb::Msg;\n",
            "use plain::Local;\n",
            "use plain::deep::Deeper;\n",
            "fn run() {}\n",
        );
        let hir = file(source).expect("valid Rust should extract");
        let imports: Vec<_> = hir
            .imports
            .iter()
            .map(|import| (import.path.as_str(), import.symbol.as_deref()))
            .collect();
        assert!(
            imports.contains(&("self::pb::chat_client", Some("ChatClient"))),
            "{imports:?}"
        );
        assert!(imports.contains(&("self::pb", Some("Msg"))), "{imports:?}");
        assert!(
            !imports
                .iter()
                .any(|(_, symbol)| matches!(*symbol, Some("Local" | "Deeper"))),
            "{imports:?}"
        );
    }

    #[test]
    fn imported_constants_bring_their_elements() {
        let hir = file("use crate::flags::defs::FLAGS;\nfn run() {}\n")
            .expect("valid Rust should extract");

        let symbols: Vec<_> = hir
            .imports
            .iter()
            .filter(|import| import.path == "crate::flags::defs")
            .filter_map(|import| import.symbol.as_deref())
            .collect();
        assert_eq!(symbols, ["FLAGS#elem", "FLAGS"]);
    }

    #[test]
    fn grouped_internal_imports_keep_every_item_and_alias() {
        let source = concat!(
            "use crate::x::{self, A, b::{C, D as E}, f as g};\n",
            "use super::y::{Z, w};\n",
            "use crate::{Root, helper};\n",
            "fn run() {}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let imports: Vec<_> = hir
            .imports
            .iter()
            .map(|import| {
                (
                    import.path.as_str(),
                    import.symbol.as_deref(),
                    import.alias.as_deref(),
                )
            })
            .collect();
        for expected in [
            ("crate", Some("x"), None),
            ("crate::x", Some("A"), None),
            ("crate::x::b", Some("C"), None),
            ("crate::x::b", Some("D"), Some("E")),
            ("crate::x", Some("f"), Some("g")),
            ("super::y", Some("Z"), None),
            ("super::y", Some("w"), None),
            ("crate", Some("helper"), None),
            // A crate-root type is found through the root's `pub use` globs.
            ("crate", Some("Root"), None),
        ] {
            assert!(imports.contains(&expected), "{expected:?} in {imports:?}");
        }
    }

    #[test]
    fn a_match_value_is_its_first_typed_arm() {
        let source = concat!(
            "fn run(k: u8) {\n",
            "    let mat = match find() { Lookup::Match(mat) => mat, _ => panic!() };\n",
            "    let other = match k { 0 => return, _ => make() };\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let sources = |name: &str| -> Vec<String> {
            hir.bindings
                .iter()
                .filter(|binding| binding.name == name)
                .map(|binding| format!("{:?}", binding.source))
                .collect()
        };
        // The arm's own `mat` and the `let`'s `mat` both name the payload.
        let mat = sources("mat");
        assert_eq!(
            mat.iter()
                .filter(|text| text.contains("find().Match#0"))
                .count(),
            2,
            "{mat:?}"
        );
        assert!(sources("other").iter().any(|text| text.contains("make()")));
    }

    #[test]
    fn macro_arguments_and_statements_are_calls_on_their_own_lines() {
        let source = concat!(
            "fn run(this: u8) {\n",
            "    tri!(\n",
            "        begin(this));\n",
            "    guard! {\n",
            "        this.eat();\n",
            "        let ret = make(this);\n",
            "    }\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let calls: Vec<_> = hir
            .calls
            .iter()
            .map(|call| (call.callee.as_str(), call.span.start_line))
            .collect();
        for expected in [("begin", 3), ("eat", 5), ("make", 6)] {
            assert!(calls.contains(&expected), "{expected:?} in {calls:?}");
        }
    }

    #[test]
    fn inline_mod_items_are_named_through_their_module() {
        let source = concat!(
            "mod scalar {\n",
            "    pub fn iadd() {}\n",
            "}\n",
            "mod small {\n",
            "    pub fn iadd() { super::scalar::iadd(); }\n",
            "    pub fn add() { iadd(); scalar::iadd(); }\n",
            "}\n",
            "pub mod sinks {\n",
            "    pub struct UTF8;\n",
            "    impl UTF8 { fn matched(&self) {} }\n",
            "    pub fn helper() {}\n",
            "}\n",
            "fn run() { small::add(); }\n",
            "#[cfg(test)]\n",
            "mod tests {\n",
            "    pub struct TempDir;\n",
            "    fn test_run() {}\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let callables: Vec<_> = hir
            .callables
            .iter()
            .map(|callable| (callable.owner_type.as_deref(), callable.name.as_str()))
            .collect();
        for expected in [
            (None, "scalar.iadd"),
            (None, "small.iadd"),
            // A name no other function of the file has stays bare.
            (None, "add"),
            (Some("sinks.UTF8"), "matched"),
            // A `pub` module's function is called from other files by its bare name.
            (None, "helper"),
            (None, "run"),
            // A test keeps the name it is written with.
            (None, "test_run"),
        ] {
            assert!(
                callables.contains(&expected),
                "{expected:?} in {callables:?}"
            );
        }
        assert!(hir.types.iter().any(|ty| ty.name == "sinks.UTF8"));
        assert!(hir.types.iter().any(|ty| ty.name == "TempDir"));
        let calls: Vec<_> = hir
            .calls
            .iter()
            .map(|call| (call.callee.as_str(), call.span.start_line))
            .collect();
        for expected in [
            ("scalar.iadd", 5),
            ("small.iadd", 6),
            ("scalar.iadd", 6),
            ("add", 13),
        ] {
            assert!(calls.contains(&expected), "{expected:?} in {calls:?}");
        }
    }

    #[test]
    fn unsafe_block_values_and_parenthesized_types_are_typed() {
        let source = concat!(
            "trait StdError { fn source(&self) {} }\n",
            "struct Imp;\n",
            "impl Imp {\n",
            "    fn error(&self) -> &(dyn StdError + Send + 'static) { todo!() }\n",
            "    fn debug(&self) {\n",
            "        let error = unsafe { self.error() };\n",
            "        error.source();\n",
            "    }\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let error_fn = hir
            .callables
            .iter()
            .find(|callable| callable.name == "error")
            .expect("error is extracted");
        assert_eq!(
            error_fn.return_types.first().map(String::as_str),
            Some("StdError")
        );
        assert!(
            hir.bindings.iter().any(|binding| binding.name == "error"),
            "{:?}",
            hir.bindings
        );
    }

    #[test]
    fn a_file_function_passed_as_a_value_is_a_call_unless_a_local_shadows_it() {
        let source = concat!(
            "fn hello() {}\n",
            "fn m() {}\n",
            "fn main() {\n",
            "    serve(service_fn(hello));\n",
            "    let m = (1, 2);\n",
            "    keep(m);\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let callees: Vec<_> = hir.calls.iter().map(|call| call.callee.as_str()).collect();
        assert!(callees.contains(&"hello"), "{callees:?}");
        assert!(!callees.contains(&"m"), "{callees:?}");
        assert!(
            hir.calls.iter().all(|call| call.callback_args.is_empty()
                || call.callback_args.iter().all(|arg| arg != "hello")),
            "hello is a call, not a callback name for the directory"
        );
    }

    #[test]
    fn a_call_through_a_bounded_associated_type_names_the_bound_trait() {
        let source = concat!(
            "pub trait Mode { fn bind<T>(f: impl FnOnce() -> T) -> T; }\n",
            "pub trait OutputMode { type Output: Mode; type Raw; }\n",
            "pub trait Other { type Output: Mode; }\n",
            "fn one<OM: OutputMode>() -> u8 { OM::Output::bind(|| 1) }\n",
            "fn two<OM: OutputMode + Other>() -> u8 { OM::Output::bind(|| 2) }\n",
            "fn none<OM>() -> u8 { OM::Output::bind(|| 3) }\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let assoc: Vec<_> = hir.types[1]
            .fields
            .iter()
            .map(|field| (field.name.as_deref(), field.type_name.as_str()))
            .collect();
        assert_eq!(assoc, [(Some("#assoc.Output"), "Mode")]);
        let qualifiers: Vec<_> = hir
            .calls
            .iter()
            .filter(|call| call.callee == "bind")
            .map(|call| call.qualifier.as_deref())
            .collect();
        assert_eq!(
            qualifiers,
            [
                Some("OutputMode.Output#assoc"),
                Some("OM.Output#assoc"),
                Some("OM.Output#assoc"),
            ]
        );
    }

    #[test]
    fn an_alias_in_an_inline_module_names_its_item_only_there() {
        let source = concat!(
            "mod a {\n",
            "    use crate::x::Thing as Run;\n",
            "    pub fn g() { Run::make(); }\n",
            "}\n",
            "fn f() { Run::make(); }\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let qualifiers: Vec<_> = hir
            .calls
            .iter()
            .map(|call| (call.qualifier.as_deref(), call.span.start_line))
            .collect();
        // Inside `mod a` the renamed import is spelled by its full path (bound by a
        // synthesized import), so no same-named item of the file can capture it.
        assert_eq!(
            qualifiers,
            [(Some("crate__x__Thing"), 3), (Some("Run"), 5)],
            "outside `mod a`, `Run` is not its alias"
        );
    }

    #[test]
    fn an_untyped_closure_parameter_shadows_a_same_named_fn() {
        let source = concat!(
            "fn string() -> String { String::new() }\n",
            "fn g() {\n",
            "    let one = |string| string(1);\n",
            "    let two = |(string, Some(rest)), _| string.push(rest);\n",
            "    string();\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let bare: Vec<_> = hir
            .calls
            .iter()
            .filter(|call| call.callee == "string")
            .map(|call| call.span.start_line)
            .collect();
        // The call through the parameter is recorded too (RUST3-2: never dropped), with the
        // parameter declared as a local of unknown type over the closure only, so that the
        // core reports a call through a local value and never reaches `fn string`.
        assert_eq!(bare, [3, 5]);
        let locals: Vec<_> = hir
            .bindings
            .iter()
            .filter(|binding| binding.name == "string")
            .map(|binding| {
                (
                    binding.source.clone(),
                    binding.scope_span.start_line,
                    binding.scope_span.end_line,
                )
            })
            .collect();
        assert_eq!(
            locals,
            [(
                BindingSource::ExplicitType {
                    type_name: "#unknown".to_owned()
                },
                3,
                3
            )],
            "a call through a closure parameter names no fn"
        );
    }

    #[test]
    fn a_private_module_glob_is_a_private_glob_import() {
        let source = concat!(
            "mod traits;\n",
            "use crate::traits::*;\n",
            "use self::Kind::*;\n",
            "pub enum Kind { A }\n",
            "pub fn f() -> Kind { A }\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let globs: Vec<_> = hir
            .imports
            .iter()
            .filter(|import| import.is_glob)
            .map(|import| (import.path.as_str(), import.is_private))
            .collect();
        assert_eq!(globs, [("crate::traits", true)]);
    }

    #[test]
    fn a_use_in_an_inline_module_is_spelled_from_the_file_module() {
        let source = concat!(
            "mod tests {\n",
            "    use crate::error::*;\n",
            "    use super::streaming::*;\n",
            "    pub use super::helper;\n",
            "    use self::inner::f;\n",
            "    fn unquote() {\n",
            "        use crate::character::complete::*;\n",
            "        one_of();\n",
            "    }\n",
            "    mod deeper {\n",
            "        use super::super::x::*;\n",
            "        use crate::y::*;\n",
            "    }\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let imports: Vec<_> = hir
            .imports
            .iter()
            .filter(|import| import.span.start_line > 1)
            .map(|import| {
                (
                    import.path.as_str(),
                    import.symbol.as_deref(),
                    import.is_private,
                    import.span.start_line,
                )
            })
            .collect();
        assert_eq!(
            imports,
            [
                ("self", Some("helper"), true, 4),
                ("self::tests::inner", Some("f"), true, 5),
                ("crate::error", None, true, 2),
                ("self::streaming", None, true, 3),
                ("crate::character::complete", None, true, 7),
                ("self::x", None, true, 11),
                ("crate::y", None, true, 12),
            ],
            "every `self`/`super` path of an inline mod is spelled from the file module"
        );
    }

    #[test]
    fn only_a_pub_use_is_a_public_import() {
        let source = concat!(
            "mod internal;\n",
            "pub use self::internal::*;\n",
            "pub use crate::internal::Shown;\n",
            "use crate::internal::Hidden;\n",
            "use std::fmt::Debug;\n",
            "pub fn f(h: Hidden) -> usize { std::mem::size_of_val(&h) }\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let public: Vec<_> = hir
            .imports
            .iter()
            .filter(|import| !import.is_private)
            .map(|import| (import.path.as_str(), import.symbol.as_deref()))
            .collect();
        assert_eq!(
            public,
            [("crate::internal", Some("Shown")), ("self::internal", None)]
        );
        assert!(
            hir.imports
                .iter()
                .any(|import| import.symbol.as_deref() == Some("Hidden") && import.is_private)
        );
    }

    #[test]
    fn a_type_path_through_a_file_module_imports_the_type_of_that_module() {
        let source = concat!(
            "mod role;\n",
            "pub struct Client;\n",
            "pub struct Conn { role: role::Client, own: Client }\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let fields: Vec<_> = hir.types[1]
            .fields
            .iter()
            .map(|field| field.type_name.as_str())
            .collect();
        assert_eq!(fields, ["self::role::Client", "Client"]);
        assert!(hir.imports.iter().any(|import| import.path == "self::role"
            && import.symbol.as_deref() == Some("Client")
            && import.alias.as_deref() == Some("self::role::Client")));
    }

    #[test]
    fn alias_targets_and_function_types_reference_the_crate_types_they_name() {
        let source = concat!(
            "pub struct Error;\n",
            "pub struct Bytes;\n",
            "pub type Result<T> = core::result::Result<T, Error>;\n",
            "pub enum Err<E> { Error(E) }\n",
            "pub type IResult<I, O> = Result<(I, O), Err<Bytes>>;\n",
            "pub struct Vtable { clone: unsafe fn(&Bytes, usize) -> Error }\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let refs = |name: &str| -> Vec<String> {
            hir.types
                .iter()
                .filter(|ty| ty.name == name)
                .flat_map(|ty| ty.fields.iter().map(|field| field.type_name.clone()))
                .collect()
        };
        assert_eq!(refs("Result"), ["Error"]);
        assert_eq!(refs("IResult"), ["Err", "Bytes"]);
        assert_eq!(
            refs("Vtable"),
            ["func(Bytes, usize) -> Error", "Bytes", "Error"]
        );
    }

    #[test]
    fn items_of_item_position_macros_are_items() {
        let source = concat!(
            "cfg_server! {\n",
            "    pub struct Server;\n",
            "    cfg_http1! {\n",
            "        impl Server { fn new() -> Self { make() } }\n",
            "    }\n",
            "}\n",
            "mod inner {\n",
            "    pin_project! { struct Fut { #[pin] f: u8 } }\n",
            "}\n",
            "bitflags! { struct Flags: u32 { const A = 1; } }\n",
            "ffi_fn! { fn hyper_free(x: u8) -> u8 { x } ?= 0 }\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let types: Vec<_> = hir.types.iter().map(|ty| ty.name.as_str()).collect();
        assert_eq!(types, ["Server", "inner.Fut", "Flags"]);
        let callables: Vec<_> = hir
            .callables
            .iter()
            .map(|callable| (callable.name.as_str(), callable.span.start_line))
            .collect();
        assert!(callables.contains(&("new", 4)), "{callables:?}");
        assert!(
            !callables.iter().any(|(name, _line)| *name == "hyper_free"),
            "{callables:?}"
        );
        assert!(
            hir.calls
                .iter()
                .any(|call| call.callee == "make" && call.span.start_line == 4)
        );
    }

    #[test]
    fn paths_to_inline_mod_types_name_them_through_their_module() {
        let source = concat!(
            "mod client {\n",
            "    pub trait Exec: sealed_client::Sealed {}\n",
            "    mod sealed_client { pub trait Sealed {} }\n",
            "}\n",
            "mod server {\n",
            "    pub trait Exec: sealed::Sealed {}\n",
            "    mod sealed { pub trait Sealed {} }\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let supertraits: Vec<_> = hir
            .types
            .iter()
            .filter(|ty| ty.name.ends_with("Exec"))
            .map(|ty| {
                let bounds: Vec<_> = ty
                    .fields
                    .iter()
                    .map(|field| field.type_name.as_str())
                    .collect();
                (ty.name.as_str(), bounds)
            })
            .collect();
        assert_eq!(
            supertraits,
            [
                ("client.Exec", vec!["client.sealed_client.Sealed"]),
                ("server.Exec", vec!["server.sealed.Sealed"]),
            ]
        );
    }

    #[test]
    fn glob_files_name_only_conventional_type_parameters_of_fields() {
        let source = concat!(
            "use super::*;\n",
            "struct Cloned<I> { base: I }\n",
            "struct Wrap<Item> { item: Item }\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let fields: Vec<_> = hir
            .types
            .iter()
            .flat_map(|ty| &ty.fields)
            .filter_map(|field| Some((field.name.as_deref()?, field.type_name.as_str())))
            .collect();
        assert_eq!(
            fields,
            [("base", "I"), ("item", "Item#generic")],
            "`Item` may be a type the glob imports, `I` is a parameter"
        );
    }

    #[test]
    fn maps_module_paths_to_files() {
        assert_eq!(
            internal_import_candidates("src/buf/chain.rs", "crate::buf::buf_impl"),
            [
                "src/buf/buf_impl.rs",
                "src/buf/buf_impl/mod.rs",
                "src/buf.rs",
                "src/buf/mod.rs",
                "src/lib.rs",
                "src/main.rs"
            ]
        );
        assert_eq!(
            internal_import_candidates("src/buf/mod.rs", "self::chain"),
            [
                "src/buf/chain.rs",
                "src/buf/chain/mod.rs",
                "src/buf.rs",
                "src/buf/mod.rs",
                "src/lib.rs",
                "src/main.rs"
            ]
        );
        assert_eq!(
            internal_import_candidates("x/src/buf/chain.rs", "super"),
            [
                "x/src/buf.rs",
                "x/src/buf/mod.rs",
                "x/src/lib.rs",
                "x/src/main.rs",
                "x/src/x.rs"
            ]
        );
        assert_eq!(
            internal_import_candidates("src/buf/chain.rs", "crate"),
            ["src/lib.rs", "src/main.rs"]
        );
        assert_eq!(
            internal_import_candidates("src/bin/tool.rs", "crate::util"),
            ["src/bin/tool.rs"]
        );
        assert_eq!(
            internal_import_candidates("src/lib.rs", "std::mem"),
            Vec::<String>::new()
        );
    }

    #[test]
    fn a_trait_impl_on_a_type_declared_elsewhere_is_recorded() {
        let source = concat!(
            "use super::float::ExtendedFloat;\n",
            "use crate::error;\n",
            "trait Cache {}\n",
            "trait Convert<E> {}\n",
            "struct Local;\n",
            "impl Cache for ExtendedFloat {}\n",
            "impl<I> Convert<error::Error<I>> for error::Error<(I, usize)> {}\n",
            "impl Cache for Local {}\n",
            "impl<T: Clone> Cache for T {}\n",
            "impl Cache for std::path::Path {}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let recorded: Vec<(&str, &str)> = hir
            .trait_impls
            .iter()
            .map(|imp| (imp.owner.as_str(), imp.supertype.as_str()))
            .collect();
        assert_eq!(
            recorded,
            [
                ("ExtendedFloat", "Cache"),
                ("crate::error::Error", "Convert")
            ]
        );
        let local = hir
            .types
            .iter()
            .find(|decl| decl.name == "Local")
            .expect("Local is declared here");
        assert!(local.fields.iter().any(|field| field.type_name == "Cache"));
    }

    #[test]
    fn every_member_of_a_trait_impl_records_its_trait() {
        let source = concat!(
            "trait Buf { fn chunk(&self); }\n",
            "struct S;\n",
            "impl S { fn own(&self) {} }\n",
            "impl Clone for S { fn clone(&self) -> Self { S } }\n",
            "impl<T: Clone> Buf for T { fn chunk(&self) {} }\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let implements = |name: &str| {
            // The first that records one: the trait's own `chunk` declaration records none.
            hir.callables
                .iter()
                .filter(|callable| callable.name == name)
                .find_map(|callable| callable.implements.clone())
        };
        assert_eq!(implements("own"), None);
        assert!(implements("clone").is_some_and(|text| text.starts_with("Clone")));
        assert!(implements("chunk").is_some_and(|text| text == "Buf"));
    }

    #[test]
    fn a_multi_bound_type_parameter_records_every_bound() {
        let source = concat!(
            "trait Buf { fn chunk(&self); }\n",
            "trait Sink { fn put(&self); }\n",
            "fn two<B: Buf + Clone + Send>(b: B) {}\n",
            "fn split<'a, B: Buf + 'a>(b: B) where B: Sink + ?Sized {}\n",
            "fn one<B: Buf + Send>(b: B) {}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let param = |callable_name: &str| {
            hir.callables
                .iter()
                .find(|callable| callable.name == callable_name)
                .and_then(|callable| callable.params.first())
                .expect("the function has a parameter")
        };
        let two = param("two");
        assert_eq!(two.type_name, "Buf");
        assert_eq!(two.bounds.len(), 2);
        assert_eq!(two.bounds.first().map(String::as_str), Some("Buf"));
        assert!(two.bounds.get(1).is_some_and(|text| text.contains("Clone")));
        assert_eq!(param("split").bounds, ["Buf", "Sink"]);
        assert_eq!(param("one").bounds, Vec::<String>::new());
        let binding = hir
            .bindings
            .iter()
            .find(|binding| binding.name == "b" && binding.bounds.len() == 2)
            .expect("the parameter binding records its bounds");
        assert!(matches!(
            &binding.source,
            BindingSource::ExplicitType { type_name } if type_name == "Buf"
        ));
    }

    #[test]
    fn arbitrary_self_slice_and_dyn_inherent_impls_lower_cleanly() {
        let source = concat!(
            "use std::pin::Pin;\n",
            "trait Io { fn type_id(&self) -> u32 { 0 } }\n",
            "impl dyn Io + Send {\n",
            "    fn is_t(&self) -> bool { self.type_id() == 0 }\n",
            "    fn downcast(self: Box<Self>) -> bool { self.is_t() }\n",
            "}\n",
            "struct Conn;\n",
            "impl Conn {\n",
            "    fn poll(mut self: Pin<&mut Self>) { self.poll(); }\n",
            "}\n",
            "trait Input { fn take_split(&self, i: usize); }\n",
            "impl Input for &[u8] {\n",
            "    fn take_split(&self, i: usize) { self.take_split(i); }\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let find_fn = |name: &str| {
            hir.callables
                .iter()
                .find(|callable| callable.name == name)
                .expect("callable should exist")
        };
        assert_eq!(find_fn("is_t").owner_type.as_deref(), Some("Io"));
        assert!(!find_fn("downcast").is_static);
        assert_eq!(find_fn("downcast").params.len(), 0);
        assert!(!find_fn("poll").is_static);
        assert_eq!(find_fn("poll").params.len(), 0);
        let slice_impl = hir
            .callables
            .iter()
            .find(|callable| callable.name == "take_split" && callable.has_body)
            .expect("slice impl method");
        assert_eq!(slice_impl.owner_type.as_deref(), Some("slice_u8"));
    }

    #[test]
    fn wrapper_cell_pointer_and_qualified_assoc_paths_lower_cleanly() {
        let source = concat!(
            "use std::cell::RefCell;\n",
            "use std::mem::ManuallyDrop;\n",
            "use std::pin::Pin;\n",
            "struct Writer;\n",
            "impl Writer { fn flush(&self) {} }\n",
            "struct Printer { wtr: RefCell<Writer>, inner: Writer }\n",
            "impl Printer {\n",
            "    fn run(&mut self, raw: *const Writer) {\n",
            "        self.wtr.borrow().flush();\n",
            "        Pin::new(&mut self.inner).flush();\n",
            "        let md = ManuallyDrop::new(self.inner);\n",
            "        ManuallyDrop::into_inner(md).flush();\n",
            "        if let Some(w) = raw.as_ref() { w.flush(); }\n",
            "    }\n",
            "}\n",
            "trait ParseError { fn from_kind(); }\n",
            "trait ContextError { fn add_ctx(); }\n",
            "trait Parser<I> { type Error: ParseError; }\n",
            "fn call_assoc<I, F: Parser<I>>() { <F as Parser<I>>::Error::from_kind(); }\n",
            "fn call_where<I, F: Parser<I>>() where <F as Parser<I>>::Error: ContextError {\n",
            "    <F as Parser<I>>::Error::add_ctx();\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let qual = |callee: &str| -> Vec<Option<&str>> {
            hir.calls
                .iter()
                .filter(|call| call.callee == callee)
                .map(|call| call.qualifier.as_deref())
                .collect()
        };
        assert_eq!(
            qual("flush"),
            [
                Some("self.wtr#elem"),
                Some("self.inner"),
                Some("md"),
                Some("w"),
            ]
        );
        assert_eq!(qual("from_kind"), [Some("Parser.Error#assoc")]);
        assert_eq!(qual("add_ctx"), [Some("ContextError")]);
    }

    #[test]
    fn generic_wrapper_deref_and_as_ref_unwrap_to_elem() {
        let source = concat!(
            "use crate::gc::Gc;\n",
            "struct CellVal;\n",
            "struct Reducer;\n",
            "fn clone_deref(val: Gc<CellVal>) { (*val).clone(); }\n",
            "fn clone_ref_deref(val: &Gc<CellVal>) { (*val).clone(); (**val).clone(); }\n",
            "fn clone_as_ref(reducer: Gc<Reducer>) { reducer.as_ref().clone(); }\n",
            "fn keep_containers(opt: Option<CellVal>, vec: &Vec<CellVal>) {\n",
            "    opt.as_ref().unwrap().clone();\n",
            "    (*vec).len();\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let qual = |callee: &str| -> Vec<Option<&str>> {
            hir.calls
                .iter()
                .filter(|call| call.callee == callee)
                .map(|call| call.qualifier.as_deref())
                .collect()
        };
        let clone_quals = qual("clone");
        assert_eq!(clone_quals.len(), 5);
        assert_eq!(clone_quals[0], Some("val#elem"));
        assert_eq!(clone_quals[1], Some("val"));
        assert_eq!(clone_quals[2], Some("val#elem"));
        assert_eq!(clone_quals[4], Some("opt#elem"));
        let as_ref_temp = clone_quals[3].expect("as_ref qualifier should exist");
        assert!(
            hir.bindings.iter().any(|binding| {
                binding.name == as_ref_temp
                    && matches!(
                        &binding.source,
                        BindingSource::OrFallback {
                            declared: _,
                            fallback,
                        } if matches!(
                            fallback.as_ref(),
                            BindingSource::FieldAccess { expr } if expr == "reducer#elem"
                        )
                    )
            }),
            "as_ref on imported generic wrapper should fall back to reducer#elem: {as_ref_temp}"
        );
        assert_eq!(qual("len"), [Some("vec")]);
    }

    #[test]
    fn lowercase_struct_names_resolve_associated_calls_without_breaking_modules() {
        let source = concat!(
            "use crate::core::instructions::u24;\n",
            "use crate::core::other::my_num;\n",
            "pub struct local_ty([u8; 3]);\n",
            "impl local_ty {\n",
            "    pub fn from_u32(val: u32) -> Self { local_ty([0, 0, 0]) }\n",
            "}\n",
            "fn use_types(num: my_num) {\n",
            "    let first = u24::from_usize(1);\n",
            "    let second = crate::core::instructions::u24::from_u32(2);\n",
            "    let third = local_ty::from_u32(3);\n",
            "    let fourth = my_num::from_u32(4);\n",
            "    crate::core::util::helper();\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let calls: Vec<(&str, Option<&str>, bool)> = hir
            .calls
            .iter()
            .map(|call| {
                (
                    call.callee.as_str(),
                    call.qualifier.as_deref(),
                    call.qualifier_is_path,
                )
            })
            .collect();
        assert!(
            calls.contains(&("from_usize", Some("u24"), true)),
            "{calls:?}"
        );
        assert!(
            calls.contains(&("from_u32", Some("crate::core::instructions::u24"), true)),
            "{calls:?}"
        );
        assert!(
            calls.contains(&("from_u32", Some("local_ty"), true)),
            "{calls:?}"
        );
        assert!(
            calls.contains(&("from_u32", Some("my_num"), true)),
            "{calls:?}"
        );
        assert!(
            calls.contains(&("helper", Some("crate__core__util"), true)),
            "module-path calls must stay module-qualified calls: {calls:?}"
        );
        assert!(
            !calls.iter().any(|(callee, _, _)| *callee == "local_ty"),
            "tuple struct constructor must not emit a bare call: {calls:?}"
        );
    }

    #[test]
    fn module_chain_callees_assoc_item_bounds_and_default_chains_resolve() {
        let source = concat!(
            "trait Input { type Item; fn position<P>(&self, pred: P); }\n",
            "trait AsChar { fn as_char(&self) -> char; }\n",
            "trait AsRefVal { fn as_ref(val: &u8) -> u8; }\n",
            "struct Analysis;\n",
            "impl Analysis { fn run(&self) {} }\n",
            "enum Style { Plain }\n",
            "impl Style { fn components(&self) {} }\n",
            "fn scan<T>(input: T) where T: Input, <T as Input>::Item: AsChar {\n",
            "    input.position(|item| { let _ch = item.as_char(); });\n",
            "}\n",
            "fn call_super_and_default<V: AsRefVal>(arg: &u8) {\n",
            "    let parser = super::is_not(arg);\n",
            "    parser.process();\n",
            "    let analysis = Analysis::default();\n",
            "    analysis.run();\n",
            "    let val = <V>::as_ref(arg);\n",
            "    Style::Plain.components();\n",
            "    true.into_val();\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        assert!(
            hir.bindings.iter().any(|binding| {
                binding.name == "input#elem"
                    && binding.source
                        == BindingSource::ExplicitType {
                            type_name: "AsChar".to_owned(),
                        }
            }),
            "assoc Item bound should emit input#elem: {:?}",
            hir.bindings
        );
        assert!(
            hir.bindings.iter().any(|binding| {
                binding.name == "parser"
                    && binding.source
                        == BindingSource::FieldAccess {
                            expr: "super__is_not()".to_owned(),
                        }
            }),
            "module-path call chain should use ::-free alias: {:?}",
            hir.bindings
        );
        assert!(
            hir.imports.iter().any(|import| {
                import.path == "super"
                    && import.symbol.as_deref() == Some("is_not")
                    && import.alias.as_deref() == Some("super__is_not")
            }),
            "module chain alias should be imported: {:?}",
            hir.imports
        );
        assert!(
            hir.bindings.iter().any(|binding| {
                binding.name == "analysis"
                    && binding.source
                        == BindingSource::FieldAccess {
                            expr: "Analysis".to_owned(),
                        }
            }),
            "Type::default() should type as Type: {:?}",
            hir.bindings
        );
        assert!(
            hir.bindings.iter().any(|binding| {
                binding.name == "val"
                    && binding.source
                        == BindingSource::FieldAccess {
                            expr: "AsRefVal.as_ref()".to_owned(),
                        }
            }),
            "<V>::as_ref should resolve generic bound in call_chain: {:?}",
            hir.bindings
        );
        assert!(
            hir.calls.iter().any(|call| {
                call.callee == "components" && call.qualifier.as_deref() == Some("Style")
            }),
            "Enum::Variant.method() should qualify as Enum: {:?}",
            hir.calls
        );
        assert!(
            hir.calls.iter().any(|call| {
                call.callee == "into_val"
                    && call.qualifier.as_deref().is_some_and(|qual| {
                        hir.bindings.iter().any(|binding| {
                            binding.name == qual
                                && binding.source
                                    == BindingSource::ExplicitType {
                                        type_name: "bool".to_owned(),
                                    }
                        })
                    })
            }),
            "boolean literal receiver should qualify through a bool-typed binding: {:?}",
            hir.calls
        );
    }

    #[test]
    fn shorthand_struct_patterns_tuple_typed_closures_and_locks_lower() {
        let source = concat!(
            "use std::sync::{Mutex, OnceLock};\n",
            "use crate::gc::SharedMut;\n",
            "struct Config { flag: bool }\n",
            "impl Config { fn is_enabled(&self) -> bool { self.flag } }\n",
            "enum State { Handshaking { ping_config: Config } }\n",
            "struct Holder { lock: Mutex<Config>, shared: SharedMut<Config>, once: OnceLock<Config> }\n",
            "impl Holder {\n",
            "    fn run(&self, state: State) {\n",
            "        if let State::Handshaking { ping_config } = state {\n",
            "            ping_config.is_enabled();\n",
            "        }\n",
            "        self.lock.lock().unwrap().is_enabled();\n",
            "        self.shared.read().is_enabled();\n",
            "        self.once.get_or_init(|| Config { flag: true }).is_enabled();\n",
            "        let closure = |(cfg, _offset): (Config, usize)| cfg.is_enabled();\n",
            "    }\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        assert!(
            hir.bindings.iter().any(|binding| {
                binding.name == "ping_config"
                    && binding.source
                        == BindingSource::FieldAccess {
                            expr: "state.Handshaking#ping_config".to_owned(),
                        }
            }),
            "shorthand field pattern should bind: {:?}",
            hir.bindings
        );
        assert!(
            hir.bindings.iter().any(|binding| {
                binding.name == "cfg"
                    && binding.source
                        == BindingSource::ExplicitType {
                            type_name: "Config".to_owned(),
                        }
            }),
            "tuple-typed closure param should bind elements: {:?}",
            hir.bindings
        );
        let qualifiers: Vec<Option<&str>> = hir
            .calls
            .iter()
            .filter(|call| call.callee == "is_enabled")
            .map(|call| call.qualifier.as_deref())
            .collect();
        assert_eq!(
            qualifiers,
            [
                Some("ping_config"),
                Some("self.lock#elem"),
                Some("self.shared#elem"),
                Some("self.once#elem"),
                Some("cfg"),
            ],
            "{qualifiers:?}"
        );
    }

    #[test]
    fn enumerate_map_and_tuple_patterns_lower_elements() {
        let source = concat!(
            "use std::collections::HashMap;\n",
            "struct Key;\n",
            "impl Key { fn tag(&self) {} }\n",
            "struct Item;\n",
            "impl Item { fn run(&self) {} }\n",
            "struct Pairs(Vec<(Key, Item)>);\n",
            "impl Pairs {\n",
            "    fn walk(&self, items: Vec<Item>, map: HashMap<Key, Item>) {\n",
            "        for (idx, item) in items.iter().enumerate() {\n",
            "            item.run();\n",
            "        }\n",
            "        for (key, val) in map {\n",
            "            key.tag();\n",
            "            val.run();\n",
            "        }\n",
            "        for (first, second) in self.0.iter() {\n",
            "            first.tag();\n",
            "            second.run();\n",
            "        }\n",
            "    }\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        assert!(
            hir.bindings.iter().any(|binding| {
                binding.name == "item"
                    && binding.source
                        == BindingSource::FieldAccess {
                            expr: "items#elem".to_owned(),
                        }
            }),
            "enumerate second tuple element should bind to items#elem: {:?}",
            hir.bindings
        );
        assert!(
            hir.bindings.iter().any(|binding| {
                binding.name == "key"
                    && binding.source
                        == BindingSource::FieldAccess {
                            expr: "map#key".to_owned(),
                        }
            }),
            "map key should bind to map#key: {:?}",
            hir.bindings
        );
        assert!(
            hir.bindings.iter().any(|binding| {
                binding.name == "val"
                    && binding.source
                        == BindingSource::FieldAccess {
                            expr: "map#elem".to_owned(),
                        }
            }),
            "map value should bind to map#elem: {:?}",
            hir.bindings
        );
        assert!(
            hir.bindings.iter().any(|binding| {
                binding.name == "second"
                    && binding.source
                        == BindingSource::FieldAccess {
                            expr: "self.0#elem#1".to_owned(),
                        }
            }),
            "Vec<(Key, Item)> tuple element should bind to self.0#elem#1: {:?}",
            hir.bindings
        );
    }

    #[test]
    fn matches_and_arrow_macros_walk_inner_calls() {
        let source = concat!(
            "struct State;\n",
            "impl State {\n",
            "    fn status(&self) -> bool { true }\n",
            "    fn current_span(&self) -> u32 { 0 }\n",
            "    fn check(&self) {\n",
            "        let _flag = matches!(self.status(), true);\n",
            "        stop!(Generic => \"failed\"; self.current_span());\n",
            "    }\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");
        let callees: Vec<&str> = hir.calls.iter().map(|call| call.callee.as_str()).collect();
        assert!(
            callees.contains(&"status"),
            "matches! scrutinee should be walked: {callees:?}"
        );
        assert!(
            callees.contains(&"current_span"),
            "arrow macro semicolon segment should be walked: {callees:?}"
        );
    }

    #[test]
    fn local_fn_value_call_and_result_err_self_lower() {
        let source = concat!(
            "trait IntoVal { fn into_val(self); }\n",
            "trait ExtErr { fn ext_context(self); }\n",
            "fn call_fn<RET: IntoVal, FN: Fn() -> RET>(func: FN) {\n",
            "    let res = func();\n",
            "    res.into_val();\n",
            "}\n",
            "impl<T, E: ExtErr> Result<T, E> {\n",
            "    fn wrap(self) {\n",
            "        match self {\n",
            "            Ok(_) => {}\n",
            "            Err(error) => error.ext_context(),\n",
            "        }\n",
            "    }\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");
        assert!(
            hir.bindings.iter().any(|binding| {
                binding.name.starts_with("#t")
                    && binding.source
                        == BindingSource::ExplicitType {
                            type_name: "IntoVal".to_owned(),
                        }
            }),
            "local Fn() -> RET call should bind temp typed as RET: {:?}",
            hir.bindings
        );
        assert!(
            hir.bindings.iter().any(|binding| {
                binding.name == "self#err"
                    && binding.source
                        == BindingSource::ExplicitType {
                            type_name: "ExtErr".to_owned(),
                        }
            }),
            "impl for Result<T, E> should bind self#err: {:?}",
            hir.bindings
        );
        assert!(
            hir.bindings.iter().any(|binding| {
                binding.name == "error"
                    && binding.source
                        == BindingSource::FieldAccess {
                            expr: "self#err".to_owned(),
                        }
            }),
            "Err(error) on Result binding should bind to self#err: {:?}",
            hir.bindings
        );
    }

    #[test]
    fn iterator_impl_item_and_slice_u8_and_external_enum_chain_lower() {
        let source = concat!(
            "use other_crate::style::StyleComponent;\n",
            "struct Seq;\n",
            "struct SeqIter;\n",
            "impl SeqIter { fn new() -> Self { SeqIter } }\n",
            "impl Iterator for SeqIter {\n",
            "    type Item = Seq;\n",
            "    fn next(&mut self) -> Option<Self::Item> { None }\n",
            "}\n",
            "fn bytes(input: &[u8], num: f64) {\n",
            "    let _ = input;\n",
            "    StyleComponent::Plain.components(false);\n",
            "    num.is_nan().into_val();\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");
        let iter_new = hir
            .callables
            .iter()
            .find(|callable| callable.name == "new")
            .expect("SeqIter::new should exist");
        assert_eq!(
            iter_new.return_types.get(2).map(String::as_str),
            Some("Seq"),
            "impl Iterator Item should populate return_types[2]: {:?}",
            iter_new.return_types
        );
        assert!(
            hir.bindings.iter().any(|binding| {
                binding.name == "input"
                    && binding.source
                        == BindingSource::ExplicitType {
                            type_name: "slice_u8".to_owned(),
                        }
            }),
            "&[u8] should lower to slice_u8: {:?}",
            hir.bindings
        );
        assert!(
            hir.calls.iter().any(|call| {
                call.callee == "components" && call.qualifier.as_deref() == Some("StyleComponent")
            }),
            "external Enum::Variant.method() should qualify as Enum: {:?}",
            hir.calls
        );
        assert!(
            hir.calls.iter().any(|call| {
                call.callee == "into_val"
                    && call.qualifier.as_deref().is_some_and(|qual| {
                        hir.bindings.iter().any(|binding| {
                            binding.name == qual
                                && binding.source
                                    == BindingSource::ExplicitType {
                                        type_name: "bool".to_owned(),
                                    }
                        })
                    })
            }),
            "float is_nan() should qualify through a bool-typed binding: {:?}",
            hir.calls
        );
    }

    #[test]
    fn closure_self_item_assoc_and_iter_elements_lower() {
        let source = concat!(
            "trait AsChar { fn len(self) -> usize; fn is_alpha(self) -> bool; }\n",
            "trait Input {\n",
            "    type Item;\n",
            "    fn iter_elements(&self);\n",
            "    fn split_at_position<P>(&self, pred: P) where P: Fn(Self::Item) -> bool;\n",
            "}\n",
            "fn scan<T>(input: T) where T: Input, <T as Input>::Item: AsChar {\n",
            "    input.split_at_position(|item| !item.is_alpha());\n",
            "    let mut it = input.iter_elements();\n",
            "    if let Some(ch) = it.next() { let _n = ch.len(); }\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let split = hir
            .callables
            .iter()
            .find(|callable| callable.name == "split_at_position")
            .expect("split_at_position");
        assert_eq!(
            split.params.first().map(|param| param.type_name.as_str()),
            Some("func(Self.Item#assoc) -> bool")
        );
        assert_eq!(
            crate::fn_type_param("func(Self.Item#assoc) -> bool", 0).as_deref(),
            Some("Self.Item#assoc")
        );
        assert!(
            hir.bindings.iter().any(|binding| {
                binding.name == "it#elem"
                    && binding.source
                        == BindingSource::FieldAccess {
                            expr: "input#elem".to_owned(),
                        }
            }),
            "iter_elements should propagate input#elem: {:?}",
            hir.bindings
        );
        assert!(
            hir.bindings.iter().any(|binding| {
                binding.name == "ch"
                    && binding.source
                        == BindingSource::FieldAccess {
                            expr: "it#elem".to_owned(),
                        }
            }),
            "Some(ch) from it.next() should bind to it#elem: {:?}",
            hir.bindings
        );
    }

    #[test]
    fn macro_unwrap_double_deref_and_generic_enum_fields_lower() {
        let source = concat!(
            "trait Service { fn call(&self); }\n",
            "struct Serializer<W, F> { writer: W, formatter: F }\n",
            "enum Compound<'a, W, F> { Map { ser: &'a mut Serializer<W, F> } }\n",
            "struct Parser;\n",
            "struct Num;\n",
            "impl Num { fn visit(&self) {} }\n",
            "impl Parser {\n",
            "    fn parse_int(&self) -> Result<Num, ()> { Ok(Num) }\n",
            "    fn run(&self) { tri!(self.parse_int()).visit(); }\n",
            "}\n",
            "impl<S: Service + ?Sized> Service for &S { fn call(&self) { (**self).call(); } }\n",
            "impl<S: Service + ?Sized> Service for Box<S> { fn call(&self) { (**self).call(); } }\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let visit_call = hir
            .calls
            .iter()
            .find(|call| call.callee == "visit")
            .expect("visit call");
        assert!(
            visit_call
                .qualifier
                .as_deref()
                .is_some_and(|qual| qual.starts_with("#t")),
            "tri!(call).visit() should qualify on peeled temp: {visit_call:?}"
        );

        let compound = hir
            .types
            .iter()
            .find(|decl| decl.name == "Compound")
            .expect("Compound enum");
        assert!(
            compound.fields.iter().any(|field| {
                field.name.as_deref() == Some("Map#ser") && field.type_name == "Serializer<W, F>"
            }),
            "enum variant field should keep generic args: {:?}",
            compound.fields
        );

        let call_quals: Vec<Option<&str>> = hir
            .calls
            .iter()
            .filter(|call| call.callee == "call")
            .map(|call| call.qualifier.as_deref())
            .collect();
        assert_eq!(call_quals, [Some("self"), Some("self")]);
    }

    #[test]
    fn multi_bounds_blanket_traits_lock_result_and_this_param_lower() {
        let source = concat!(
            "use std::sync::{Arc, Mutex};\n",
            "trait Executor { fn execute(&self); }\n",
            "trait Service { fn call(&self); }\n",
            "trait Custom {}\n",
            "trait FromVal { fn from_val(); }\n",
            "impl<T: Custom + Clone> FromVal for T { fn from_val() {} }\n",
            "impl<E> Service for E where E: Eq, E: Clone, E: Executor { fn call(&self) { self.execute(); } }\n",
            "struct Shared { flag: bool }\n",
            "impl Shared { fn as_str(&self) -> &str { \"\" } }\n",
            "struct Ponger { shared: Arc<Mutex<Shared>> }\n",
            "impl Ponger {\n",
            "    fn poll(&self) {\n",
            "        let locked = self.shared.lock().panic_if_poisoned();\n",
            "        let _s = format!(r#\"{:#?}\"#, name = locked.as_str());\n",
            "    }\n",
            "}\n",
            "struct Ref<T>(T);\n",
            "struct Mut<T>(T);\n",
            "impl<T> Ref<T> { fn deref(self) {} fn by_mut(self) -> Mut<T> { Mut(self.0) } }\n",
            "impl<T> Mut<T> { fn extend(self) -> Self { self } fn cast<U>(self) -> Self { self } fn read(self) {} }\n",
            "struct ErrImpl;\n",
            "impl ErrImpl {\n",
            "    fn downcast(&self) -> Option<Ref<Self>> { None }\n",
            "    fn check(this: Ref<Self>) {\n",
            "        this.deref();\n",
            "        let addr = match self.downcast() { Some(addr) => addr.by_mut().extend(), None => return };\n",
            "        addr.cast::<u8>().read();\n",
            "    }\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        assert!(
            hir.bindings.iter().any(|binding| {
                binding.name == "self"
                    && binding.source
                        == BindingSource::ExplicitType {
                            type_name: "Executor".to_owned(),
                        }
            }),
            "multi-bound blanket impl should type self as Executor: {:?}",
            hir.bindings
        );
        let custom = hir
            .types
            .iter()
            .find(|decl| decl.name == "Custom")
            .expect("Custom trait");
        assert!(
            custom
                .fields
                .iter()
                .any(|field| field.name.is_none() && field.type_name == "FromVal")
        );
        let panic_call = hir
            .calls
            .iter()
            .find(|call| call.callee == "panic_if_poisoned")
            .expect("panic_if_poisoned call");
        assert_eq!(panic_call.qualifier.as_deref(), Some("LockResult"));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "locked"
                && binding.source
                    == BindingSource::FieldAccess {
                        expr: "self.shared#elem".to_owned(),
                    }
        }));
        assert!(hir.calls.iter().any(|call| {
            call.callee == "as_str" && call.qualifier.as_deref() == Some("locked")
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "addr"
                && matches!(
                    &binding.source,
                    BindingSource::FieldAccess { expr }
                        if expr.starts_with("#t") && expr.ends_with(".by_mut().extend()")
                )
        }));
        let deref_call = hir
            .calls
            .iter()
            .find(|call| call.callee == "deref")
            .expect("deref call");
        assert_eq!(deref_call.qualifier.as_deref(), Some("this#local"));
    }

    #[test]
    fn extern_crate_visibility_workspace_modules_and_cross_crate_bounds_lower() {
        let source = concat!(
            "pub extern crate helper_searcher as searcher;\n",
            "extern crate log;\n",
            "use serde::ser;\n",
            "use parser_lib::error::{FromExternalError, ParseError};\n",
            "use parser_lib::OutputMode;\n",
            "struct Compound;\n",
            "impl ser::SerializeSeq for Compound {\n",
            "    fn serialize_element(&mut self, val: &u8) {}\n",
            "    fn end(self) {}\n",
            "}\n",
            "impl ser::SerializeTuple for Compound {\n",
            "    fn serialize_element(&mut self, val: &u8) {\n",
            "        ser::SerializeSeq::serialize_element(self, val);\n",
            "    }\n",
            "    fn end(self) { ser::SerializeSeq::end(self); }\n",
            "}\n",
            "fn call_workspace_crate() { app::assets::build(); }\n",
            "fn cross_crate_bounds<E, OM>()\n",
            "where\n",
            "    E: ParseError<()> + FromExternalError<(), ()>,\n",
            "    OM: OutputMode,\n",
            "{\n",
            "    let _a = E::from_error_kind();\n",
            "    let _b = E::from_external_error();\n",
            "    let _c = OM::Output::combine();\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let searcher_import = hir
            .imports
            .iter()
            .find(|import| {
                import.path == "helper_searcher" && import.alias.as_deref() == Some("searcher")
            })
            .expect("pub extern crate import");
        assert!(!searcher_import.is_private);
        let log_import = hir
            .imports
            .iter()
            .find(|import| import.path == "log")
            .expect("private extern crate import");
        assert!(log_import.is_private);

        assert!(hir.imports.iter().any(|import| {
            import.path == "app::assets" && import.alias.as_deref() == Some("app__assets")
        }));
        assert!(hir.calls.iter().any(|call| {
            call.callee == "build" && call.qualifier.as_deref() == Some("app__assets")
        }));

        let ufcs_elem = hir
            .calls
            .iter()
            .find(|call| call.callee == "serialize_element")
            .expect("UFCS serialize_element call");
        assert_eq!(ufcs_elem.qualifier.as_deref(), Some("self"));
        assert!(!ufcs_elem.qualifier_is_path);
        assert_eq!(ufcs_elem.arg_count, Some(1));

        let ufcs_end = hir
            .calls
            .iter()
            .find(|call| call.callee == "end")
            .expect("UFCS end call");
        assert_eq!(ufcs_end.qualifier.as_deref(), Some("self"));
        assert!(!ufcs_end.qualifier_is_path);
        assert_eq!(ufcs_end.arg_count, Some(0));

        let combine_call = hir
            .calls
            .iter()
            .find(|call| call.callee == "combine")
            .expect("OM::Output::combine call");
        assert_eq!(
            combine_call.qualifier.as_deref(),
            Some("parser_lib.OutputMode.Output#assoc")
        );

        let ext_err_call = hir
            .calls
            .iter()
            .find(|call| call.callee == "from_external_error")
            .expect("E::from_external_error call");
        assert!(
            ext_err_call
                .qualifier
                .as_deref()
                .is_some_and(|qual| qual.starts_with("#t")),
            "multi-bound generic static call should bind a bounded temp: {ext_err_call:?}"
        );
    }

    #[test]
    fn if_let_lock_result_and_tuple_field_access_lower() {
        let source = concat!(
            "use std::sync::{Arc, Mutex};\n",
            "struct Shared { flag: bool }\n",
            "impl Shared { fn touch(&self) {} }\n",
            "struct Recorder { shared: Option<Arc<Mutex<Shared>>> }\n",
            "impl Recorder {\n",
            "    fn record(&self) {\n",
            "        let shared = if let Some(shared) = &self.shared { shared } else { return; };\n",
            "        let locked = shared.lock().panic_if_poisoned();\n",
            "        locked.touch();\n",
            "    }\n",
            "}\n",
            "struct Task;\n",
            "impl Task { fn enabled(&self) -> bool { true } }\n",
            "struct Conn { inner: (u8, Task) }\n",
            "impl Conn { fn is_enabled(&self) -> bool { self.inner.1.enabled() } }\n",
            "trait Parser { fn parse(&self); }\n",
            "trait Tuple { fn parse_tuple(&self); }\n",
            "impl<F: Parser> Tuple for (F,) { fn parse_tuple(&self) { self.0.parse(); } }\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "shared"
                && binding.source
                    == BindingSource::FieldAccess {
                        expr: "self.shared#elem".to_owned(),
                    }
        }));
        assert!(hir.calls.iter().any(|call| {
            call.callee == "panic_if_poisoned" && call.qualifier.as_deref() == Some("LockResult")
        }));
        assert!(hir.calls.iter().any(|call| {
            call.callee == "enabled" && call.qualifier.as_deref() == Some("self.inner#1")
        }));
        assert!(
            hir.calls.iter().any(|call| {
                call.callee == "parse" && call.qualifier.as_deref() == Some("self#0")
            })
        );
    }

    #[test]
    fn never_rewrites_wrapper_constructors_as_ufcs_method_calls() {
        let source = concat!(
            "use std::mem::ManuallyDrop;\n",
            "struct BytesMut;\n",
            "impl BytesMut {\n",
            "    pub fn new() -> Self { BytesMut }\n",
            "    pub fn freeze(self) {\n",
            "        let bytes = ManuallyDrop::new(self);\n",
            "        let boxed = Box::new(bytes);\n",
            "        drop(boxed);\n",
            "    }\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        assert!(
            !hir.calls
                .iter()
                .any(|call| { call.callee == "new" && call.qualifier.as_deref() == Some("self") }),
            "ManuallyDrop::new(self) must not be rewritten to self.new()"
        );
        assert!(hir.calls.iter().any(|call| {
            call.callee == "new"
                && call.qualifier.as_deref() == Some("ManuallyDrop")
                && call.qualifier_is_path
        }));
    }

    #[test]
    fn lowers_thread_local_with_poll_ready_and_workspace_take() {
        let source = concat!(
            "use std::cell::RefCell;\n",
            "use std::pin::Pin;\n",
            "use std::task::{Context, Poll};\n",
            "struct CachedDate;\n",
            "impl CachedDate { fn check(&mut self) {} }\n",
            "thread_local!(static CACHED: RefCell<CachedDate> = RefCell::new(CachedDate));\n",
            "fn update() { CACHED.with(|cache| { cache.borrow_mut().check(); }); }\n",
            "struct Pending;\n",
            "impl Pending { fn manual(self) {} }\n",
            "enum Dispatched { Shutdown, Upgrade(Pending) }\n",
            "struct Conn;\n",
            "impl Conn {\n",
            "    fn poll(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Result<Dispatched, ()>> {\n",
            "        Poll::Ready(Ok(Dispatched::Shutdown))\n",
            "    }\n",
            "}\n",
            "struct Sender;\n",
            "impl Sender { fn send_error(&mut self) {} }\n",
            "struct SenderDropGuard;\n",
            "impl SenderDropGuard { fn take(&mut self) -> Option<Sender> { None } }\n",
            "struct Dispatcher { inner: Conn, body_tx: SenderDropGuard }\n",
            "impl Dispatcher {\n",
            "    fn run(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), ()>> {\n",
            "        if let Some(mut body) = self.body_tx.take() { body.send_error(); }\n",
            "        match ready!(Pin::new(&mut self.inner).poll(cx))? {\n",
            "            Dispatched::Shutdown => Poll::Ready(Ok(())),\n",
            "            Dispatched::Upgrade(pending) => { pending.manual(); Poll::Ready(Ok(())) }\n",
            "        }\n",
            "    }\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        assert!(
            hir.bindings.iter().any(
                |binding| binding.name == "CACHED#elem" && binding.enclosing_callable.is_none()
            ),
            "thread_local!(static CACHED: RefCell<CachedDate>) should emit CACHED#elem"
        );
        assert!(hir.calls.iter().any(|call| {
            call.callee == "check" && call.qualifier.as_deref() == Some("cache#elem")
        }));
        let poll_fn = hir
            .callables
            .iter()
            .find(|callable| callable.name == "poll")
            .expect("poll method");
        assert_eq!(
            poll_fn.return_types.get(1).map(String::as_str),
            Some("Dispatched"),
            "Poll<Result<Dispatched, ()>> should peel to Dispatched in return_types[1]"
        );
        assert!(
            hir.bindings.iter().any(|binding| {
                binding.name == "body"
                    && matches!(
                        &binding.source,
                        BindingSource::FieldAccess { expr } if expr.starts_with("#t")
                    )
            }),
            "workspace SenderDropGuard::take() should bind through CallReturn, not self.body_tx#elem"
        );
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "pending"
                && matches!(
                    &binding.source,
                    BindingSource::FieldAccess { expr } if expr.ends_with(".Upgrade#0")
                )
        }));
    }

    #[test]
    fn lowers_tuple_call_returns_try_fold_acc_range_slice_and_self_primitive() {
        let source = concat!(
            "struct ExtendedFloat;\n",
            "impl ExtendedFloat { fn into_float(&self) {} }\n",
            "fn moderate_path() -> (ExtendedFloat, bool) { (ExtendedFloat, true) }\n",
            "fn parse_float() {\n",
            "    let (fp, _valid) = moderate_path();\n",
            "    fp.into_float();\n",
            "}\n",
            "struct Map;\n",
            "impl Map { fn get(&self, _key: &str) -> Option<&Value> { None } }\n",
            "enum Value { Object(Map) }\n",
            "impl Value {\n",
            "    fn pointer(&self, text: &str) -> Option<&Value> {\n",
            "        text.split('/').try_fold(self, |target, token| match target {\n",
            "            Value::Object(map) => map.get(token),\n",
            "        })\n",
            "    }\n",
            "}\n",
            "trait Index { fn index_into(&self); }\n",
            "impl Index for str { fn index_into(&self) {} }\n",
            "impl Index for String { fn index_into(&self) { self[..].index_into(); } }\n",
            "trait FloatErrors { fn error_scale() -> u32; fn error_halfscale() -> u32; }\n",
            "impl FloatErrors for u64 {\n",
            "    fn error_scale() -> u32 { 8 }\n",
            "    fn error_halfscale() -> u32 { u64::error_scale() / 2 }\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let moderate = hir
            .callables
            .iter()
            .find(|callable| callable.name == "moderate_path")
            .expect("moderate_path");
        assert_eq!(
            moderate.return_types.get(4).map(String::as_str),
            Some("ExtendedFloat")
        );
        assert_eq!(
            moderate.return_types.get(5).map(String::as_str),
            Some("bool")
        );
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "target"
                && binding.source
                    == BindingSource::FieldAccess {
                        expr: "self".to_owned(),
                    }
        }));
        assert!(hir.calls.iter().any(|call| {
            call.callee == "index_into" && call.qualifier.as_deref() == Some("str")
        }));
        assert!(hir.calls.iter().any(|call| {
            call.callee == "error_scale" && call.qualifier.as_deref() == Some("Self")
        }));
    }

    #[test]
    fn lowers_assoc_returns_generic_slice_owner_enum_glob_and_cfg_inline_mod() {
        let source = concat!(
            "pub trait ParallelIterator { fn copied(self); }\n",
            "pub trait IntoParallelIterator {\n",
            "    type Iter: ParallelIterator;\n",
            "    fn into_par_iter(self) -> Self::Iter;\n",
            "}\n",
            "pub struct IterMut;\n",
            "pub trait IntoParallelRefMutIterator {\n",
            "    type Iter: ParallelIterator;\n",
            "    fn par_iter_mut(&mut self) -> Self::Iter;\n",
            "}\n",
            "impl<T> IntoParallelRefMutIterator for [T] {\n",
            "    type Iter = IterMut;\n",
            "    fn par_iter_mut(&mut self) -> Self::Iter { IterMut }\n",
            "}\n",
            "pub enum ThemePreference { Dark, Light }\n",
            "impl ThemePreference {\n",
            "    pub fn new() -> Self { use ThemePreference::*; Dark }\n",
            "    pub fn build() -> Self { ThemePreference::new() }\n",
            "}\n",
            "pub mod reexp { pub use super::other::*; }\n",
            "#[cfg(feature = \"std\")]\n",
            "use with_std::intern_static;\n",
            "#[cfg(not(feature = \"std\"))]\n",
            "use without_std::intern_static;\n",
            "mod with_std { pub fn intern_static() {} }\n",
            "mod without_std { pub fn intern_static() {} }\n",
            "pub fn run_intern() { intern_static(); }\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let into_par = hir
            .callables
            .iter()
            .find(|callable| callable.name == "into_par_iter")
            .expect("into_par_iter");
        assert_eq!(
            into_par.return_types.first().map(String::as_str),
            Some("ParallelIterator")
        );
        let par_iter_mut = hir
            .callables
            .iter()
            .find(|callable| {
                callable.name == "par_iter_mut" && callable.owner_type.as_deref() == Some("slice")
            })
            .expect("impl<T> for [T] should normalize owner to slice");
        assert_eq!(
            par_iter_mut.return_types.first().map(String::as_str),
            Some("IterMut")
        );
        assert!(
            !hir.imports
                .iter()
                .any(|import| import.path == "ThemePreference"),
            "use ThemePreference::* must not synthesize an external import"
        );
        assert!(
            hir.imports
                .iter()
                .any(|import| import.path == "self::other" && import.is_glob && !import.is_private),
            "pub use inside pub mod should remain a public re-export"
        );
        assert!(
            hir.calls.iter().any(|call| {
                call.callee == "with_std.intern_static" && call.qualifier.is_none()
            })
        );
    }

    #[test]
    fn resolves_workspace_crate_and_bin_own_lib_import_candidates() {
        use crate::context::internal_import_candidates;

        let app_candidates = internal_import_candidates("src/bin/app/main.rs", "app::assets");
        assert!(app_candidates.contains(&"src/assets.rs".to_owned()));
        assert!(app_candidates.contains(&"src/assets/mod.rs".to_owned()));

        let vm_candidates = internal_import_candidates("crates/vm-repl/src/repl.rs", "vm::rvals");
        assert!(vm_candidates.contains(&"crates/vm-core/src/rvals.rs".to_owned()));

        let tool_cli_candidates = internal_import_candidates("crates/tool/src/lib.rs", "tool_cli");
        assert!(tool_cli_candidates.contains(&"crates/cli/src/lib.rs".to_owned()));
    }

    #[test]
    fn lowers_cross_crate_type_paths_and_nested_aliased_reexports() {
        let source = concat!(
            "pub(crate) use crate::flags::{doc::{man::generate as generate_man_page}};\n",
            "fn run() {\n",
            "    let mut b = tool::cli::CommandReaderBuilder::new();\n",
            "    b.async_stderr(true);\n",
            "    let _o = ignore::overrides::Override::empty();\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        assert!(hir.imports.iter().any(|import| {
            import.path == "crate::flags::doc::man"
                && import.symbol.as_deref() == Some("generate")
                && import.alias.as_deref() == Some("generate_man_page")
                && !import.is_private
        }));
        assert!(hir.imports.iter().any(|import| {
            import.path == "tool::cli"
                && import.symbol.as_deref() == Some("CommandReaderBuilder")
                && import.alias.as_deref() == Some("tool::cli::CommandReaderBuilder")
        }));
        assert!(hir.imports.iter().any(|import| {
            import.path == "ignore::overrides"
                && import.symbol.as_deref() == Some("Override")
                && import.alias.as_deref() == Some("ignore::overrides::Override")
        }));
        assert!(hir.calls.iter().any(|call| {
            call.callee == "new"
                && call.qualifier.as_deref() == Some("tool::cli::CommandReaderBuilder")
                && call.qualifier_is_path
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "b"
                && binding.source
                    == BindingSource::FieldAccess {
                        expr: "tool__cli__CommandReaderBuilder.new()".to_owned(),
                    }
        }));
    }

    #[test]
    fn lowers_double_deref_assoc_return_match_tail_and_tuple_variant_fallback() {
        let source = concat!(
            "mod proto { pub enum Dispatched { Upgrade(Upgrade) } pub struct Upgrade; }\n",
            "trait Write { fn poll_write(self: std::pin::Pin<&mut Self>); fn is_write_vectored(&self) -> bool; }\n",
            "impl<P> Write for std::pin::Pin<P> where P: std::ops::DerefMut, P::Target: Write {\n",
            "    fn poll_write(self: std::pin::Pin<&mut Self>) { pin_as_deref_mut(self).poll_write(); }\n",
            "    fn is_write_vectored(&self) -> bool { (**self).is_write_vectored() }\n",
            "}\n",
            "fn pin_as_deref_mut<P: std::ops::DerefMut>(p: std::pin::Pin<&mut std::pin::Pin<P>>) -> std::pin::Pin<&mut P::Target> { todo!() }\n",
            "struct Encoder;\n",
            "impl Encoder { fn chunked() -> Self { Self } fn is_chunked(&self) -> bool { true } }\n",
            "fn run(cond: bool, opt: Option<u8>) {\n",
            "    let encoder = match opt {\n",
            "        Some(_) => {\n",
            "            let _x = 1;\n",
            "            if cond { Some(Encoder::chunked()) } else { Some(Encoder::chunked()) }\n",
            "        }\n",
            "        None => None,\n",
            "    };\n",
            "    let _ = encoder.map(|enc| enc.is_chunked());\n",
            "    match unknown_macro!(x)? {\n",
            "        proto::Dispatched::Upgrade(pending) => { pending.manual(); }\n",
            "    }\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "encoder#elem"
                && binding.source
                    == BindingSource::FieldAccess {
                        expr: "Encoder.chunked()".to_owned(),
                    }
        }));
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "pending"
                && binding.source
                    == BindingSource::FieldAccess {
                        expr: "proto.Dispatched.Upgrade#0".to_owned(),
                    }
        }));
        let poll_write_call = hir
            .calls
            .iter()
            .find(|call| call.callee == "poll_write")
            .expect("poll_write call");
        let poll_qual = poll_write_call
            .qualifier
            .as_deref()
            .expect("poll_write qualifier");
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == poll_qual
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "Write".to_owned(),
                    }
        }));
        let vectored_call = hir
            .calls
            .iter()
            .find(|call| call.callee == "is_write_vectored")
            .expect("is_write_vectored call");
        let vec_qual = vectored_call
            .qualifier
            .as_deref()
            .expect("is_write_vectored qualifier");
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == vec_qual
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "Write".to_owned(),
                    }
        }));
    }

    #[test]
    fn lowers_slice_ufcs_result_ok_raw_ptr_deref_tuple_field_and_ext_string_slice() {
        let source = concat!(
            "use alloc::string::String;\n",
            "trait IntoPar { fn into_par_iter(self); }\n",
            "impl<T> IntoPar for &Vec<T> { fn into_par_iter(self) { <&[T]>::into_par_iter(self); } }\n",
            "impl<T, E> IntoPar for Result<T, E> { fn into_par_iter(self) { self.ok().into_par_iter(); } }\n",
            "struct WorkerThread;\n",
            "fn use_worker() {\n",
            "    let w = WorkerThread::current();\n",
            "    unsafe { (*w).registry(); }\n",
            "}\n",
            "impl WorkerThread {\n",
            "    fn current() -> *const WorkerThread { std::ptr::null() }\n",
            "    fn registry(&self) {}\n",
            "}\n",
            "trait Parser { fn process(&mut self); }\n",
            "struct Choice<List> { parser: List }\n",
            "impl<A: Parser> Parser for Choice<(A,)> {\n",
            "    fn process(&mut self) { self.parser.0.process(); }\n",
            "}\n",
            "trait Index { fn index_into(&self); }\n",
            "impl Index for String { fn index_into(&self) { self[..].index_into(); } }\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let slice_call = hir
            .calls
            .iter()
            .find(|call| {
                call.callee == "into_par_iter"
                    && call.qualifier.as_deref().is_some_and(|qual| {
                        hir.bindings.iter().any(|binding| {
                            binding.name == qual
                                && binding.source
                                    == BindingSource::ExplicitType {
                                        type_name: "slice".to_owned(),
                                    }
                        })
                    })
            })
            .expect("<&[T]>::into_par_iter(self) should lower via slice temp");
        assert_eq!(slice_call.arg_count, Some(0));

        assert!(
            hir.calls.iter().any(|call| {
                call.callee == "into_par_iter"
                    && call.qualifier.as_deref().is_some_and(|qual| {
                        hir.bindings.iter().any(|binding| {
                            binding.name == qual
                                && binding.source
                                    == BindingSource::ExplicitType {
                                        type_name: "Option".to_owned(),
                                    }
                        })
                    })
            }),
            "Result::ok().into_par_iter() should lower via Option temp"
        );

        assert!(
            hir.calls.iter().any(|call| {
                call.callee == "registry" && call.qualifier.as_deref() == Some("w#elem")
            }),
            "(*w).registry() on forward-declared pointer fn should unwrap to #elem"
        );

        assert!(
            hir.calls.iter().any(|call| {
                call.callee == "process" && call.qualifier.as_deref() == Some("self#parser#0")
            }),
            "self.parser.0.process() should resolve via self#parser#0"
        );
        assert!(hir.bindings.iter().any(|binding| {
            binding.name == "self#parser#0"
                && binding.source
                    == BindingSource::ExplicitType {
                        type_name: "Parser".to_owned(),
                    }
        }));

        assert!(
            hir.calls.iter().any(|call| {
                call.callee == "index_into" && call.qualifier.as_deref() == Some("str")
            }),
            "self[..].index_into() on external alloc::string::String should lower to str"
        );
    }

    #[test]
    fn lowers_qualified_generics_module_calls_and_from_chains() {
        use crate::context::internal_import_candidates;

        let source = concat!(
            "use crate::error::Error;\n",
            "mod flags;\n",
            "struct HiArgs;\n",
            "fn run(result: crate::flags::ParseResult<HiArgs>) {\n",
            "    let args = match result {\n",
            "        crate::flags::ParseResult::Ok(args) => args,\n",
            "    };\n",
            "    let _m = args.mode();\n",
            "    let _out = flags::generate_man_page();\n",
            "}\n",
            "fn wrap_err(err: std::io::Error) {\n",
            "    let _ = Error::from(err).with_path();\n",
            "    let _ = Vec::from(err).into_par_iter();\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        assert!(
            hir.bindings.iter().any(|binding| {
                binding.name == "result#elem"
                    && binding.source
                        == BindingSource::ExplicitType {
                            type_name: "HiArgs".to_owned(),
                        }
            }),
            "qualified generic internal type should emit #elem binding"
        );
        assert!(
            hir.calls.iter().any(|call| {
                call.callee == "generate_man_page"
                    && call.qualifier.as_deref() == Some("self__flags")
                    && call.qualifier_is_path
            }),
            "flags::generate_man_page() should lower as module-qualified call"
        );
        assert!(
            hir.imports.iter().any(|import| {
                import.path == "self::flags"
                    && import.symbol.is_none()
                    && import.alias.as_deref() == Some("self__flags")
            }),
            "flags::generate_man_page() should synthesize module import for self::flags"
        );
        assert!(
            hir.calls.iter().any(|call| {
                call.callee == "with_path" && call.qualifier.as_deref() == Some("Error")
            }),
            "Error::from(err).with_path() should chain through Error"
        );
        assert!(
            hir.calls.iter().any(|call| {
                call.callee == "into_par_iter"
                    && call.qualifier.as_deref().is_some_and(|qual| {
                        hir.bindings.iter().any(|binding| {
                            binding.name == qual
                                && binding.source
                                    == BindingSource::ExplicitType {
                                        type_name: "Vec".to_owned(),
                                    }
                        })
                    })
            }),
            "Vec::from(..).into_par_iter() should chain through Vec temp"
        );
        let facade = internal_import_candidates("crates/core/flags/defs.rs", "grep::printer");
        let printer_pos = facade
            .iter()
            .position(|path| path == "crates/printer/src/lib.rs")
            .expect("grep::printer should probe crates/printer/src/lib.rs");
        let grep_lib_pos = facade
            .iter()
            .position(|path| path == "crates/grep/src/lib.rs")
            .expect("grep::printer should still fall back to crates/grep/src/lib.rs");
        assert!(
            printer_pos < grep_lib_pos,
            "facade sub-crate lib.rs should precede enclosing facade lib.rs"
        );
    }

    #[test]
    fn lowers_forward_cell_returns_primitive_trait_calls_and_external_return_traits() {
        let source = concat!(
            "use std::cell::RefCell;\n",
            "use serde::de;\n",
            "use crate::error::Error;\n",
            "struct CounterWriter;\n",
            "struct StandardImpl;\n",
            "struct ParserNumber;\n",
            "impl StandardImpl {\n",
            "    fn write_prelude(&self) {\n",
            "        let _ = self.wtr().borrow().count();\n",
            "    }\n",
            "    fn wtr(&self) -> &RefCell<CounterWriter> { todo!() }\n",
            "}\n",
            "fn lemire() -> bool {\n",
            "    let _ = u64::error_halfscale();\n",
            "    u64::error_is_accurate(0)\n",
            "}\n",
            "impl ParserNumber {\n",
            "    fn invalid_type(self) -> Error {\n",
            "        de::Error::invalid_type()\n",
            "    }\n",
            "}\n",
            "impl de::VariantAccess for ParserNumber {\n",
            "    type Error = Error;\n",
            "    fn unit_variant(self) -> Result<(), Error> {\n",
            "        Err(de::Error::invalid_value())\n",
            "    }\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        assert!(
            hir.calls.iter().any(|call| {
                call.callee == "count"
                    && call.qualifier.as_deref().is_some_and(|qual| {
                        hir.bindings.iter().any(|binding| {
                            binding.name == qual
                                && binding.source
                                    == BindingSource::CallReturn {
                                        expr: "self.wtr()".to_owned(),
                                        return_index: 2,
                                    }
                        })
                    })
            }),
            "self.wtr().borrow().count() should peel forward-declared RefCell return"
        );
        assert!(
            hir.calls.iter().any(|call| {
                call.callee == "error_halfscale"
                    && !call.qualifier_is_path
                    && call.qualifier.as_deref().is_some_and(|qual| {
                        hir.bindings.iter().any(|binding| {
                            binding.name == qual
                                && binding.source
                                    == BindingSource::ExplicitType {
                                        type_name: "u64".to_owned(),
                                    }
                        })
                    })
            }),
            "u64::error_halfscale() should lower via u64 temp binding"
        );
        assert!(
            hir.calls.iter().any(|call| {
                call.callee == "invalid_type"
                    && call.qualifier.as_deref() == Some("Error")
                    && call.qualifier_is_path
            }),
            "de::Error::invalid_type() in -> Error fn should target Error"
        );
        assert!(
            hir.calls.iter().any(|call| {
                call.callee == "invalid_value"
                    && call.qualifier.as_deref() == Some("Error")
                    && call.qualifier_is_path
            }),
            "de::Error::invalid_value() in impl with type Error = Error should target Error"
        );
    }

    #[test]
    fn iter7_supertrait_assocs_std_ext_and_result_tuples() {
        let source = concat!(
            "trait Reducer<R> { fn reduce(self, a: R, b: R) -> R; }\n",
            "trait Consumer<T> { type Reducer: Reducer<()>; }\n",
            "trait UnindexedConsumer<T>: Consumer<T> { fn to_reducer(&self) -> Self::Reducer; }\n",
            "trait FromPar<T> { fn from_par_iter(x: T) -> Self; }\n",
            "impl<T> FromPar<T> for Vec<T> { fn from_par_iter(x: T) -> Self { Vec::new() } }\n",
            "impl<T> FromPar<T> for Box<[T]> {\n",
            "    fn from_par_iter(x: T) -> Self { Vec::from_par_iter(x).into() }\n",
            "}\n",
            "trait Input { fn input_len(&self) -> usize; }\n",
            "fn parse<I: Input>(x: I) -> IResult<I, bool, ()> { todo!() }\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let unindexed = hir
            .types
            .iter()
            .find(|decl| decl.name == "UnindexedConsumer")
            .expect("UnindexedConsumer trait should exist");
        let to_reducer = unindexed
            .method_sigs
            .iter()
            .find(|sig| sig.name == "to_reducer")
            .expect("to_reducer signature should exist");
        assert_eq!(
            to_reducer.return_types.first().map(String::as_str),
            Some("Reducer"),
            "subtrait should inherit supertrait associated type bound: {:?}",
            to_reducer.return_types
        );

        assert!(
            hir.calls.iter().any(|call| {
                call.callee == "from_par_iter"
                    && !call.qualifier_is_path
                    && call.qualifier.as_deref().is_some_and(|qual| {
                        hir.bindings.iter().any(|binding| {
                            binding.name == qual
                                && binding.source
                                    == BindingSource::ExplicitType {
                                        type_name: "Vec".to_owned(),
                                    }
                        })
                    })
            }),
            "Vec::from_par_iter should lower via Vec-typed temporary"
        );

        let parse_fn = hir
            .callables
            .iter()
            .find(|callable| callable.name == "parse")
            .expect("parse fn should exist");
        assert_eq!(
            parse_fn.return_types.get(4).map(String::as_str),
            Some("Input"),
            "IResult<I, bool, ()> should populate tuple slot 4 with Input: {:?}",
            parse_fn.return_types
        );
    }

    #[test]
    fn iter7_block_uses_module_chains_and_tuple_bindings() {
        let source = concat!(
            "struct FlagA;\n",
            "struct FlagB;\n",
            "impl FlagA {\n",
            "    fn update(&self) {\n",
            "        use crate::low::SepA as Sep;\n",
            "        let _ = Sep::new();\n",
            "    }\n",
            "}\n",
            "impl FlagB {\n",
            "    fn update(&self) {\n",
            "        use crate::low::SepB as Sep;\n",
            "        let _ = Sep::new();\n",
            "    }\n",
            "}\n",
            "struct Item;\n",
            "impl Item { fn name(&self) {} }\n",
            "fn demo(dq: std::collections::VecDeque<Item>, it: impl Iterator<Item = Item>) {\n",
            "    let aliases = ext_crate::sub::aliases();\n",
            "    for alias in aliases.iter() { alias.name(); }\n",
            "    let (a, _b) = dq.as_slices();\n",
            "    a.len();\n",
            "    let (_tx, rx) = std::sync::mpsc::channel::<Item>();\n",
            "    for item in rx.iter() { item.name(); }\n",
            "    let mut collected = it.collect::<Vec<Item>>();\n",
            "    collected.sort_by(|x, y| { x.name(); y.name(); std::cmp::Ordering::Equal });\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        assert!(
            hir.calls.iter().any(|call| {
                call.callee == "new" && call.qualifier.as_deref() == Some("crate::low::SepA")
            }),
            "FlagA::update should resolve Sep::new to crate::low::SepA"
        );
        assert!(
            hir.calls.iter().any(|call| {
                call.callee == "new" && call.qualifier.as_deref() == Some("crate::low::SepB")
            }),
            "FlagB::update should resolve Sep::new to crate::low::SepB"
        );
        assert!(
            hir.imports.iter().any(|imp| {
                imp.path == "ext_crate::sub"
                    && imp.symbol.as_deref() == Some("aliases")
                    && imp.alias.as_deref() == Some("ext_crate__sub__aliases")
            }),
            "ext_crate::sub::aliases() should synthesize symbol import for chain"
        );
        assert!(
            hir.bindings.iter().any(|binding| {
                binding.name == "a"
                    && binding.source
                        == BindingSource::ExplicitType {
                            type_name: "slice".to_owned(),
                        }
            }),
            "as_slices() should bind tuple element `a` as slice"
        );
        assert!(
            hir.bindings.iter().any(|binding| {
                binding.name == "rx#elem"
                    && binding.source
                        == BindingSource::ExplicitType {
                            type_name: "Item".to_owned(),
                        }
            }),
            "mpsc::channel::<Item>() should bind rx#elem as Item"
        );
    }

    #[test]
    fn iter8_alias_traits_deref_and_generic_alias_fields() {
        let source = concat!(
            "use core::cell::RefCell;\n",
            "use std::rc::Rc;\n",
            "pub trait Shareable<T> { fn read(&self) -> &T; }\n",
            "pub type SharedCell<T> = Rc<RefCell<T>>;\n",
            "impl<T> Shareable<T> for Rc<RefCell<T>> { fn read(&self) -> &T { todo!() } }\n",
            "pub struct Elem { pub count: u32 }\n",
            "pub struct Wrapper { inner: *const [Elem] }\n",
            "impl core::ops::Deref for Wrapper { type Target = [Elem]; fn deref(&self) -> &Self::Target { todo!() } }\n",
            "pub struct RawObj<T> { pub ty: T }\n",
            "pub enum Tok { Str(Elem) }\n",
            "pub type Obj = RawObj<Tok>;\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let shared_cell = hir
            .types
            .iter()
            .find(|decl| decl.name == "SharedCell")
            .expect("SharedCell alias");
        assert!(
            shared_cell
                .fields
                .iter()
                .any(|field| field.name.is_none() && field.type_name == "Shareable"),
            "alias targeting external type should inherit in-file trait impl: {:?}",
            shared_cell.fields
        );

        let wrapper = hir
            .types
            .iter()
            .find(|decl| decl.name == "Wrapper")
            .expect("Wrapper struct");
        assert!(
            wrapper
                .fields
                .iter()
                .any(|field| field.name.as_deref() == Some("#elem") && field.type_name == "Elem"),
            "impl Deref<Target = [Elem]> should emit #elem field: {:?}",
            wrapper.fields
        );

        let obj = hir
            .types
            .iter()
            .find(|decl| decl.name == "Obj")
            .expect("Obj alias");
        assert!(
            obj.fields
                .iter()
                .any(|field| field.name.as_deref() == Some("ty") && field.type_name == "Tok"),
            "concrete alias of same-file generic struct should instantiate fields: {:?}",
            obj.fields
        );
    }

    #[test]
    fn iter8_slice_captured_patterns_ext_impl_and_delayed_assign() {
        let source = concat!(
            "use std::fs::ReadDir;\n",
            "pub struct Elem { pub count: u32 }\n",
            "pub trait Custom {}\n",
            "impl Custom for ReadDir {}\n",
            "pub fn exercise(slice: &[Elem], res: Result<Elem, ()>, val: &Elem) {\n",
            "    match slice { [first] => { let _ = first.clone(); } _ => {} }\n",
            "    match val { captured @ Elem { .. } => { let _ = captured.clone(); } }\n",
            "    let _ = res.map_err(|_| ()).unwrap().clone();\n",
            "    let _ = ReadDir::as_ref(val);\n",
            "    let mut delayed;\n",
            "    delayed = val;\n",
            "    let _ = delayed.clone();\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        assert!(
            hir.bindings.iter().any(|binding| {
                binding.name == "first"
                    && binding.source
                        == BindingSource::FieldAccess {
                            expr: "slice#elem".to_owned(),
                        }
            }),
            "slice pattern [first] should bind to slice#elem: {:?}",
            hir.bindings
        );
        assert!(
            hir.bindings.iter().any(|binding| {
                binding.name == "captured"
                    && binding.source
                        == BindingSource::FieldAccess {
                            expr: "val".to_owned(),
                        }
            }),
            "captured pattern `captured @ Pat` should bind to scrutinee: {:?}",
            hir.bindings
        );
        assert!(
            hir.calls.iter().any(|call| {
                call.callee == "as_ref" && call.qualifier.as_deref() == Some("Custom")
            }),
            "ReadDir::as_ref should qualify through its in-file workspace trait: {:?}",
            hir.calls
        );
        assert!(
            hir.bindings.iter().any(|binding| {
                binding.name == "delayed"
                    && binding.source
                        == BindingSource::FieldAccess {
                            expr: "val".to_owned(),
                        }
            }),
            "uninitialized local assigned later should bind from RHS: {:?}",
            hir.bindings
        );
    }

    #[test]
    fn iter9_primitive_inherent_methods_do_not_resolve_to_trait_impls() {
        let source = concat!(
            "pub trait Float { fn to_bits(self) -> u64; fn is_sign_positive(self) -> bool; }\n",
            "impl Float for f64 {\n",
            "    fn to_bits(self) -> u64 { f64::to_bits(self) }\n",
            "    fn is_sign_positive(self) -> bool { f64::is_sign_positive(self) }\n",
            "}\n",
            "pub fn hash_float(f: f64) -> u64 {\n",
            "    let a = 0.0f64.to_bits();\n",
            "    let b = f.to_bits();\n",
            "    a ^ b\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        assert!(
            !hir.calls.iter().any(|call| {
                matches!(call.callee.as_str(), "to_bits" | "is_sign_positive")
                    && call.qualifier.as_deref() == Some("Float")
            }),
            "primitive UFCS f64::to_bits / f64::is_sign_positive must not rewrite to Float: {:?}",
            hir.calls
        );
        assert!(
            hir.calls.iter().any(|call| {
                call.callee == "to_bits" && call.qualifier.as_deref() == Some("core.f64")
            }),
            "primitive inherent 0.0f64.to_bits() / f.to_bits() should qualify as core.f64: {:?}",
            hir.calls
        );
    }

    #[test]
    fn iter9_either_wildcard_pos_windows_zip_and_generic_alias_args() {
        let source = concat!(
            "use core::cell::RefMut;\n",
            "use core::ops::Deref;\n",
            "pub struct Interned;\n",
            "pub struct LeftItem;\n",
            "pub struct RightItem;\n",
            "pub enum Tok<T> { Ident(T) }\n",
            "pub struct RawObj<T> { pub ty: T }\n",
            "pub type Obj = RawObj<Tok<Interned>>;\n",
            "pub type Guard<'a, T> = RefMut<'a, T>;\n",
            "pub trait Shareable<T> {\n",
            "    type Read<'a>: Deref<Target = T> where Self: 'a;\n",
            "    fn read(&self) -> Self::Read<'_>;\n",
            "}\n",
            "pub enum Port { Dual(String, RightItem) }\n",
            "pub fn exercise(e: either::Either<LeftItem, RightItem>, p: Port, xs: &[LeftItem]) {\n",
            "    match e {\n",
            "        either::Either::Left(l) => { let _ = l; }\n",
            "        either::Either::Right(r) => { let _ = r; }\n",
            "    }\n",
            "    if let Port::Dual(_, second) = p { let _ = second; }\n",
            "    let _ = xs.windows(2).all(|w| { let _ = w[0]; true });\n",
            "}\n",
        );

        let hir = file(source).expect("valid Rust should extract");

        let obj = hir
            .types
            .iter()
            .find(|decl| decl.name == "Obj")
            .expect("Obj alias");
        assert!(
            obj.fields
                .iter()
                .any(|field| field.name.as_deref() == Some("ty")
                    && field.type_name == "Tok<Interned>"),
            "concrete alias field should preserve inner generic argument Tok<Interned>: {:?}",
            obj.fields
        );

        let guard = hir
            .types
            .iter()
            .find(|decl| decl.name == "Guard")
            .expect("Guard alias");
        assert_eq!(
            guard.alias_target.as_deref(),
            Some("T"),
            "transparent wrapper generic alias should unmark alias_target to T: {guard:?}"
        );

        assert!(
            hir.bindings.iter().any(|binding| {
                binding.name == "second"
                    && binding.source
                        == BindingSource::FieldAccess {
                            expr: "p.Dual#1".to_owned(),
                        }
            }),
            "wildcard `_` in tuple struct pattern should advance field position to #1: {:?}",
            hir.bindings
        );

        assert!(
            hir.bindings.iter().any(|binding| {
                binding.name == "r"
                    && binding.source
                        == BindingSource::FieldAccess {
                            expr: "e#err".to_owned(),
                        }
            }),
            "Either::Right(r) should bind to e#err: {:?}",
            hir.bindings
        );
    }

    #[test]
    fn stdlib_option_result_as_ref_guards_against_foreign_trait_impls() {
        let src = "
pub trait CustomAsRef {
    fn as_ref(&self) -> Option<&u32>;
}
impl<T> CustomAsRef for Option<T> {
    fn as_ref(&self) -> Option<&u32> {
        let _ = self.as_ref();
        None
    }
}
struct Entry {
    opt: Option<u32>,
    res: Result<u32, u8>,
}
struct Table {
    entries: Vec<Entry>,
}
impl Table {
    fn check(&self) {
        for e in self.entries.iter() {
            let _ = e.opt.as_ref();
            let _ = e.res.as_deref();
        }
    }
}
";
        let hir = file(src).expect("parse");
        let as_ref_quals: Vec<Option<&str>> = hir
            .calls
            .iter()
            .filter(|call| call.callee == "as_ref")
            .map(|call| call.qualifier.as_deref())
            .collect();
        assert_eq!(
            as_ref_quals,
            vec![Some("core.Option"), Some("core.Option")],
            "inherent Option::as_ref should qualify as core.Option, not Option: {:?}",
            hir.calls
        );
        let as_deref_quals: Vec<Option<&str>> = hir
            .calls
            .iter()
            .filter(|call| call.callee == "as_deref")
            .map(|call| call.qualifier.as_deref())
            .collect();
        assert_eq!(
            as_deref_quals,
            vec![Some("core.Result")],
            "inherent Result::as_deref should qualify as core.Result: {:?}",
            hir.calls
        );
    }

    #[test]
    fn generic_associated_type_fields_and_params_resolve_trait_bounds() {
        let src = "
pub trait Choice {
    fn with_scope(&self);
}
pub trait FromKey {}
pub trait AsKey {
    fn as_key(&self) -> u32;
}
pub trait Config {
    type Mode: Choice + Send + Sync;
    type Handle: FromKey + AsKey + Send;
}
pub struct Store<C: Config> {
    mode: C::Mode,
}
impl<C: Config> Store<C> {
    pub fn run(&self, handle: C::Handle) -> u32 {
        self.mode.with_scope();
        handle.as_key()
    }
}
";
        let hir = file(src).expect("parse");
        let store = hir
            .types
            .iter()
            .find(|decl| decl.name == "Store")
            .expect("Store struct");
        let mode_field = store
            .fields
            .iter()
            .find(|field| field.name.as_deref() == Some("mode"))
            .expect("mode field");
        assert_eq!(
            mode_field.type_name, "Choice",
            "C::Mode field should lower to Choice: {mode_field:?}"
        );

        let handle_binding = hir
            .bindings
            .iter()
            .find(|binding| binding.name == "handle")
            .expect("handle param binding");
        assert_eq!(
            handle_binding.source,
            BindingSource::ExplicitType {
                type_name: "FromKey".to_owned(),
            }
        );
        assert_eq!(
            handle_binding.bounds,
            vec!["FromKey".to_owned(), "AsKey".to_owned()],
            "multi-bound C::Handle param should carry all in-repo bounds: {handle_binding:?}"
        );
    }

    #[test]
    fn nonnull_cell_peeling_in_repo_string_vec_and_deref_hash_no_self_edge() {
        let src = r#"
use core::cell::Cell;
use core::hash::{Hash, Hasher};
use core::ops::Deref;
use core::ptr::NonNull;
use crate::collections::vec::Vec;

struct Chunk {
    len: usize,
}
impl Chunk {
    fn is_empty(&self) -> bool {
        self.len == 0
    }
}
struct Arena {
    current: Cell<NonNull<Chunk>>,
}
impl Arena {
    unsafe fn check(&self, ptr: NonNull<Chunk>) -> bool {
        let a = self.current.get().as_ref().is_empty();
        let b = ptr.as_ref().is_empty();
        a && b
    }
}

pub struct String {
    buf: Vec<u8>,
}
impl String {
    pub fn new_in() -> Self {
        Self { buf: Vec::new_in() }
    }
    pub fn custom_len(&self) -> usize {
        self.buf.len()
    }
}
impl Deref for String {
    type Target = str;
    fn deref(&self) -> &str {
        ""
    }
}
impl Hash for String {
    fn hash<H: Hasher>(&self, state: &mut H) {
        (**self).hash(state);
    }
}
fn make_string() -> String {
    String::new_in()
}
"#;
        let hir = file(src).expect("parse");

        let arena = hir
            .types
            .iter()
            .find(|decl| decl.name == "Arena")
            .expect("Arena struct");
        assert!(
            arena.fields.iter().any(|field| {
                field.name.as_deref() == Some("current#elem") && field.type_name == "Chunk"
            }),
            "Cell<NonNull<Chunk>> should peel NonNull so current#elem is Chunk: {:?}",
            arena.fields
        );
        let ptr_binding = hir
            .bindings
            .iter()
            .find(|binding| binding.name == "ptr")
            .expect("ptr param");
        assert_eq!(
            ptr_binding.source,
            BindingSource::ExplicitType {
                type_name: "Chunk".to_owned(),
            }
        );

        let vec_new_in = hir
            .calls
            .iter()
            .find(|call| call.callee == "new_in" && call.enclosing_callable.is_some())
            .expect("Vec::new_in call");
        assert!(
            !vec_new_in.qualifier_is_path,
            "in-repo shadowed Vec::new_in should bind typed temp (not path qualifier): {vec_new_in:?}"
        );

        let hash_call = hir
            .calls
            .iter()
            .find(|call| call.callee == "hash")
            .expect("(**self).hash call");
        assert_eq!(
            hash_call.qualifier.as_deref(),
            Some("str"),
            "(**self).hash on Deref<Target = str> should qualify as str, not self: {hash_call:?}"
        );
    }

    #[test]
    fn custom_result_alias_concrete_deref_base_and_chained_generic_alias() {
        let src = "
pub type AppResult<T> = core::result::Result<T, AppError>;
pub struct AppError;
pub struct Handle;
impl Handle {
    pub fn open() -> AppResult<Self> {
        Ok(Handle)
    }
}

pub struct BorrowedPath;
pub struct OwnedPath(BorrowedPath);
impl core::ops::Deref for OwnedPath {
    type Target = BorrowedPath;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

pub struct Spanned<T>(T);
pub struct NodeP<P>(P);
pub struct NoPayload;
pub type WrappedNodeP<P> = Spanned<NodeP<P>>;
pub type WrappedNode = WrappedNodeP<NoPayload>;
";
        let hir = file(src).expect("parse");

        let open_fn = hir
            .callables
            .iter()
            .find(|callable| callable.name == "open")
            .expect("Handle::open");
        assert_eq!(
            open_fn.return_types.get(1).map(String::as_str),
            Some("Handle"),
            "AppResult<Self> should peel to Handle in return_types[1]: {:?}",
            open_fn.return_types
        );

        let owned = hir
            .types
            .iter()
            .find(|decl| decl.name == "OwnedPath")
            .expect("OwnedPath struct");
        assert!(
            owned
                .fields
                .iter()
                .any(|field| field.name.is_none() && field.type_name == "BorrowedPath"),
            "concrete impl Deref<Target = BorrowedPath> should add BorrowedPath base: {:?}",
            owned.fields
        );

        let wrapped = hir
            .types
            .iter()
            .find(|decl| decl.name == "WrappedNode")
            .expect("WrappedNode alias");
        assert_eq!(
            wrapped.alias_target.as_deref(),
            Some("Spanned<NodeP>"),
            "chained concrete alias should resolve through WrappedNodeP to Spanned<NodeP>: {wrapped:?}"
        );
    }

    #[test]
    fn iter11_derives_marker_filtering_cfg_if_and_shadowed_ok() {
        let source = r#"
use dupe::Dupe;
use serde::Serialize;
use my_err::Ok;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Dupe, Serialize)]
pub struct Token { id: u32 }

pub trait Base { fn base_op(&self); }
pub trait Derived: Base + Send + Sync + Sized + Clone + Debug + Serialize {}

cfg_if! {
    if #[cfg(feature = "mt")] {
        mod threaded;
        pub use threaded::Pool;
    } else {
        mod single;
        pub use single::Pool;
    }
}

compile! {
    if #[feature = "extra"] {
        mod extra;
    }
}

fn make_token() -> Result<Token, ()> {
    let t = Token { id: 1 };
    let _ = my_err::Ok(t);
    Ok(Token { id: 2 })
}
"#;
        let hir = file(source).expect("valid Rust should extract");

        let token = hir
            .types
            .iter()
            .find(|decl| decl.name == "Token")
            .expect("Token struct");
        let token_bases: Vec<&str> = token
            .fields
            .iter()
            .filter(|field| field.name.is_none())
            .map(|field| field.type_name.as_str())
            .collect();
        assert_eq!(
            token_bases,
            ["dupe.Dupe"],
            "#[derive] should keep workspace trait Dupe and drop std markers + foreign Serialize: {token_bases:?}"
        );

        let derived = hir
            .types
            .iter()
            .find(|decl| decl.name == "Derived")
            .expect("Derived trait");
        let derived_bases: Vec<&str> = derived
            .fields
            .iter()
            .filter(|field| field.name.is_none())
            .map(|field| field.type_name.as_str())
            .collect();
        assert_eq!(
            derived_bases,
            ["Base"],
            "trait supertype list should filter marker traits and foreign Serialize: {derived_bases:?}"
        );

        let mod_names: Vec<&str> = hir
            .mod_decls
            .iter()
            .map(|decl| decl.name.as_str())
            .collect();
        assert!(
            mod_names.contains(&"threaded")
                && mod_names.contains(&"single")
                && mod_names.contains(&"extra"),
            "cfg_if! and compile! branches should expose mod_decls: {mod_names:?}"
        );

        let ok_calls: Vec<_> = hir
            .calls
            .iter()
            .filter(|call| call.callee == "Ok")
            .collect();
        assert_eq!(
            ok_calls.len(),
            2,
            "shadowed Ok(..) and module-qualified my_err::Ok(..) should emit calls: {ok_calls:?}"
        );
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "end-to-end test covering iter 11 features and FP guards"
    )]
    fn iter11_for_enumerate_future_ufcs_tuple_and_fp_guards() {
        let source = "
use core::ops::Deref;
use std::collections::HashMap;
use codemap::Spanned;

pub struct Inner;
impl Inner {
    pub fn work(&self) {}
    pub fn clone(&self) -> Self { Inner }
    pub fn hash(&self) {}
}

#[derive(Clone, Hash, PartialOrd)]
pub struct Wrapper(Inner);
impl Deref for Wrapper {
    type Target = Inner;
    fn deref(&self) -> &Inner { &self.0 }
}

pub struct Alt;
impl Alt { pub fn alt_op(&self) {} }

pub struct CustomRef;
impl CustomRef {
    pub fn as_ref(&self) -> Alt { Alt }
    pub fn chain_self(&self) -> Self { CustomRef }
}

pub struct StmtP;
pub type AstStmt = Spanned<StmtP>;

pub enum Err<E> { Error(E) }
pub struct MyErr;
impl MyErr { pub fn detail(&self) {} }

fn parse_pair() -> Result<(Inner, Alt), Err<MyErr>> { todo!() }
fn fetch() -> impl core::future::Future<Output = Result<Inner, MyErr>> { todo!() }

fn exercise(
    w: Wrapper,
    cr: CustomRef,
    map: HashMap<Inner, Alt>,
    slice: &[Inner],
) -> Result<(), MyErr> {
    static LOCAL_INNER: Inner = Inner;
    LOCAL_INNER.work();

    w.clone();
    w.hash();
    cr.as_ref().alt_op();
    cr.chain_self().as_ref();

    let _ = slice.iter().map(|x| x.work());
    for (i, (k, v)) in map.iter().enumerate() {
        let _ = i;
        k.work();
        v.alt_op();
    }

    let awaited = fetch().await?;
    awaited.work();

    let first = parse_pair()?.0;
    first.work();

    if let Err(Err::Error(e)) = parse_pair() {
        e.detail();
    }

    <Inner as Default>::default().work();
    Ok(())
}
";
        let hir = file(source).expect("valid Rust should extract");

        let ast_stmt = hir
            .types
            .iter()
            .find(|decl| decl.name == "AstStmt")
            .expect("AstStmt alias");
        assert_eq!(
            ast_stmt.alias_target.as_deref(),
            Some("codemap.Spanned<StmtP>"),
            "cross-crate generic alias should preserve type arguments: {ast_stmt:?}"
        );

        let fetch_fn = hir
            .callables
            .iter()
            .find(|callable| callable.name == "fetch")
            .expect("fetch fn");
        assert_eq!(
            fetch_fn.return_types.get(1).map(String::as_str),
            Some("Inner"),
            "impl Future<Output = Result<Inner, MyErr>> should peel to Inner: {:?}",
            fetch_fn.return_types
        );

        let clone_call = hir
            .calls
            .iter()
            .find(|call| call.callee == "clone")
            .expect("w.clone()");
        assert_eq!(
            clone_call.qualifier.as_deref(),
            Some("core.Clone"),
            "derived Clone on Deref wrapper should not route to Inner::clone: {clone_call:?}"
        );

        let hash_call = hir
            .calls
            .iter()
            .find(|call| call.callee == "hash")
            .expect("w.hash()");
        assert_eq!(
            hash_call.qualifier.as_deref(),
            Some("core.Hash"),
            "derived Hash on Deref wrapper should not route to Inner::hash: {hash_call:?}"
        );

        let alt_op_call = hir.calls.iter().find(|call| {
            call.callee == "alt_op"
                && call
                    .qualifier
                    .as_deref()
                    .is_some_and(|qual| qual.contains("as_ref"))
        });
        assert!(
            alt_op_call.is_some(),
            "inherent CustomRef::as_ref() -> Alt should not be treated as identity: {:?}",
            hir.calls
        );

        let map_call = hir
            .calls
            .iter()
            .find(|call| call.callee == "map")
            .expect("slice.iter().map(...)");
        assert_eq!(
            map_call.qualifier.as_deref(),
            Some("core.Iterator"),
            "slice.iter().map(...) should qualify as core.Iterator, not slice: {map_call:?}"
        );

        let ufcs_default = hir
            .calls
            .iter()
            .find(|call| call.callee == "default")
            .expect("<Inner as Default>::default()");
        assert_eq!(
            ufcs_default.qualifier.as_deref(),
            Some("Inner"),
            "UFCS <Inner as Default>::default() should qualify on Inner: {ufcs_default:?}"
        );

        assert!(
            hir.bindings.iter().any(
                |binding| binding.name == "LOCAL_INNER" && binding.enclosing_callable.is_some()
            ),
            "function-local static should emit a local binding"
        );
    }

    /// XL-3: an inline module mounting tonic/prost generated code records the protobuf
    /// package, so the index can bridge it to the `.proto` declarations.
    #[test]
    fn inline_mod_records_include_proto_package() {
        let source = r#"
pub mod pb { tonic::include_proto!("user.v1"); }
pub mod raw { include!(concat!(env!("OUT_DIR"), "/billing.v2.rs")); }
pub mod plain { pub fn f() {} }
pub mod other { include!("local.rs"); }
"#;
        let hir = file(source).expect("valid Rust should extract");
        let mounts: Vec<(&str, Option<&str>)> = hir
            .mod_decls
            .iter()
            .map(|decl| (decl.name.as_str(), decl.include_proto.as_deref()))
            .collect();
        assert_eq!(
            mounts,
            [
                ("pb", Some("user.v1")),
                ("raw", Some("billing.v2")),
                ("plain", None),
                ("other", None),
            ]
        );
    }
}
