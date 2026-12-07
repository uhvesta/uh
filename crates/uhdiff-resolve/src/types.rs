//! Local receiver and expression type propagation over [`Workspace`],
//! including generic type-argument substitution.

use alloc::borrow::Cow;
use alloc::collections::BTreeSet;
use core::cell::RefCell;
use core::cmp::Reverse;
use core::{iter, ptr};

use crate::calls::{base_overloads, fn_item_trait, supertype_args};
use crate::generated;
use uhdiff_hir::fx::{FxHashMap, FxHashSet};
use uhdiff_hir::hir::{
    self, BindingSource, CallableKind, ContextualArg, GeneratedRole, Import, MethodSig, TypeKind,
};
use uhdiff_hir::ids::{CallableId, FileId, TypeId};
use uhdiff_hir::intern::SymId;
use uhdiff_hir::language::{Adapter, BUILTIN_RETURN, LambdaTarget, Registry};
use uhdiff_hir::parse::treesitter::Span;
use uhdiff_index::dep::{self, DepSlice, TableTag};
use uhdiff_index::{
    ImportTarget, IndexedBinding, IndexedCall, IndexedCallable, IndexedFile, MethodLookup,
    TypeLookup, Workspace, clean_type_path, generated_face, normalize_type_name,
    split_top_level_commas, type_param_constraint, type_param_name,
};

/// Type arguments a call infers: generic methods typed from their arguments, lambdas from
/// where they are passed. A child module (it types through this module's private helpers)
/// kept in a sibling file.
#[path = "types_infer.rs"]
mod infer;
pub(crate) use infer::{array_chain_text, single_abstract_method};

/// Globals a workspace file defines on the runtime's global object (`window.Model = ..`):
/// a child module kept in a sibling file.
#[path = "types_globals.rs"]
mod globals;
pub(crate) use globals::{defines_global, global_value_name};

/// Cycle-detection / span-specific key into [`BindingMemoState`]:
/// `(binding_idx, span_start, span_end)`.
type BindingSpanKey = (u32, u32, u32);

/// Per-thread [`classify_type_expr`] cache, reset whenever `Workspace::lookup_memo_epoch` changes.
type ClassifyTypeMemo = (
    u64,
    Vec<FxHashMap<String, (ResolvedType, Option<DepSlice>)>>,
);

/// Per-thread cache of the first global binding index named `SymId` in a directory identified by
/// its canonical first [`FileId`], reset whenever `Workspace::lookup_memo_epoch` changes.
type DirGlobalMemo = (
    u64,
    FxHashMap<(FileId, SymId), (Option<usize>, Option<DepSlice>)>,
);

/// Per-thread cache of `(normalized_owner_name, owner_type_ids, deps)` keyed by enclosing
/// [`CallableId`], reset whenever `Workspace::lookup_memo_epoch` changes.
type CallerOwnerMemo = (
    u64,
    FxHashMap<CallableId, (String, Vec<TypeId>, Option<DepSlice>)>,
);

/// Per-thread cache of [`scope_global_binding`] results keyed by `(file_id, name_sym)`, reset
/// whenever `Workspace::lookup_memo_epoch` changes.
type ScopeGlobalMemo = (
    u64,
    FxHashMap<(FileId, SymId), (Option<usize>, Option<DepSlice>)>,
);

/// Per-thread cache of [`imported_symbol_type_with_symbol`] results for viewer-independent
/// (non-Rust) file scopes keyed by `(file_id, symbol_sym)`, reset whenever
/// `Workspace::lookup_memo_epoch` changes.
type ImportedSymbolMemo = (
    u64,
    FxHashMap<(FileId, SymId), (Option<(ResolvedType, Option<String>)>, Option<DepSlice>)>,
);

/// ASCII-first [`str::trim`] with exact Unicode fallback when either boundary is non-ASCII.
#[inline]
fn trim_fast(text: &str) -> &str {
    let ascii = text.trim_ascii();
    let bytes = ascii.as_bytes();
    if let (Some(&first), Some(&last)) = (bytes.first(), bytes.last())
        && (first >= 0x7f || last >= 0x7f)
    {
        return ascii.trim();
    }
    ascii
}

/// ASCII-first [`str::trim_start`] with exact Unicode fallback.
#[inline]
fn trim_start_fast(text: &str) -> &str {
    let ascii = text.trim_ascii_start();
    if ascii.as_bytes().first().is_some_and(|&byte| byte >= 0x7f) {
        return ascii.trim_start();
    }
    ascii
}

/// ASCII-first [`str::trim_end`] with exact Unicode fallback.
#[inline]
fn trim_end_fast(text: &str) -> &str {
    let ascii = text.trim_ascii_end();
    if ascii.as_bytes().last().is_some_and(|&byte| byte >= 0x7f) {
        return ascii.trim_end();
    }
    ascii
}

/// Fast byte-scan check for `"::"` without `StrSearcher` setup.
#[inline]
fn contains_double_colon(text: &str) -> bool {
    let bytes = text.as_bytes();
    let mut idx = 0_usize;
    while idx.saturating_add(1) < bytes.len() {
        if bytes.get(idx) == Some(&b':') && bytes.get(idx.saturating_add(1)) == Some(&b':') {
            return true;
        }
        idx = idx.saturating_add(1);
    }
    false
}

/// Trims whitespace and leading `*`/`&` dereference/reference operators in one fast path.
#[inline]
fn trim_deref_fast(text: &str) -> &str {
    let trimmed = trim_fast(text);
    if matches!(trimmed.as_bytes().first(), Some(b'*' | b'&')) {
        trim_fast(trimmed.trim_start_matches(['*', '&']))
    } else {
        trimmed
    }
}

/// Equivalent to `raw.trim().trim_start_matches(['*', '&']).trim_start_matches("[]")
/// .trim_start_matches(['*', '&']).trim().trim_end_matches(['?', '!']).trim()` with an O(1)
/// fast path for already-clean ASCII type names.
#[inline]
fn clean_raw_type(raw: &str) -> &str {
    let mut cleaned = trim_fast(raw);
    if matches!(cleaned.as_bytes().first(), Some(b'*' | b'&' | b'[')) {
        cleaned = cleaned
            .trim_start_matches(['*', '&'])
            .trim_start_matches("[]")
            .trim_start_matches(['*', '&']);
        cleaned = trim_fast(cleaned);
    }
    if matches!(cleaned.as_bytes().last(), Some(b'?' | b'!')) {
        cleaned = trim_fast(cleaned.trim_end_matches(['?', '!']));
    }
    cleaned
}

/// Per-thread [`resolve_binding_cached`] cache and in-progress cycle stack, reset whenever
/// `Workspace::lookup_memo_epoch` changes.
struct BindingMemoState {
    /// Epoch of the [`Workspace`] this cache belongs to.
    epoch: u64,
    /// Fast path: `ExplicitType` bindings and bindings resolved at their own `binding.span`,
    /// keyed solely by dense `binding.idx`.
    by_binding: FxHashMap<u32, (ResolvedType, Option<DepSlice>)>,
    /// Fallback for non-`ExplicitType` bindings resolved at a different `call_span`.
    by_span: FxHashMap<BindingSpanKey, (ResolvedType, Option<DepSlice>)>,
    /// Active resolution stack for cycle detection.
    in_progress: Vec<BindingSpanKey>,
}

impl BindingMemoState {
    /// Creates an empty [`BindingMemoState`].
    fn new() -> Self {
        Self {
            epoch: 0,
            by_binding: FxHashMap::default(),
            by_span: FxHashMap::default(),
            in_progress: Vec::new(),
        }
    }

    /// Resets the cache for a new `epoch`, retaining allocated map capacity.
    fn reset(&mut self, epoch: u64) {
        self.epoch = epoch;
        self.by_binding.clear();
        self.by_span.clear();
        self.in_progress.clear();
    }
}

thread_local! {
    static CLASSIFY_TYPE_MEMO: RefCell<ClassifyTypeMemo> =
        const { RefCell::new((0, Vec::new())) };
    static BINDING_SOURCE_MEMO: RefCell<BindingMemoState> =
        RefCell::new(BindingMemoState::new());
    static DIR_GLOBAL_MEMO: RefCell<DirGlobalMemo> =
        RefCell::new((0, FxHashMap::default()));
    static CALLER_OWNER_MEMO: RefCell<CallerOwnerMemo> =
        RefCell::new((0, FxHashMap::default()));
    static SCOPE_GLOBAL_MEMO: RefCell<ScopeGlobalMemo> =
        RefCell::new((0, FxHashMap::default()));
    static IMPORTED_SYMBOL_MEMO: RefCell<ImportedSymbolMemo> =
        RefCell::new((0, FxHashMap::default()));
}

/// Resolves `(normalized_owner_name, owner_type_ids)` for `callable_id` and passes them to
/// `visit`, caching per worker thread when `Workspace::lookup_memo_epoch != 0`.
pub(crate) fn with_caller_owner<R>(
    index: &Workspace,
    callable_id: CallableId,
    owner: &str,
    owner_file: FileId,
    visit: impl FnOnce(&str, &[TypeId]) -> R,
) -> R {
    let epoch = index.lookup_memo_epoch;
    if epoch == 0 {
        let ids = match index.lookup_type(owner_file, owner) {
            TypeLookup::Found(ids) => ids,
            TypeLookup::External { import_path: _ } | TypeLookup::NotFound => Vec::new(),
        };
        return visit(normalize_type_name(owner), &ids);
    }
    let recording = dep::is_recording();
    let hit = CALLER_OWNER_MEMO.with_borrow_mut(|memo| {
        if memo.0 != epoch {
            memo.0 = epoch;
            memo.1.clear();
        }
        let entry = memo.1.get(&callable_id)?;
        if recording {
            let saved = entry.2?;
            if !dep::replay_slab(epoch, saved) {
                return None;
            }
        }
        Some((entry.0.clone(), entry.1.clone()))
    });
    if let Some((norm, ids)) = hit {
        return visit(&norm, &ids);
    }
    let mark = dep::begin_memo_frame();
    let ids = match index.lookup_type(owner_file, owner) {
        TypeLookup::Found(ids) => ids,
        TypeLookup::External { import_path: _ } | TypeLookup::NotFound => Vec::new(),
    };
    let deps = dep::finish_memo_frame_slab(epoch, mark);
    let norm = normalize_type_name(owner).to_owned();
    CALLER_OWNER_MEMO.with_borrow_mut(|memo| {
        if memo.0 == epoch {
            drop(
                memo.1
                    .insert(callable_id, (norm.clone(), ids.clone(), deps)),
            );
        }
    });
    visit(&norm, &ids)
}

/// Payload of [`ResolvedType::Internal`], boxed to keep [`ResolvedType`] compact.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct InternalType {
    /// Normalized workspace type name (e.g. `"SortedSet"`).
    pub name: String,
    /// Concrete type arguments bound to this type's `type_params` (e.g. `["ClassName"]`),
    /// each with the file it was written in, whose imports and package resolve it.
    pub type_args: Vec<(FileId, String)>,
    /// The exact type declarations the reference resolved to in its file's context
    /// (language-scoped, package-qualified). Empty only for legacy name-based results.
    pub ids: Vec<TypeId>,
    /// Transparent std smart-pointer wrappers peeled when resolving this type
    /// (e.g. `["Arc"]` for `Arc<Foo>`), so trait impls on the wrapper itself
    /// (`impl<T> Trait for Arc<T>`) remain reachable when `Foo` declares no such method.
    pub wrappers: Vec<String>,
    /// Name of a generated stub RPC member read as a value (`stub.Get` in Python gRPC),
    /// preserved across `.future()` / `.with_call()` calls without entering serialized HIR.
    pub generated_member: Option<String>,
}

/// Payload of [`ResolvedType::InterfaceLiteral`], boxed to keep [`ResolvedType`] compact.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct InterfaceLiteralType {
    /// The file the literal is written in, whose imports and package resolve its types.
    pub file_id: FileId,
    /// The methods it lists.
    pub methods: Vec<MethodSig>,
}

/// Resolved origin or type of a receiver/qualifier expression.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum ResolvedType {
    /// A known workspace type name with optional concrete generic type arguments.
    Internal(Box<InternalType>),
    /// A workspace package directory (e.g. `"internal/util"`).
    Package(String),
    /// An external stdlib or third-party origin (e.g. `"fmt"`).
    External {
        /// Whether this is stdlib or third-party.
        is_stdlib: bool,
        /// Import path or origin name (the module: `"net/http"`, `"std::collections"`).
        origin: String,
        /// The type, or the member path, inside `origin` through which the value was reached
        /// (`"Client"` for `*http.Client`, `"HashMap"`, `"path"` for Python `os.path`,
        /// `"ResponseWriter.Header"` for the unknown result of `rw.Header()`); `None` when the
        /// value is the module itself or `origin` already names the type (Java
        /// `"java.util.List"`). External boundary ids are `ext::{origin}.{member}.{callee}`.
        member: Option<String>,
    },
    /// Several workspace types, any of which the value may hold: a union annotation whose
    /// members resolve to different types (`A | B`). Each member is [`Self::Internal`], except
    /// one trailing [`Self::Unknown`] for an alternative the workspace cannot type
    /// (`p or default()` with `p` undeclared).
    Union(Vec<Self>),
    /// A language-predeclared builtin interface or function type (e.g. Go `error`, `func(...)`).
    Builtin,
    /// An anonymous interface type listing `methods`, written in `file_id` (Go
    /// `srv.(interface{ testEmbeddedByValue() })`): a call to a listed method runs on whichever
    /// workspace type with all of them the value holds ([`Workspace::literal_interface_impls`]).
    /// Otherwise it is [`Self::Builtin`].
    InterfaceLiteral(Box<InterfaceLiteralType>),
    /// Type could not be determined statically.
    Unknown,
}

impl ResolvedType {
    /// Constructs a boxed [`Self::Internal`] variant.
    #[must_use]
    pub fn internal(name: String, type_args: Vec<(FileId, String)>, ids: Vec<TypeId>) -> Self {
        Self::Internal(Box::new(InternalType {
            name,
            type_args,
            ids,
            wrappers: Vec::new(),
            generated_member: None,
        }))
    }

    /// Constructs a boxed [`Self::InterfaceLiteral`] variant.
    #[must_use]
    pub fn interface_literal(file_id: FileId, methods: Vec<MethodSig>) -> Self {
        Self::InterfaceLiteral(Box::new(InterfaceLiteralType { file_id, methods }))
    }
}

/// Splits a Rust smart-pointer wrapper type expression (`"Arc<Foo>"`, `"std.sync.Arc<Foo>"`,
/// `"Box<dyn Bar>"`) into `(is_std_prefixed, "Arc", "Foo")` when the outer type is one of
/// `Arc`, `Rc`, `Box`, or `Pin`.
fn split_rust_smart_pointer(cleaned: &str) -> Option<(bool, &str, &str)> {
    let open = cleaned.find('<')?;
    if !cleaned.ends_with('>') {
        return None;
    }
    let wrapper = trim_fast(cleaned.get(..open)?);
    let is_std_prefixed = wrapper.starts_with("std.")
        || wrapper.starts_with("alloc.")
        || wrapper.starts_with("core.");
    let short_wrapper = wrapper.rsplit(['.', ':']).next().unwrap_or(wrapper);
    if !matches!(short_wrapper, "Arc" | "Rc" | "Box" | "Pin") {
        return None;
    }
    let inner = trim_fast(cleaned.get(open.saturating_add(1)..cleaned.len().saturating_sub(1))?);
    (!inner.is_empty()).then_some((is_std_prefixed, short_wrapper, inner))
}

/// Resolves the static type or package origin of `expr` (e.g. `"s"`, `"s.store"`,
/// `"NewServer().Store()"`, `"names.SortedSlice()"`) at `call_span`.
#[must_use]
pub fn resolve_expr_type(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    enclosing_callable: Option<CallableId>,
    call_span: Span,
    expr: &str,
    depth: u8,
) -> ResolvedType {
    resolve_chain(
        index,
        registry,
        file_id,
        enclosing_callable,
        call_span,
        expr,
        false,
        depth,
    )
}

/// Pre-computed lookup outcome passed via [`RootHints`].
#[derive(Default)]
pub(crate) enum LookupHint<T> {
    /// Lookup has not been performed yet.
    #[default]
    Unknown,
    /// Lookup was already performed and returned this result.
    Known(Option<T>),
}

impl<T> LookupHint<T> {
    /// Consumes the hint if `applies` and known, otherwise computes via `compute`.
    fn resolve_if(self, applies: bool, compute: impl FnOnce() -> Option<T>) -> Option<T> {
        if applies && let Self::Known(cached) = self {
            return cached;
        }
        compute()
    }
}

impl<T: Copy> LookupHint<T> {
    /// Returns the cached value if known, otherwise computes and stores it.
    fn get_or_compute(&mut self, compute: impl FnOnce() -> Option<T>) -> Option<T> {
        match *self {
            Self::Known(cached) => cached,
            Self::Unknown => {
                let computed = compute();
                *self = Self::Known(computed);
                computed
            }
        }
    }
}

/// Pre-resolved lookups for a single-segment root expression passed from
/// `resolve_qualified_or_method` so `resolve_root_segment` does not repeat the same
/// `find_binding_in_scope` and `match_file_import` calls.
#[derive(Default)]
pub(crate) struct RootHints<'idx> {
    /// Pre-computed `find_binding_in_scope` for the exact qualifier, when already run.
    binding: LookupHint<&'idx IndexedBinding>,
    /// Pre-computed `match_file_import` for the exact qualifier, when already run.
    import: LookupHint<ResolvedType>,
}

impl<'idx> RootHints<'idx> {
    /// Constructs [`RootHints`] from pre-computed binding and import lookup hints.
    pub(crate) const fn new(
        binding: LookupHint<&'idx IndexedBinding>,
        import: LookupHint<ResolvedType>,
    ) -> Self {
        Self { binding, import }
    }
}

/// Like [`resolve_expr_type`], but when `is_path` the root segment is a `::` path (module or
/// type), so a local binding of the same name does not shadow it.
pub(crate) fn resolve_path_or_expr_type(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    enclosing_callable: Option<CallableId>,
    call_span: Span,
    expr: &str,
    is_path: bool,
) -> ResolvedType {
    resolve_chain_with_hints(
        index,
        registry,
        file_id,
        enclosing_callable,
        call_span,
        expr,
        is_path,
        0,
        RootHints::default(),
    )
}

/// Like [`resolve_path_or_expr_type`], reusing pre-computed binding/import lookups for a
/// single-segment root when `hints` supplies them.
#[expect(
    clippy::too_many_arguments,
    reason = "expression context, path-root flag, and pre-computed root hints"
)]
pub(crate) fn resolve_path_or_expr_type_with_hints(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    enclosing_callable: Option<CallableId>,
    call_span: Span,
    expr: &str,
    is_path: bool,
    hints: RootHints<'_>,
) -> ResolvedType {
    resolve_chain_with_hints(
        index,
        registry,
        file_id,
        enclosing_callable,
        call_span,
        expr,
        is_path,
        0,
        hints,
    )
}

/// `OutputMode.Output#assoc`, the adapter's spelling of `OM::Output` for a generic `OM` whose
/// one bound is `OutputMode`: the trait's associated type is whatever implements the bound
/// it declares (`type Output: Mode;`), so its path calls are that trait's.
fn associated_type_bound(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    expr: &str,
) -> Option<ResolvedType> {
    let (owner, assoc) = expr.strip_suffix("#assoc")?.rsplit_once('.')?;
    if owner.contains(['(', '.', '<', '[']) {
        return None;
    }
    let TypeLookup::Found(ids) = index.lookup_type(file_id, owner) else {
        return None;
    };
    let [id] = ids.as_slice() else {
        return None;
    };
    let decl = index.types.get(id.idx())?;
    let field = format!("#assoc.{assoc}");
    let bound = decl
        .fields
        .iter()
        .find(|candidate| candidate.name.as_deref() == Some(field.as_str()))?;
    match classify_type_expr(index, registry, decl.file_id, &bound.type_name) {
        found @ ResolvedType::Internal(_) => Some(found),
        ResolvedType::Package(_)
        | ResolvedType::External {
            is_stdlib: _,
            origin: _,
            member: _,
        }
        | ResolvedType::Builtin
        | ResolvedType::InterfaceLiteral(_)
        | ResolvedType::Union(_)
        | ResolvedType::Unknown => None,
    }
}

/// Shared body of [`resolve_expr_type`]: the root is a path when `path_root` or when the first
/// segment is followed by `::`.
#[expect(
    clippy::too_many_arguments,
    reason = "expression context plus the path-root flag"
)]
fn resolve_chain(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    enclosing_callable: Option<CallableId>,
    call_span: Span,
    expr: &str,
    path_root: bool,
    depth: u8,
) -> ResolvedType {
    resolve_chain_with_hints(
        index,
        registry,
        file_id,
        enclosing_callable,
        call_span,
        expr,
        path_root,
        depth,
        RootHints::default(),
    )
}

/// Shared body of [`resolve_chain`] with optional pre-computed single-segment root hints.
#[expect(
    clippy::too_many_arguments,
    reason = "expression context, path-root flag, depth, and optional root hints"
)]
fn resolve_chain_with_hints(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    enclosing_callable: Option<CallableId>,
    call_span: Span,
    expr: &str,
    path_root: bool,
    depth: u8,
    hints: RootHints<'_>,
) -> ResolvedType {
    walk_chain(
        index,
        registry,
        file_id,
        enclosing_callable,
        call_span,
        expr,
        (path_root, false),
        depth,
        hints,
    )
    .0
}

/// The walk behind [`resolve_chain_with_hints`]: the type of the chain `expr`, and, when
/// `want_text` and the chain has several steps and ends in a library value, the declared
/// type text of that value (its type arguments included) with the file it is written in.
#[expect(
    clippy::too_many_arguments,
    reason = "expression context, path-root and text flags, depth, and optional root hints"
)]
#[expect(
    clippy::too_many_lines,
    reason = "the root, then each step, as one walk over the chain"
)]
#[expect(
    clippy::cognitive_complexity,
    reason = "the root's shapes (index read, `#assoc`, global object) then each step, in order"
)]
fn walk_chain(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    enclosing_callable: Option<CallableId>,
    call_span: Span,
    expr: &str,
    (path_root, want_text): (bool, bool),
    depth: u8,
    hints: RootHints<'_>,
) -> (ResolvedType, Option<(FileId, String)>) {
    if depth > 12 {
        return (ResolvedType::Unknown, None);
    }

    let trimmed = trim_deref_fast(expr);
    if trimmed.is_empty() {
        return (ResolvedType::Unknown, None);
    }
    if trimmed.ends_with("#assoc")
        && let Some(bound) = associated_type_bound(index, registry, file_id, trimmed)
    {
        return (bound, None);
    }
    // `window.Model.build`: the workspace global `Model` reached through the global object.
    if !path_root
        && let Some(rest) = globals::through_global_object(
            index,
            registry,
            (file_id, enclosing_callable, call_span),
            trimmed,
        )
    {
        return walk_chain(
            index,
            registry,
            file_id,
            enclosing_callable,
            call_span,
            rest,
            (path_root, want_text),
            depth.saturating_add(1),
            RootHints::default(),
        );
    }

    // Fast path for single-segment chains (`self`, `x`, `foo()`, `items[0]`): avoids splitting.
    if !has_chain_separator(trimmed) {
        let root_hints = if trimmed == expr {
            hints
        } else {
            RootHints::default()
        };
        let root = resolve_root_segment(
            index,
            registry,
            file_id,
            (enclosing_callable, path_root),
            call_span,
            trimmed,
            depth,
            root_hints,
        );
        return (root, None);
    }

    // `crate::proto::Conn.new()`: a `::` path the file imports as a whole (the adapter's
    // alias for a path call's type) is one root, not a walk from `crate`.
    if contains_double_colon(trimmed)
        && !trimmed.contains(['(', '['])
        && let found @ ResolvedType::Internal(_) =
            classify_type_expr(index, registry, file_id, trimmed)
    {
        return (found, None);
    }
    let imported_path = trimmed
        .split_once('.')
        .map(|(head, _)| trim_fast(head))
        .filter(|head| {
            contains_double_colon(head)
                && !head.contains(['(', '<', '['])
                && index.find_import(file_id, head).is_some()
        });
    let chain_steps = imported_path.map_or_else(
        || split_chain(trimmed),
        |head| {
            let mut combined = ChainSteps::new();
            combined.push(head);
            for seg in split_chain(trimmed.get(head.len()..).unwrap_or_default()).as_slice() {
                combined.push(seg);
            }
            combined
        },
    );
    let steps = chain_steps.as_slice();
    let Some(first) = steps.first() else {
        return (ResolvedType::Unknown, None);
    };

    let first_is_path = path_root
        || imported_path.is_some()
        || trimmed
            .strip_prefix(*first)
            .is_some_and(|rest| trim_start_fast(rest).starts_with("::"))
        || calls_imported_item(index, file_id, steps);
    let mut current = resolve_root_segment(
        index,
        registry,
        file_id,
        (enclosing_callable, first_is_path),
        call_span,
        first,
        depth,
        RootHints::default(),
    );
    let mut skip_steps: usize = 1;
    if current == ResolvedType::Unknown && contains_double_colon(trimmed) && steps.len() >= 2 {
        let max_prefix = steps.len().min(6);
        for count in (2..=max_prefix).rev() {
            let Some(prefix_steps) = steps.get(..count) else {
                continue;
            };
            if prefix_steps.iter().any(|seg| seg.contains(['(', '[', '<'])) {
                continue;
            }
            let joined = prefix_steps.join("::");
            let matches_prefix = trimmed.starts_with(&joined)
                && trimmed.get(joined.len()..).is_some_and(|rest| {
                    rest.is_empty() || rest.starts_with([':', '.', '(', '[', '<'])
                });
            if matches_prefix
                && let found @ ResolvedType::Internal(_) =
                    classify_type_expr(index, registry, file_id, &joined)
            {
                current = found;
                skip_steps = count;
                break;
            }
        }
    }
    if current == ResolvedType::Unknown
        && skip_steps == 1
        && let Some(second) = steps.get(1)
        && !first.contains(['(', '[', '<'])
        && !second.contains(['(', '[', '<'])
    {
        let qualified = format!("{first}.{second}");
        if let found @ ResolvedType::Internal(_) =
            classify_type_expr(index, registry, file_id, &qualified)
        {
            current = found;
            skip_steps = 2;
        }
    }
    if current == ResolvedType::Unknown
        && !first_is_path
        && let Some(found) = fn_item_root(index, (file_id, enclosing_callable, call_span), steps)
    {
        current = found;
    }
    if current == ResolvedType::Unknown
        && skip_steps == 1
        && let Some(base_root) = first.strip_suffix("#elem")
        && let Some(tuple_idx) = steps.get(1)
        && tuple_idx.bytes().all(|byte| byte.is_ascii_digit())
    {
        let base_ty = resolve_chain(
            index,
            registry,
            file_id,
            enclosing_callable,
            call_span,
            base_root,
            first_is_path,
            depth.saturating_add(1),
        );
        if let ResolvedType::Internal(inner) = base_ty
            && let Some((elem_file, elem_ty)) = owner_field(
                index,
                &inner.name,
                &inner.ids,
                &format!("#elem.{tuple_idx}"),
                file_id,
            )
        {
            current = classify_type_expr(index, registry, elem_file, &elem_ty);
            skip_steps = 2;
        }
    }

    let mut cursor = 0;
    let mut stopped_at = None;
    // The declared type text of `current` while it is a library value whose text is known.
    let mut declared: Option<(FileId, String)> = None;
    for (step_no, step) in steps.iter().enumerate().skip(skip_steps) {
        let step_at = trimmed
            .get(cursor..)
            .and_then(|rest| rest.find(*step))
            .map_or(cursor, |at| cursor.saturating_add(at));
        cursor = step_at.saturating_add(step.len());
        if step_no == 1
            && current == ResolvedType::Unknown
            && first_is_path
            && step.ends_with(')')
            && index
                .files
                .get(file_id.idx())
                .and_then(|file| registry.by_id(file.language_id))
                .is_some_and(Adapter::bare_calls_search_imported_files)
            && let Some(found) = resolve_call_segment(
                index,
                registry,
                file_id,
                enclosing_callable,
                call_span,
                step,
                0,
                depth.saturating_add(1),
            )
            && found != ResolvedType::Unknown
        {
            current = found;
            let next = steps.get(step_no.saturating_add(1));
            if chain_stops(index, file_id, &current, next) {
                stopped_at = Some(step_no);
                break;
            }
            continue;
        }
        // A `::` segment of an external path (`Error` of `io::Error::new`) names a module or
        // type of it, never a field of a value: it stays named by its path.
        // (A chain whose root is a path is one up to its first call; Rust writes an imported
        // path's root as one name, `tree_sitter__Parser.new()`, and has no value fields
        // named like a constructor.)
        let before = trimmed.get(..step_at).unwrap_or_default();
        let unbroken = !before.contains(['(', '[']);
        let path_step = trim_end_fast(before).ends_with("::") || (path_root && unbroken);
        if path_step && external_path_segment(&current, step) {
            current = external_member(&current, step);
            continue;
        }
        if (path_step || (unbroken && file_language(index, file_id) == Some("rust")))
            && external_path_constructor(&current, step)
        {
            continue;
        }
        // `obj.(*DirLock).refs`: a Go type assertion yields the asserted type, or panics.
        if let Some(asserted) = asserted_type(step) {
            current = classify_type_expr(index, registry, file_id, asserted);
            declared = None;
            let next = steps.get(step_no.saturating_add(1));
            if chain_stops(index, file_id, &current, next) {
                stopped_at = Some(step_no);
                break;
            }
            continue;
        }
        // A member of a library value, typed by the adapter from the value's declared type
        // arguments (Java `pets.stream().findFirst().get()` on a `List<Pet>` is a `Pet`).
        if let Some(value) = library_value_member(
            (index, registry),
            (file_id, enclosing_callable, call_span),
            (&current, &mut declared),
            (step_no == 1 && skip_steps == 1).then_some(*first),
            (trimmed.get(..step_at).unwrap_or_default(), step),
            depth,
        ) {
            current = value;
            let next = steps.get(step_no.saturating_add(1));
            if chain_stops(index, file_id, &current, next)
                && !types_next_member(
                    (index, registry),
                    (file_id, call_span),
                    (&current, declared.as_ref()),
                    (trimmed, cursor),
                    next,
                )
            {
                stopped_at = Some(step_no);
                break;
            }
            continue;
        }
        // `self.items.pop().run()`: what the collection holds, as `self.items[0]` reads it.
        if let Some(element) = accessed_element(
            (index, registry),
            (file_id, enclosing_callable, call_span),
            (&current, trimmed.get(..step_at).unwrap_or_default(), step),
            path_root,
            depth,
        ) {
            current = element;
            declared = None;
            continue;
        }
        // The written argument list counts when present; chain qualifiers drop arguments, so
        // an empty `()` defers to the link's own call site. Field accesses without `(` never
        // consult `arity` in `advance_step`, so skip the call-index lookup for them.
        let arity = if step_is_call_like(step) {
            call_arg_count(step).or_else(|| {
                let qualifier = trim_end_fast(
                    trim_end_fast(trimmed.get(..step_at)?).trim_end_matches(['.', ':', '?']),
                );
                let name = trim_fast(step.split(['(', '[', '<']).next()?);
                index.chain_link_arg_count(file_id, call_span, qualifier, name)
            })
        } else {
            None
        };
        let held = matches!(
            current,
            ResolvedType::External {
                is_stdlib: _,
                origin: _,
                member: _
            }
        )
        .then(|| {
            let recv = trim_end_fast(trimmed.get(..step_at)?).strip_suffix('.')?;
            let name = trim_fast(step.split('(').next()?);
            context_var_value(
                index,
                registry,
                (file_id, enclosing_callable, call_span),
                (recv, name, step),
                depth,
            )
        })
        .flatten();
        // A generic identity (`Util.checkNotNull(r, "r")`) has its argument's type.
        let known = held.or_else(|| {
            let recv = trim_end_fast(trimmed.get(..step_at)?).strip_suffix('.')?;
            let name = trim_fast(step.split('(').next()?);
            identity_return(
                (index, registry),
                (file_id, call_span),
                &current,
                (recv, name),
            )
        });
        // A call of a generic method is read with the type arguments its arguments infer
        // (`first(pets)` as `first<Pet>(pets)`), which the step then substitutes as written.
        let inferred = match (&known, &current) {
            (None, ResolvedType::Internal(inner)) => infer::inferred_call_step(
                index,
                registry,
                (file_id, call_span),
                inner,
                (trimmed.get(..step_at).unwrap_or_default(), step),
            ),
            _ => None,
        };
        let typed_step = inferred.as_deref().unwrap_or(step);
        let advanced = known.unwrap_or_else(|| {
            advance_step(
                index,
                registry,
                file_id,
                &current,
                (typed_step, arity),
                depth,
            )
        });
        let next = steps.get(step_no.saturating_add(1));
        (current, declared) = member_of_workspace_value(
            (index, registry),
            (file_id, call_span),
            (&current, advanced),
            (
                trimmed.get(..step_at).unwrap_or_default(),
                typed_step,
                arity,
            ),
            next.is_some() || want_text,
        );
        if chain_stops(index, file_id, &current, next)
            && !types_next_member(
                (index, registry),
                (file_id, call_span),
                (&current, declared.as_ref()),
                (trimmed, cursor),
                next,
            )
        {
            stopped_at = Some(step_no);
            break;
        }
    }
    // The rest of a chain on an external value stays that origin's, named by the steps it
    // takes (`rw.Header().Get` -> member `ResponseWriter.Header`, [`external_member`]).
    if let Some(stop) = stopped_at
        && matches!(
            current,
            ResolvedType::External {
                is_stdlib: _,
                origin: _,
                member: _
            }
        )
    {
        // As in [`advance_step`]: a step the adapter types keeps the chain typed (Go
        // `rw.Header().Get` -> `net/http.Header`); any other method result, or field of an
        // external value, is untyped (`items.get(0)` on a `java.util.List<T>` is not
        // `List.get`), and only a module's member is named by its path (`os.path`).
        for step in steps.iter().skip(stop.saturating_add(1)) {
            current = external_step(index, registry, file_id, &current, step);
            declared = None;
            if current == ResolvedType::Unknown {
                break;
            }
        }
    }

    (current, declared)
}

/// Walks top-level dot prefixes of `chain` in a single `O(K)` pass to find the first prefix
/// whose resolved type is external or a generated reference, returning `(is_stdlib, origin,
/// member, dot_byte_offset)` when `has_blocking_tail(&chain[dot_byte_offset..])` is `false`.
///
/// Only called after the root segment (`chain[..first_dot]`) has already resolved to a
/// non-generated workspace [`ResolvedType::Internal`].
#[expect(
    clippy::too_many_lines,
    reason = "mirrors resolve_chain step advancement to avoid O(K^2) prefix re-resolution"
)]
pub(crate) fn find_external_or_generated_prefix(
    index: &Workspace,
    registry: &Registry,
    (file_id, enclosing_callable, call_span): (FileId, Option<CallableId>, Span),
    chain: &str,
    root_type: ResolvedType,
    has_blocking_tail: &dyn Fn(&str) -> bool,
) -> Option<(bool, String, Option<String>, usize)> {
    // Exotic syntax (leading whitespace, dereference, `::`, generics/index containing dots):
    // fall back to exact prefix resolution so edge cases stay 100% identical.
    if trim_fast(chain) != chain
        || chain.starts_with(['*', '&'])
        || contains_double_colon(chain)
        || chain.contains(['<', '['])
    {
        let mut parens: u32 = 0;
        for (idx, ch) in chain.char_indices() {
            match ch {
                '(' => parens = parens.saturating_add(1),
                ')' => parens = parens.saturating_sub(1),
                '.' if parens == 0 && idx > 0 => {
                    let (Some(prefix), Some(suffix)) = (chain.get(..idx), chain.get(idx..)) else {
                        continue;
                    };
                    let ty = resolve_path_or_expr_type(
                        index,
                        registry,
                        file_id,
                        enclosing_callable,
                        call_span,
                        prefix,
                        false,
                    );
                    if let ResolvedType::External {
                        is_stdlib,
                        origin,
                        member,
                    } = ty
                    {
                        return (!has_blocking_tail(suffix))
                            .then_some((is_stdlib, origin, member, idx));
                    }
                    if let ResolvedType::Internal(inner) = ty
                        && index.is_generated_reference(file_id, &inner.ids)
                    {
                        return (!has_blocking_tail(suffix))
                            .then(|| generated_prefix_target(&inner, suffix))
                            .flatten()
                            .map(|(is_stdlib, origin, member)| (is_stdlib, origin, member, idx));
                    }
                }
                _ => {}
            }
        }
        return None;
    }

    let chain_steps = split_chain(chain);
    let steps = chain_steps.as_slice();
    // A 1- or 2-step chain (`a` or `a.b`) has at most one `.` whose prefix is `root`, which the
    // caller already confirmed is a non-generated internal type.
    if steps.len() < 3 {
        return None;
    }
    let first = *steps.first()?;
    let first_is_path = calls_imported_item(index, file_id, steps);
    let mut current = if first_is_path {
        resolve_root_segment(
            index,
            registry,
            file_id,
            (enclosing_callable, true),
            call_span,
            first,
            0,
            RootHints::default(),
        )
    } else {
        root_type
    };
    let mut cursor = first.len();
    let last_step = steps.len().saturating_sub(1);
    for (step_no, step) in steps
        .iter()
        .enumerate()
        .skip(1)
        .take(last_step.saturating_sub(1))
    {
        let step_at = chain
            .get(cursor..)
            .and_then(|rest| rest.find(*step))
            .map_or(cursor, |at| cursor.saturating_add(at));
        cursor = step_at.saturating_add(step.len());
        if let Some(asserted) = asserted_type(step) {
            current = classify_type_expr(index, registry, file_id, asserted);
        } else if let Some(element) = accessed_element(
            (index, registry),
            (file_id, enclosing_callable, call_span),
            (&current, chain.get(..step_at).unwrap_or_default(), step),
            false,
            0,
        ) {
            current = element;
        } else {
            let arity = if step_is_call_like(step) {
                call_arg_count(step).or_else(|| {
                    let qualifier = trim_end_fast(
                        trim_end_fast(chain.get(..step_at)?).trim_end_matches(['.', ':', '?']),
                    );
                    let name = trim_fast(step.split(['(', '[', '<']).next()?);
                    index.chain_link_arg_count(file_id, call_span, qualifier, name)
                })
            } else {
                None
            };
            let held = matches!(
                current,
                ResolvedType::External {
                    is_stdlib: _,
                    origin: _,
                    member: _
                }
            )
            .then(|| {
                let recv = trim_end_fast(chain.get(..step_at)?).strip_suffix('.')?;
                let name = trim_fast(step.split('(').next()?);
                context_var_value(
                    index,
                    registry,
                    (file_id, enclosing_callable, call_span),
                    (recv, name, step),
                    0,
                )
            })
            .flatten();
            current = held.unwrap_or_else(|| {
                advance_step(index, registry, file_id, &current, (step, arity), 0)
            });
        }

        // Check `current` at the `.` separating this step from the next step.
        if let Some(dot_rel) = chain.get(cursor..).and_then(|rest| rest.find('.')) {
            let dot_idx = cursor.saturating_add(dot_rel);
            let suffix = chain.get(dot_idx..).unwrap_or_default();
            if let ResolvedType::External {
                is_stdlib,
                origin,
                member,
            } = current
            {
                return (!has_blocking_tail(suffix))
                    .then_some((is_stdlib, origin, member, dot_idx));
            }
            if let ResolvedType::Internal(inner) = &current
                && index.is_generated_reference(file_id, &inner.ids)
            {
                return (!has_blocking_tail(suffix))
                    .then(|| generated_prefix_target(inner, suffix))
                    .flatten()
                    .map(|(is_stdlib, origin, member)| (is_stdlib, origin, member, dot_idx));
            }
        }

        let next = steps.get(step_no.saturating_add(1));
        if chain_stops(index, file_id, &current, next) {
            break;
        }
    }
    None
}

/// Resolves a generated prefix's `(is_stdlib, origin, member)` without leaking `#gen:` wrapper
/// markers into external chain origins.
fn generated_prefix_target(
    inner: &InternalType,
    suffix: &str,
) -> Option<(bool, String, Option<String>)> {
    let Some(spec) = inner.name.strip_prefix(generated::WRAPPED_PREFIX) else {
        return Some((false, format!("generated::{}", inner.name), None));
    };
    let next_member = trim_start_fast(suffix.trim_start_matches('.'))
        .split(['(', '.', '[', '<', ':'])
        .next()
        .unwrap_or("");
    let mut rest = spec;
    while let Some((layer, inner_spec)) = generated::split_layer(rest) {
        if layer.transparent
            && !next_member.is_empty()
            && layer.yield_of(next_member) == generated::Yield::Opaque
        {
            rest = inner_spec;
            continue;
        }
        if !next_member.is_empty()
            && matches!(
                layer.yield_of(next_member),
                generated::Yield::Inner { extra_slots: _ }
            )
        {
            return None;
        }
        return Some((
            layer.is_stdlib,
            layer.origin.to_owned(),
            Some(layer.type_name.to_owned()),
        ));
    }
    match generated::target_of(rest) {
        generated::Target::Name(name) if !name.is_empty() => {
            Some((false, format!("generated::{name}"), None))
        }
        generated::Target::Message(_)
        | generated::Target::Builtin
        | generated::Target::Name(_)
        | generated::Target::Nothing => None,
    }
}

/// `be_u8.map(..).parse(input)` on a Rust fn item (`src/number/complete.rs`): the root
/// is the workspace trait a blanket impl gives every such type, when it declares the method
/// the next step calls ([`fn_item_trait`]).
fn fn_item_root(
    index: &Workspace,
    at: (FileId, Option<CallableId>, Span),
    steps: &[&str],
) -> Option<ResolvedType> {
    let (first, next) = (steps.first()?, steps.get(1)?);
    if !next.ends_with(')') || !marks_path_qualifiers(index, at.0) {
        return None;
    }
    let method = trim_fast(next.split(['(', '<']).next()?);
    let (name, id) = fn_item_trait(index, at, first, method)?;
    Some(ResolvedType::internal(name, Vec::new(), vec![id]))
}

/// Resolves a synthetic tuple-element lookup on a destructured binding (`let (l, r) = &**l_r;`
/// where `l` is `l_r#0` and `l_r` is an enum variant payload `Box<(A, B)>` ->
/// `Enum.Variant#1#elem#0`).
fn resolve_tuple_payload_binding(
    index: &Workspace,
    registry: &Registry,
    site: (FileId, Option<CallableId>, Span),
    base_seg: &str,
    depth: u8,
) -> Option<ResolvedType> {
    let (var_root, idx_str) = base_seg.rsplit_once('#')?;
    if var_root.is_empty()
        || idx_str.is_empty()
        || !idx_str.bytes().all(|byte| byte.is_ascii_digit())
    {
        return None;
    }
    let base_binding = find_binding_in_scope(index, site.0, site.1, site.2, var_root)?;
    let mut try_exprs: Vec<String> = Vec::new();
    if let BindingSource::FieldAccess { expr } = &base_binding.source {
        try_exprs.push(format!("{expr}#{idx_str}"));
        try_exprs.push(format!("{expr}#elem#{idx_str}"));
    } else if let BindingSource::OrFallback { declared, fallback } = &base_binding.source {
        if let Some(expr) = declared.as_deref() {
            try_exprs.push(format!("{expr}#{idx_str}"));
            try_exprs.push(format!("{expr}#elem#{idx_str}"));
        }
        if let BindingSource::FieldAccess { expr } = fallback.as_ref() {
            try_exprs.push(format!("{expr}#{idx_str}"));
            try_exprs.push(format!("{expr}#elem#{idx_str}"));
        }
    } else {
        return None;
    }
    for candidate in try_exprs {
        let resolved = resolve_expr_type(
            index,
            registry,
            base_binding.file_id,
            base_binding.enclosing_callable,
            base_binding.span,
            &candidate,
            depth.saturating_add(1),
        );
        if resolved != ResolvedType::Unknown {
            return Some(resolved);
        }
    }
    None
}

/// Resolves the first segment of a dotted chain (import, local binding, global, or call).
#[expect(
    clippy::too_many_arguments,
    reason = "expression context, path-root flag, depth, and optional pre-computed hints"
)]
#[expect(
    clippy::too_many_lines,
    reason = "ordered fallbacks for every root segment shape"
)]
#[expect(
    clippy::cognitive_complexity,
    reason = "ordered fallbacks for every root segment shape"
)]
fn resolve_root_segment(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    (enclosing_callable, is_path): (Option<CallableId>, bool),
    call_span: Span,
    segment: &str,
    depth: u8,
    hints: RootHints<'_>,
) -> ResolvedType {
    // Handle parenthesized type conversions like `(*time.Duration)(d)` -> `*time.Duration`.
    if let Some(conv_ty) = extract_paren_conversion_type(segment) {
        let resolved = classify_type_expr(index, registry, file_id, conv_ty);
        if resolved != ResolvedType::Unknown {
            return resolved;
        }
    }

    // Parenthesized dereference receivers like `(*n)` -> `n`.
    if let Some(inner) = segment
        .strip_prefix("(*")
        .and_then(|rest| rest.strip_suffix(')'))
        && !inner.contains(['(', ')'])
    {
        return resolve_expr_type(
            index,
            registry,
            file_id,
            enclosing_callable,
            call_span,
            trim_fast(inner),
            depth.saturating_add(1),
        );
    }

    // Strip trailing index expressions like `digests[0]` or `b[k][sz][c]` -> `b`
    // (but keep generics `NewSet[T]()`).
    let base_seg = if !segment.ends_with(')')
        && segment.ends_with(']')
        && let Some(open) = segment.find('[')
        && let Some(prefix) = segment.get(..open)
        && let Some(suffix) = segment.get(open..)
        && index_groups(suffix).is_some()
    {
        trim_fast(prefix)
    } else {
        segment
    };

    // Handle `this` / `self` / `Self` / `super` receivers inside methods.
    if matches!(base_seg, "this" | "self" | "Self" | "super")
        && let Some(cid) = enclosing_callable
        && let Some(callable) = index.callables.get(cid.idx())
        && let Some(owner) = callable.owner_type.as_deref()
    {
        if base_seg != segment {
            // `self[i]` indexes into `self`; never treat it as `self`'s own type.
            if let Some(suffix) = segment.get(base_seg.len()..)
                && let Some(binding) =
                    find_binding_in_scope(index, file_id, enclosing_callable, call_span, base_seg)
                && let BindingSource::ExplicitType { type_name } = &binding.source
                && let Some((ty_file, ty)) =
                    indexed_type_text(index, binding.file_id, type_name.clone(), suffix)
            {
                return classify_type_expr(index, registry, ty_file, &ty);
            }
            return ResolvedType::Unknown;
        }
        let (owner_norm, ids) =
            with_caller_owner(index, cid, owner, callable.file_id, |norm, found_ids| {
                (norm.to_owned(), found_ids.to_vec())
            });
        // A `self` binding written with the receiver's type arguments (`impl<F: Parser> Parser
        // for Map<F>` binds `self: Map<Parser>`) types its fields and results through them.
        if base_seg == "self"
            && let Some(binding) = hints.binding.resolve_if(base_seg == segment, || {
                find_binding_in_scope(index, file_id, enclosing_callable, call_span, "self")
            })
            && let ResolvedType::Internal(bound) = resolve_binding_source(
                index,
                registry,
                file_id,
                enclosing_callable,
                call_span,
                &binding.source,
                depth.saturating_add(1),
            )
            && !bound.type_args.is_empty()
            && bound.ids == ids
        {
            return ResolvedType::Internal(bound);
        }
        return ResolvedType::internal(owner_norm, Vec::new(), ids);
    }

    if let Some(call_ret) = resolve_call_segment(
        index,
        registry,
        file_id,
        enclosing_callable,
        call_span,
        base_seg,
        0,
        depth,
    ) {
        return call_segment_value(
            index,
            registry,
            (file_id, enclosing_callable, call_span),
            (base_seg, segment, call_ret),
            depth,
        );
    }

    // Local/parameter bindings shadow package imports of the same name (e.g. `digest` param vs
    // `pkg/digest`), but never a `::` path root (`digest::new()`). Look up once and reuse the
    // result if we fall through to the global-binding check below.
    let mut cached_binding = if base_seg == segment {
        hints.binding
    } else {
        LookupHint::Unknown
    };
    if !is_path
        && let Some(binding) = cached_binding.get_or_compute(|| {
            find_binding_in_scope(index, file_id, enclosing_callable, call_span, base_seg)
        })
        && binding.enclosing_callable.is_some()
    {
        // `LL[i]` after `LL = line.leaves` indexes the field: `line.leaves[i]`.
        if let Some(suffix) = segment.get(base_seg.len()..)
            && suffix.starts_with('[')
        {
            if let BindingSource::FieldAccess { expr } = &binding.source
                && !expr.contains(['(', '['])
            {
                return resolve_expr_type(
                    index,
                    registry,
                    binding.file_id,
                    binding.enclosing_callable,
                    binding.span,
                    &format!("{expr}{suffix}"),
                    depth.saturating_add(1),
                );
            }
            if let BindingSource::ExplicitType { type_name } = &binding.source
                && let Some((ty_file, ty)) =
                    indexed_type_text(index, binding.file_id, type_name.clone(), suffix)
            {
                return classify_type_expr(index, registry, ty_file, &ty);
            }
            // `ps[0]` after `ps = o.getPets()` indexes what the call returns: `o.getPets()[0]`,
            // whose declared return type keeps its type arguments.
            if let BindingSource::CallReturn {
                expr,
                return_index: 0,
            }
            | BindingSource::FieldAccess { expr } = &binding.source
                && expr.ends_with(')')
            {
                let element = resolve_expr_type(
                    index,
                    registry,
                    binding.file_id,
                    binding.enclosing_callable,
                    binding.span,
                    &format!("{expr}{suffix}"),
                    depth.saturating_add(1),
                );
                if element != ResolvedType::Unknown {
                    return element;
                }
            }
            let base_ty = resolve_binding_cached(
                index,
                registry,
                binding.file_id,
                binding.enclosing_callable,
                binding.span,
                binding,
                depth.saturating_add(1),
            );
            if let ResolvedType::Internal(internal) = &base_ty
                && let Some((ret_file, ret_ty)) =
                    method_return(index, (&internal.name, &internal.ids), "subscript", None, 0)
                        .or_else(|| {
                            method_return(
                                index,
                                (&internal.name, &internal.ids),
                                "operator[]",
                                None,
                                0,
                            )
                        })
            {
                let owner_params = if internal.type_args.is_empty() {
                    Vec::new()
                } else {
                    owner_type_params(index, &internal.name, &internal.ids)
                };
                return instantiate(
                    index,
                    registry,
                    ret_file,
                    &ret_ty,
                    (&owner_params, &internal.type_args),
                );
            }
            // `groups[k]` on `groups = defaultdict(list)`: an element, never the container.
            if index_groups(suffix).is_some_and(|elements| elements > 0)
                && index_reads_declared_element(index, registry, file_id)
            {
                return indexed_binding_value(index, registry, binding, (suffix, &base_ty), depth);
            }
            // `nodes[i]` on `nodes = el.querySelectorAll(..)`: an element, never the list.
            if let Some(element) = library_element(index, registry, file_id, (suffix, &base_ty)) {
                return element;
            }
            return base_ty;
        }
        let resolved = resolve_binding_cached(
            index,
            registry,
            binding.file_id,
            binding.enclosing_callable,
            binding.span,
            binding,
            depth.saturating_add(1),
        );
        return with_arm_alternatives((index, registry), call_span, binding, resolved, depth);
    }

    if !is_path
        && depth < 4
        && let Some(resolved) = resolve_tuple_payload_binding(
            index,
            registry,
            (file_id, enclosing_callable, call_span),
            base_seg,
            depth,
        )
    {
        return resolved;
    }

    // `io.source()` in Rust is a value named `io` (a pattern binding the adapter did not
    // record), never the external `std::io` module, which only a `::` path reaches; an
    // imported function called bare (`service_fn(hello)`) or a workspace item (`FLAGS.iter()`
    // on an imported static) is still the import.
    // The adapter's alias for a written path (`std__net__TcpListener` for
    // `std::net::TcpListener::bind()` in a chain) is that path, not a value.
    let value_root = !is_path
        && marks_path_qualifiers(index, file_id)
        && !contains_double_colon(segment)
        && !base_seg.contains("__")
        && !segment
            .get(base_seg.len()..)
            .is_some_and(|rest| rest.starts_with('('));
    if let Some(imp) = hints.import.resolve_if(base_seg == segment, || {
        match_file_import(index, registry, file_id, base_seg)
    }) && !(value_root
        && imports_item_as(index, file_id, base_seg)
        && matches!(
            imp,
            ResolvedType::External {
                is_stdlib: _,
                origin: _,
                member: _
            }
        ))
    {
        if !segment.ends_with(')')
            && let ResolvedType::External {
                is_stdlib: true,
                origin,
                member: Some(mem),
            } = &imp
            && !mem.contains('.')
        {
            let module = ResolvedType::External {
                is_stdlib: true,
                origin: origin.clone(),
                member: None,
            };
            if external_member_return(index, registry, file_id, &module, (mem.as_str(), 0))
                == Some(ResolvedType::Builtin)
            {
                return ResolvedType::Builtin;
            }
        }
        return imp;
    }

    if let Some(binding) = cached_binding.get_or_compute(|| {
        find_binding_in_scope(index, file_id, enclosing_callable, call_span, base_seg)
    }) {
        let resolved = resolve_binding_cached(
            index,
            registry,
            binding.file_id,
            binding.enclosing_callable,
            call_span,
            binding,
            depth.saturating_add(1),
        );
        // `TABLE[k]` on a module-level `TABLE: dict[str, T]`: an element of it.
        if let Some(suffix) = segment.get(base_seg.len()..)
            && index_groups(suffix).is_some_and(|elements| elements > 0)
            && index_reads_declared_element(index, registry, file_id)
        {
            return indexed_binding_value(index, registry, binding, (suffix, &resolved), depth);
        }
        return resolved;
    }

    // A name the file neither binds nor imports that a workspace file defines on the
    // runtime's global object (`window.Model = ..`): that global.
    if !is_path
        && base_seg == segment
        && let Some(global) = globals::workspace_global(index, registry, file_id, base_seg, depth)
    {
        return global;
    }

    let file = index.files.get(file_id.idx());
    let adapter = file.and_then(|indexed| registry.by_id(indexed.language_id));
    if !value_root
        && let Some(indexed) = file
        && let Some(lang) = adapter
        && lang.is_stdlib_qualifier(base_seg)
        && (!matches!(indexed.language_id, "swift" | "rust")
            || !matches!(index.lookup_type(file_id, base_seg), TypeLookup::Found(_)))
    {
        return ResolvedType::External {
            is_stdlib: true,
            origin: base_seg.to_owned(),
            member: None,
        };
    }
    // A builtin class named as a receiver (Python `object.__setattr__(self, ..)`,
    // `Exception.__init__(self, msg)`): its methods are the language's own.
    if !value_root
        && adapter.is_some_and(|lang| lang.is_builtin_type(base_seg))
        && !matches!(
            index.lookup_type(file_id, base_seg),
            TypeLookup::Found(_) | TypeLookup::External { import_path: _ }
        )
    {
        return ResolvedType::Builtin;
    }

    let mut resolved = classify_type_expr(index, registry, file_id, base_seg);
    if resolved == ResolvedType::Unknown
        && !value_root
        && let Some(scoped) = nested_in_owner(index, enclosing_callable, base_seg)
    {
        resolved = classify_type_expr(index, registry, file_id, &scoped);
    }
    if value_root
        && imports_item_as(index, file_id, base_seg)
        && matches!(
            resolved,
            ResolvedType::External {
                is_stdlib: _,
                origin: _,
                member: _
            }
        )
    {
        return ResolvedType::Unknown;
    }
    if resolved == ResolvedType::Unknown
        && !is_path
        && !segment.ends_with(')')
        && let Some(cid) = enclosing_callable
        && adapter.is_some_and(Adapter::implicit_self_bare_calls)
        && let Some(callable) = index.callables.get(cid.idx())
        && let Some(owner) = callable.owner_type.as_deref()
        && let Some(self_ty) =
            with_caller_owner(index, cid, owner, callable.file_id, |norm, ids| {
                (!ids.is_empty())
                    .then(|| ResolvedType::internal(norm.to_owned(), Vec::new(), ids.to_vec()))
            })
    {
        let field_ty = advance_step(
            index,
            registry,
            file_id,
            &self_ty,
            (segment, None),
            depth.saturating_add(1),
        );
        if field_ty != ResolvedType::Unknown {
            return field_ty;
        }
    }
    resolved
}

/// Advances one `.field` or `.Method()` step on an already-resolved receiver type.
#[expect(
    clippy::cognitive_complexity,
    clippy::too_many_lines,
    reason = "one arm per receiver kind, each with its call, field and index steps"
)]
fn advance_step(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    current: &ResolvedType,
    (step, arity): (&str, Option<u32>),
    depth: u8,
) -> ResolvedType {
    let is_call = step.ends_with(')');
    let name = trim_fast(step.split(['(', '[', '<']).next().unwrap_or(step));
    // `Levels[l]`: an index into a field, whose element type the field's declared type says.
    let indexed = !is_call && step.ends_with(']');
    let substituted =
        |decl_file: FileId, declared: &str, params: &[String], args: &[(FileId, String)]| {
            let text = substitute_type_params(declared, decl_file, params, args);
            classify_substituted(index, registry, decl_file, text)
        };

    match current {
        ResolvedType::Package(dir) => {
            if !is_call {
                // Package-level global variable access (`auth_configuration.DefaultAuthorizerFactory`).
                if let Some(binding) = scope_global_binding(index, dir, name) {
                    return resolve_binding_cached(
                        index,
                        registry,
                        binding.file_id,
                        None,
                        binding.scope_span,
                        binding,
                        1,
                    );
                }
            }
            for cid in index.scope_callables_named(dir, name) {
                if let Some(callable) = index.callables.get(cid.idx())
                    && callable.owner_type.is_none()
                    && let Some(ret) = callable.return_types.first()
                {
                    let call_type_args = written_type_args(file_id, step);
                    return substituted(
                        callable.file_id,
                        ret,
                        &callable.type_params,
                        &call_type_args,
                    );
                }
            }
            if is_call
                && depth < 8
                && let Some(binding) = scope_global_binding(index, dir, name)
                && !binding.name.starts_with('{')
                && let Some(ret) =
                    global_binding_call_return(index, registry, binding, (step, name), 0, depth)
            {
                return ret;
            }
            // Package type (`base.Kind(x)` conversion or `mod.Type` namespace/static receiver).
            let ids = scope_types_named(index, dir, name);
            if !ids.is_empty() {
                return ResolvedType::internal(name.to_owned(), Vec::new(), ids);
            }
            let reexported = index.dir_reexported_types(file_id, dir, name);
            if !reexported.is_empty() {
                return ResolvedType::internal(name.to_owned(), Vec::new(), reexported);
            }
            ResolvedType::Unknown
        }
        ResolvedType::Internal(inner) => {
            let owner = inner.name.as_str();
            let owner_type_args = &inner.type_args;
            let ids = &inner.ids;
            // A link on a generated type (`u.GetAddr().GetCity()` on a proto message) has the
            // type the generator gives it, as the same call bound to a local would.
            if index.is_generated_reference(file_id, ids) {
                if !is_call
                    && let Some(read) =
                        generated_member_read(index, registry, file_id, (owner, ids), name)
                {
                    return read;
                }
                if is_call
                    && let Some(rpc_method) = inner.generated_member.as_deref()
                    && let Some(ret) = generated_multicallable_return(
                        index, registry, file_id, ids, rpc_method, name, 0,
                    )
                {
                    return ret;
                }
                return generated_member_return(index, registry, file_id, (owner, ids), name, 0)
                    .unwrap_or(ResolvedType::Unknown);
            }
            let owner_type_params = if owner_type_args.is_empty() {
                Vec::new()
            } else {
                owner_type_params(index, owner, ids)
            };
            if is_call && returns_enum_itself(index, registry, file_id, (owner, ids), name) {
                return current.clone();
            }
            if is_call
                && let Some(provided) =
                    provided_member_return(index, registry, file_id, (owner, ids), name)
            {
                return provided;
            }
            if is_call {
                if let Some((ret_file, ret)) = method_return_with_args(
                    index,
                    (owner, ids),
                    name,
                    arity,
                    0,
                    !written_type_args(file_id, step).is_empty(),
                )
                .or_else(|| {
                    in_scope_rust_trait_method_return(
                        index,
                        file_id,
                        name,
                        arity,
                        0,
                        !written_type_args(file_id, step).is_empty(),
                    )
                }) {
                    let call_type_args = written_type_args(file_id, step);
                    if clean_type_path(&ret) == "Self" {
                        return ResolvedType::Internal(Box::new(InternalType {
                            name: owner.to_owned(),
                            ids: ids.clone(),
                            type_args: owner_type_args.clone(),
                            wrappers: Vec::new(),
                            generated_member: None,
                        }));
                    }
                    let promoted = promoted_type_context(
                        index,
                        ids,
                        (&owner_type_params, owner_type_args),
                        PromotedMember::Method(name),
                        0,
                    );
                    let method_params = method_type_params(index, ids, name, arity);
                    let needs_self = ret.contains("Self");
                    if call_type_args.is_empty() && method_params.is_empty() && !needs_self {
                        return match promoted {
                            Some((params, args)) => substituted(ret_file, &ret, &params, &args),
                            None => {
                                substituted(ret_file, &ret, &owner_type_params, owner_type_args)
                            }
                        };
                    }
                    let (mut params, mut args) =
                        promoted.unwrap_or_else(|| (owner_type_params, owner_type_args.clone()));
                    if needs_self
                        && !params.iter().any(|param| param == "Self")
                        && let Some(owner_decl) =
                            ids.first().and_then(|id| index.types.get(id.idx()))
                    {
                        params.push("Self".to_owned());
                        args.push((owner_decl.file_id, owner_decl.name.clone()));
                    }
                    if !method_params.is_empty() {
                        if call_type_args.is_empty() {
                            // Append bounded method params at the end after owner params so
                            // missing call-site type args fall back to their declared bounds.
                            params.extend(method_params);
                        } else {
                            // Align call-site type args with method params by padding any
                            // unbound owner params before appending.
                            while args.len() < params.len() {
                                args.push((ret_file, String::new()));
                            }
                            params.extend(method_params);
                            args.extend(call_type_args);
                        }
                    }
                    return substituted(ret_file, &ret, &params, &args);
                }
                // Invoking a function-typed field (`s.factory()` with `factory func() *T`).
                if let Some((ret_file, ret, owned)) =
                    field_func_return(index, (owner, ids), name, file_id, 0)
                {
                    return if owned {
                        substituted(ret_file, &ret, &owner_type_params, owner_type_args)
                    } else {
                        substituted(ret_file, &ret, &[], &[])
                    };
                }
                // Generic deref / type-parameter supertype (`Wrap<Inner>.foo()` where
                // `Wrap<T>` embeds `T` or `Outer<T>`).
                if depth < 4 && !owner_type_args.is_empty() {
                    for base in substituted_embedded_bases(index, registry, ids, owner_type_args) {
                        let resolved = advance_step(
                            index,
                            registry,
                            file_id,
                            &ResolvedType::Internal(Box::new(base)),
                            (step, arity),
                            depth.saturating_add(1),
                        );
                        if resolved != ResolvedType::Unknown {
                            return resolved;
                        }
                    }
                }
                // A method promoted from an embedded external type (Go `struct {
                // http.ResponseWriter }`, `w.Header()`): its result is that type's, named by
                // the call ([`external_member`]), as for a value of the embedded type.
                let adapter = index
                    .files
                    .get(file_id.idx())
                    .and_then(|file| registry.by_id(file.language_id));
                if let MethodLookup::ExternalEmbed {
                    import_path,
                    type_name,
                } = adapter.map_or_else(
                    || index.find_type_methods(ids, name, 0),
                    |lang| {
                        index.find_type_methods_matching(ids, name, 0, &|base, method| {
                            lang.external_base_member(base, method)
                        })
                    },
                ) {
                    let is_stdlib = adapter.is_some_and(|lang| lang.is_stdlib_import(&import_path));
                    let cleaned = clean_type_path(&type_name);
                    let short = cleaned.rsplit('.').next().unwrap_or(&cleaned).to_owned();
                    let embedded = ResolvedType::External {
                        is_stdlib,
                        origin: import_path,
                        member: Some(short),
                    };
                    // A promoted library method whose result the adapter knows (Go
                    // `w.Header()` through an embedded `http.ResponseWriter`).
                    if is_call
                        && let Some(known) =
                            external_member_return(index, registry, file_id, &embedded, (name, 0))
                    {
                        return known;
                    }
                    return ResolvedType::Unknown;
                }
                // Rust fallible extension-trait combinator (`expr.context("...")?`,
                // `expr.into_anyhow_result()?`, `expr.duped_err()?`): a method of a
                // `Result`/`Option`-only extension trait returning its generic `T` preserves
                // the receiver's unwrapped value type.
                if file_language(index, file_id) == Some("rust")
                    && (is_fallible_identity_ext_method(index, name, arity)
                        || matches!(name, "as_ref" | "as_mut"))
                {
                    return current.clone();
                }
                return ResolvedType::Unknown;
            }
            // `version()[0]`: an index into what a method returns.
            if indexed
                && let Some(rest) = step.get(name.len()..)
                && trim_start_fast(rest).starts_with('(')
            {
                let element = trailing_index_after_call(trim_start_fast(rest)).and_then(|suffix| {
                    let (ret_file, ret) = method_return(index, (owner, ids), name, arity, 0)?;
                    let (ty_file, ty) = indexed_type_text(index, ret_file, ret, suffix)?;
                    Some((ty_file == ret_file, ty_file, ty))
                });
                // A named type's definition never names the owner's type parameters.
                return element.map_or(ResolvedType::Unknown, |(own, ty_file, ty)| {
                    if own {
                        substituted(ty_file, &ty, &owner_type_params, owner_type_args)
                    } else {
                        substituted(ty_file, &ty, &[], &[])
                    }
                });
            }
            if let Some((field_file, field_ty)) = owner_field(index, owner, ids, name, file_id) {
                let read = if indexed {
                    let suffix = step.get(name.len()..).unwrap_or_default();
                    let element = indexed_type_text(index, field_file, field_ty.clone(), suffix);
                    // `self.box[0]` on a field whose class declares `__getitem__`.
                    if element.is_none()
                        && index_groups(suffix) == Some(1)
                        && index_reads_declared_element(index, registry, file_id)
                    {
                        let whole =
                            substituted(field_file, &field_ty, &owner_type_params, owner_type_args);
                        return subscripted_value(index, registry, file_id, &whole);
                    }
                    element
                } else {
                    Some((field_file, field_ty))
                };
                // A field declared as a bare type parameter whose declared type is erased to
                // its bound (Java `T current` under `T extends Entity`) records the parameter
                // as `<name>#param`: with type arguments bound to it (`Repo extends
                // Base<User>`, a `Base<Order>` receiver) the field holds the argument.
                let param_ty = (!indexed)
                    .then(|| owner_field(index, owner, ids, &format!("{name}#param"), file_id))
                    .flatten();
                // A named type's definition never names the owner's type parameters.
                let resolved = read.map_or(ResolvedType::Unknown, |(ty_file, ty)| {
                    if ty_file == field_file {
                        let (params, args) = promoted_type_context(
                            index,
                            ids,
                            (&owner_type_params, owner_type_args),
                            PromotedMember::Field(name),
                            0,
                        )
                        .unwrap_or_else(|| (owner_type_params.clone(), owner_type_args.to_owned()));
                        let bound = param_ty
                            .as_ref()
                            .filter(|_| !args.is_empty())
                            .map(|(param_file, param)| {
                                substituted(*param_file, param, &params, &args)
                            })
                            .filter(|found| matches!(found, ResolvedType::Internal(_)));
                        bound.unwrap_or_else(|| substituted(ty_file, &ty, &params, &args))
                    } else {
                        substituted(ty_file, &ty, &[], &[])
                    }
                });
                // When a field is a deref wrapper around a collection (e.g.
                // `fields: Wrapper<SmallVec<[T; 4]>>` or `guard: Guard<Vec<T>>`),
                // `field#elem` yields the collection itself while `field#elem#elem` holds the
                // iterated element `T`.
                if !indexed
                    && name.ends_with("#elem")
                    && let ResolvedType::External {
                        origin,
                        is_stdlib: _,
                        member: _,
                    } = &resolved
                    && matches!(
                        origin.rsplit(['.', ':']).next().unwrap_or(origin.as_str()),
                        "Vec"
                            | "vec"
                            | "SmallVec"
                            | "smallvec"
                            | "TinyVec"
                            | "tinyvec"
                            | "ArrayVec"
                            | "arrayvec"
                            | "VecDeque"
                            | "LinkedList"
                            | "HashSet"
                            | "BTreeSet"
                            | "slice"
                    )
                    // A collection of collections (`Vec<Vec<T>>`) yields the inner collection.
                    && !owner_field(index, owner, ids, name.trim_end_matches("#elem"), file_id)
                        .is_some_and(|(_, outer)| {
                            let base = outer.split('<').next().unwrap_or(outer.as_str());
                            matches!(
                                base.strip_suffix("#ext")
                                    .unwrap_or(base)
                                    .rsplit(['.', ':'])
                                    .next()
                                    .unwrap_or(base),
                                "Vec"
                                    | "VecDeque"
                                    | "slice"
                                    | "HashMap"
                                    | "BTreeMap"
                                    | "HashSet"
                                    | "BTreeSet"
                                    | "FxHashMap"
                                    | "FxHashSet"
                                    | "IndexMap"
                                    | "IndexSet"
                            )
                        })
                    && let Some((inner_file, inner_ty)) =
                        owner_field(index, owner, ids, &format!("{name}#elem"), file_id)
                {
                    let inner_resolved = if inner_file == field_file {
                        substituted(inner_file, &inner_ty, &owner_type_params, owner_type_args)
                    } else {
                        substituted(inner_file, &inner_ty, &[], &[])
                    };
                    if inner_resolved != ResolvedType::Unknown {
                        return inner_resolved;
                    }
                }
                return resolved;
            }
            // `self.groups[k]` on a field typed by its value: an element of it, where only
            // a declaration types an index.
            let element_suffix =
                indexed
                    .then(|| step.get(name.len()..))
                    .flatten()
                    .filter(|suffix| {
                        index_groups(suffix).is_some_and(|elements| elements > 0)
                            && index_reads_declared_element(index, registry, file_id)
                    });
            let field_val = field_value_type(index, registry, ids, (name, element_suffix), depth);
            if field_val != ResolvedType::Unknown {
                return field_val;
            }
            // Nested type on an owner type (`httpz.Request.State`, `Outer.Inner`).
            if !indexed {
                let nested_ids = nested_member_type_ids(index, ids, name);
                if !nested_ids.is_empty() {
                    return ResolvedType::internal(
                        format!("{owner}.{name}"),
                        Vec::new(),
                        nested_ids,
                    );
                }
            }
            // Generic deref / type-parameter supertype (`wrap.field` where `Wrap<T>` embeds `T`).
            if depth < 4 && !owner_type_args.is_empty() {
                for base in substituted_embedded_bases(index, registry, ids, owner_type_args) {
                    let resolved = advance_step(
                        index,
                        registry,
                        file_id,
                        &ResolvedType::Internal(Box::new(base)),
                        (step, arity),
                        depth.saturating_add(1),
                    );
                    if resolved != ResolvedType::Unknown {
                        return resolved;
                    }
                }
            }
            ResolvedType::Unknown
        }
        // A method of an external type returns a type the workspace never declares, so the
        // chain stops being typed here rather than staying on the receiver's type.
        // A workspace extension trait in scope may give it its return type
        // (`impl SliceExt for [T]` then `v.par_chunks_mut()`).
        ResolvedType::External {
            is_stdlib: _,
            origin,
            member,
        } if step.contains('(') => {
            if member.is_none()
                && !index.generated_types.is_empty()
                && let Some(file) = index.files.get(file_id.idx())
            {
                let alias = file
                    .imports
                    .iter()
                    .find(|import| import.path == *origin)
                    .map_or_else(
                        || origin.rsplit(['/', ':', '.']).next().unwrap_or(origin),
                        |import| {
                            import
                                .alias
                                .as_deref()
                                .or(import.symbol.as_deref())
                                .unwrap_or_else(|| {
                                    import
                                        .path
                                        .rsplit(['/', ':', '.'])
                                        .next()
                                        .unwrap_or(&import.path)
                                })
                        },
                    );
                if let Some(generated) =
                    generated_function_return(index, registry, file_id, &format!("{alias}.{name}"))
                {
                    return generated;
                }
            }
            if let Some(known) =
                external_member_return(index, registry, file_id, current, (name, 0))
            {
                // An array the library returns (Java `s.split(",")` is a `String[]`): an
                // index reads its element (`s.split(",")[0]`), and the array itself has no
                // methods the table knows.
                if let ResolvedType::External {
                    is_stdlib,
                    origin: known_origin,
                    member: None,
                } = &known
                    && let Some(element) = known_origin.strip_suffix("[]")
                {
                    return if step.ends_with(']') && !element.ends_with("[]") {
                        ResolvedType::External {
                            is_stdlib: *is_stdlib,
                            origin: element.to_owned(),
                            member: None,
                        }
                    } else {
                        ResolvedType::Unknown
                    };
                }
                // `el.querySelectorAll(..)[0]`: an element of the collection returned.
                if let Some(open) = step.rfind(')')
                    && let Some(suffix) = step.get(open.saturating_add(1)..)
                    && let Some(element) =
                        library_element(index, registry, file_id, (suffix, &known))
                {
                    return element;
                }
                return known;
            }
            in_scope_rust_trait_method_return(
                index,
                file_id,
                name,
                arity,
                0,
                !written_type_args(file_id, step).is_empty(),
            )
            .filter(|(_, ret)| clean_type_path(ret) != "Self")
            .map_or(ResolvedType::Unknown, |(ret_file, ret)| {
                classify_type_expr(index, registry, ret_file, &ret)
            })
        }
        // A step through a union may reach any member's field or method: the value is one of
        // what the members' steps give, and an untyped member's step is untyped.
        ResolvedType::Union(members) => members
            .iter()
            .map(|member| match member {
                ResolvedType::Internal(_) => {
                    advance_step(index, registry, file_id, member, (step, arity), depth)
                }
                ResolvedType::Package(_)
                | ResolvedType::External {
                    is_stdlib: _,
                    origin: _,
                    member: _,
                }
                | ResolvedType::Builtin
                | ResolvedType::InterfaceLiteral(_)
                | ResolvedType::Union(_)
                | ResolvedType::Unknown => ResolvedType::Unknown,
            })
            .reduce(either_type)
            .unwrap_or(ResolvedType::Unknown),
        // A field of an external value: typed by the adapter (Go `r.URL`), else a module's
        // member named by its path (`os.path`, [`external_step`]).
        ResolvedType::External {
            is_stdlib: _,
            origin: _,
            member: _,
        } => external_step(index, registry, file_id, current, step),
        ResolvedType::Builtin | ResolvedType::InterfaceLiteral(_) | ResolvedType::Unknown => {
            current.clone()
        }
    }
}

/// The external value reached from `current` (an external value) through its field or method
/// `step` (`os` then `path`, `rw` of type `http.ResponseWriter` then `Header()`): the same
/// origin, with `step`'s name appended to its member path, which names the boundary of a call
/// on it (`ext::os.path.join`, `ext::net/http.ResponseWriter.Header.Get`) rather than
/// collapsing it into the origin's own function (`ext::net/http.Get`). A step the chain
/// splitter marks (`items#elem`) or that is no plain name leaves `current` as it is.
pub(crate) fn external_member(current: &ResolvedType, step: &str) -> ResolvedType {
    let ResolvedType::External {
        is_stdlib,
        origin,
        member,
    } = current
    else {
        return current.clone();
    };
    let name =
        trim_fast(step.split(['(', '[', '<']).next().unwrap_or(step)).trim_end_matches(['?', '!']);
    if name.is_empty()
        || !name
            .chars()
            .all(|ch| ch.is_alphanumeric() || matches!(ch, '_' | '$'))
    {
        return current.clone();
    }
    ResolvedType::External {
        is_stdlib: *is_stdlib,
        origin: origin.clone(),
        member: Some(
            member
                .as_deref()
                .map_or_else(|| name.to_owned(), |path| format!("{path}.{name}")),
        ),
    }
}

/// The member name under which an adapter's [`Adapter::external_member_return`] table lists
/// what one index read (`nodes[i]`) of a library collection gives: `("NodeList",
/// "__getitem__", "Element")`; an empty type for a collection whose elements it cannot name
/// (`Array`).
const INDEX_READ_MEMBER: &str = "__getitem__";

/// What the index groups `suffix` read from the library value `value`, when the file's
/// adapter lists the element of its collection type ([`INDEX_READ_MEMBER`]): that element,
/// or [`ResolvedType::Unknown`] for a listed collection whose elements are untyped. `None`
/// when `value` is no library value, nothing is indexed, or the adapter lists nothing, so
/// the caller keeps its own answer.
fn library_element(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    (suffix, value): (&str, &ResolvedType),
) -> Option<ResolvedType> {
    if !matches!(
        value,
        ResolvedType::External {
            is_stdlib: _,
            origin: _,
            member: _,
        }
    ) {
        return None;
    }
    let reads = index_groups(suffix).filter(|&elements| elements > 0)?;
    let mut current = value.clone();
    for nth in 0..reads {
        let element = match external_member_return(
            index,
            registry,
            file_id,
            &current,
            (INDEX_READ_MEMBER, 0),
        ) {
            Some(ResolvedType::External {
                is_stdlib: _,
                origin,
                member: _,
            }) if origin.is_empty() => ResolvedType::Unknown,
            Some(element) => element,
            None if nth == 0 => return None,
            None => ResolvedType::Unknown,
        };
        if element == ResolvedType::Unknown {
            return Some(element);
        }
        current = element;
    }
    Some(current)
}

/// The return slot `slot` of a call of `method` on the external value `current`, when the
/// file's adapter knows it ([`Adapter::external_member_return`]): `current` itself for
/// `"Self"`, else the named library type. The owner asked about is `current`'s type (its
/// single-segment member, or the origin when it names the type) or, for a module, its path; a
/// value reached through an unknown member path (`Header.Get`) has none.
fn external_member_return(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    current: &ResolvedType,
    (method, slot): (&str, usize),
) -> Option<ResolvedType> {
    let ResolvedType::External {
        is_stdlib,
        origin,
        member,
    } = current
    else {
        return None;
    };
    let adapter = index
        .files
        .get(file_id.idx())
        .and_then(|file| registry.by_id(file.language_id))?;
    // Go names a type by its package path (`net/http.Request`), as an earlier answer spells
    // it: two packages often declare a type of one name (`text/template` and
    // `html/template`, `log` and `log/slog`), whose members differ.
    let qualified;
    let owner = match member.as_deref() {
        Some(path) if path.contains('.') => return None,
        Some(ty) if adapter.id() == "go" => {
            qualified = format!("{origin}.{ty}");
            qualified.as_str()
        }
        Some(ty) => ty,
        None => origin.as_str(),
    };
    let ret = adapter.external_member_return(*is_stdlib, owner, method, slot)?;
    if ret == "Self" {
        return Some(current.clone());
    }
    if ret == BUILTIN_RETURN {
        return Some(ResolvedType::Builtin);
    }
    Some(ResolvedType::External {
        is_stdlib: true,
        origin: ret.to_owned(),
        member: None,
    })
}

/// The value of the member `step` (written after `before` in its chain) of a library value
/// of the type `origin`, as the file's adapter types it from the value's declared type text
/// `declared` and the link's own argument types ([`Adapter::library_member_type`]), with the
/// type text of that value and the file whose names it is written in. `None` when the
/// adapter does not know, and for an array (which has no such members). An indexed call
/// (`toArray()[0]`) is an element of the array the call returns.
fn library_member(
    (index, registry): (&Workspace, &Registry),
    (file_id, call_span): (FileId, Span),
    (origin, declared): (&str, Option<&(FileId, String)>),
    (before, step): (&str, &str),
) -> Option<(ResolvedType, (FileId, String))> {
    let adapter = index
        .files
        .get(file_id.idx())
        .and_then(|file| registry.by_id(file.language_id))?;
    let indexed = step
        .strip_suffix(']')
        .and_then(|open| open.rfind('['))
        .and_then(|at| step.get(..at))
        .map(trim_end_fast)
        .filter(|call| call.ends_with(')'));
    if indexed.is_none() && step.ends_with(']') {
        return None;
    }
    let (text_file, member) = library_member_text(
        (index, registry),
        (file_id, call_span),
        (origin, declared),
        (before, indexed.unwrap_or(step)),
    )?;
    let text = if indexed.is_some() {
        member.strip_suffix("[]")?.to_owned()
    } else {
        member
    };
    if text.ends_with(']') {
        return None;
    }
    // A type the library data names by its own path (`java.util.stream.Stream<..>`) is
    // that library type, which no file need import; any other is written in `text_file`.
    let head = trim_fast(text.split(['<', '[']).next().unwrap_or(&text));
    let value = if adapter.is_stdlib_import(head) {
        ResolvedType::External {
            is_stdlib: true,
            origin: head.to_owned(),
            member: None,
        }
    } else {
        classify_type_expr(index, registry, text_file, &text)
    };
    (value != ResolvedType::Unknown).then_some((value, (text_file, text)))
}

/// The type text of the member `step` of a library value, as [`library_member`] asks the
/// adapter for it: an array's included (`java.lang.reflect.Field[]`).
fn library_member_text(
    (index, registry): (&Workspace, &Registry),
    (file_id, call_span): (FileId, Span),
    (origin, declared): (&str, Option<&(FileId, String)>),
    (before, step): (&str, &str),
) -> Option<(FileId, String)> {
    if step.ends_with(']') {
        return None;
    }
    let adapter = index
        .files
        .get(file_id.idx())
        .and_then(|file| registry.by_id(file.language_id))?;
    // Only a library type the adapter has data on.
    if adapter.library_subtype(origin, origin) != Some(true) {
        return None;
    }
    let name = trim_fast(step.split(['(', '<']).next()?);
    // The link's own call site, when every call of that link in the span agrees on its
    // arguments: one entry per argument, typed where the call site records types, an
    // argument written as a chain typed here, and a lambda with what it returns.
    let link = step
        .contains('(')
        .then(|| infer::chain_link_call(index, (file_id, call_span), (before, name)))
        .flatten();
    let owned_args: Option<Vec<Option<String>>> =
        link.and_then(|call| infer::call_arg_texts(index, registry, call, infer::ArgTexts::Full));
    let args: Option<Vec<Option<&str>>> = owned_args
        .as_ref()
        .map(|types| types.iter().map(Option::as_deref).collect());
    let (text_file, receiver) =
        declared.map_or((file_id, origin), |(file, text)| (*file, text.as_str()));
    let text = adapter.library_member_type(origin, receiver, step, args.as_deref())?;
    Some((text_file, text))
}

/// Whether the walk of the chain `trimmed` goes on from the library value `current` (declared
/// as `declared`) through its member `next`, written after `cursor`: the adapter types that
/// member ([`library_member`]), where the walk otherwise stops at a library value.
fn types_next_member(
    (index, registry): (&Workspace, &Registry),
    scope: (FileId, Span),
    (current, declared): (&ResolvedType, Option<&(FileId, String)>),
    (trimmed, cursor): (&str, usize),
    next: Option<&&str>,
) -> bool {
    let (
        ResolvedType::External {
            is_stdlib: true,
            origin,
            member: None,
        },
        Some(step),
    ) = (current, next)
    else {
        return false;
    };
    let step_at = trimmed
        .get(cursor..)
        .and_then(|rest| rest.find(*step))
        .map_or(cursor, |at| cursor.saturating_add(at));
    let before = trimmed.get(..step_at).unwrap_or_default();
    library_member((index, registry), scope, (origin, declared), (before, step)).is_some()
}

/// One step of a chain on the library value `current`, typed by [`library_member`] from the
/// value's declared type text `declared`: read first, for the chain's `root`, from the
/// root's declaration, and replaced by the member's own on success.
fn library_value_member(
    (index, registry): (&Workspace, &Registry),
    scope: (FileId, Option<CallableId>, Span),
    (current, declared): (&ResolvedType, &mut Option<(FileId, String)>),
    root: Option<&str>,
    (before, step): (&str, &str),
    depth: u8,
) -> Option<ResolvedType> {
    let ResolvedType::External {
        is_stdlib: true,
        origin,
        member: None,
    } = current
    else {
        return None;
    };
    if let Some(first) = root {
        let next_depth = depth.saturating_add(1);
        *declared = declared_type_text(index, registry, scope, first, next_depth)
            .or_else(|| returned_type_text(index, registry, scope, (first, 0), next_depth));
    }
    let (file_id, _, call_span) = scope;
    let (value, text) = library_member(
        (index, registry),
        (file_id, call_span),
        (origin, declared.as_ref()),
        (before, step),
    )?;
    *declared = Some(text);
    Some(value)
}

/// What a chain step gave (`advanced`), with the declared type text that describes it when
/// it is a library value: for a member of the workspace value `current`, what the member is
/// declared as; for one `current`'s type has only through a library supertype, which the
/// walk leaves untyped, what the supertype gives ([`inherited_library_member`]).
fn member_of_workspace_value(
    (index, registry): (&Workspace, &Registry),
    (file_id, call_span): (FileId, Span),
    (current, advanced): (&ResolvedType, ResolvedType),
    (before, step, arity): (&str, &str, Option<u32>),
    has_next: bool,
) -> (ResolvedType, Option<(FileId, String)>) {
    let ResolvedType::Internal(inner) = current else {
        return (advanced, None);
    };
    if advanced == ResolvedType::Unknown {
        return inherited_library_member(
            (index, registry),
            (file_id, call_span),
            inner,
            (before, step),
        )
        .map_or((advanced, None), |(value, text)| (value, Some(text)));
    }
    let library = matches!(
        advanced,
        ResolvedType::External {
            is_stdlib: true,
            origin: _,
            member: None
        }
    );
    let declared = (has_next && library)
        .then(|| internal_member_text(index, inner, (step, arity)))
        .flatten();
    (advanced, declared)
}

/// [`library_member`] for a member a workspace type has only through a library supertype
/// (`e.getMessage()` on a class extending `java.lang.RuntimeException`), typed from the
/// supertype as its clause writes it (`extends ArrayList<String>`).
fn inherited_library_member(
    (index, registry): (&Workspace, &Registry),
    (file_id, call_span): (FileId, Span),
    inner: &InternalType,
    (before, step): (&str, &str),
) -> Option<(ResolvedType, (FileId, String))> {
    let name = trim_fast(step.split(['(', '<', '[']).next()?);
    let declared_here = if step.contains('(') {
        !matches!(
            index.find_type_methods(&inner.ids, name, 0),
            MethodLookup::NotFound
        )
    } else {
        index.find_type_field(&inner.ids, name, 0).is_some()
    };
    if declared_here {
        return None;
    }
    let env: Vec<(String, String)> = owner_type_params(index, &inner.name, &inner.ids)
        .into_iter()
        .zip(inner.type_args.iter().map(|(_, arg)| arg.clone()))
        .collect();
    let mut supers = Vec::new();
    library_supertypes((index, registry), &inner.ids, &env, 0, &mut supers);
    // Every library supertype that has the member agrees on what it is.
    let mut found: Option<(ResolvedType, (FileId, String))> = None;
    for (origin, written) in &supers {
        let Some(got) = library_member(
            (index, registry),
            (file_id, call_span),
            (origin, Some(written)),
            (before, step),
        ) else {
            continue;
        };
        match &found {
            Some((previous, _)) if *previous != got.0 => return None,
            Some(_) => {}
            None => found = Some(got),
        }
    }
    found
}

/// Collects into `out` the supertypes of `ids` outside the workspace (walking workspace
/// supertypes): the library path of each, and its clause as written (with the file it is
/// written in), where the type parameters of the types walked through stand replaced by
/// their arguments (`env`: `extends ArrayList<T>` of a `Bag<Pet>` is an `ArrayList<Pet>`).
fn library_supertypes(
    (index, registry): (&Workspace, &Registry),
    ids: &[TypeId],
    env: &[(String, String)],
    depth: u8,
    out: &mut Vec<(String, (FileId, String))>,
) {
    if depth > 8 {
        return;
    }
    for (id, decl) in ids
        .iter()
        .filter_map(|id| index.types.get(id.idx()).map(|decl| (id, decl)))
    {
        for field in decl.fields.iter().filter(|field| field.name.is_none()) {
            let mut args: Vec<String> = Vec::new();
            for_each_bracket_arg(&field.type_name, |arg| {
                args.push(
                    env.iter()
                        .find(|(param, _)| param == arg)
                        .map_or_else(|| arg.to_owned(), |(_, bound)| bound.clone()),
                );
            });
            let origin = match index.lookup_type(decl.file_id, &field.type_name) {
                TypeLookup::Found(bases) => {
                    for base in bases.into_iter().filter(|base| base != id) {
                        let Some(base_decl) = index.types.get(base.idx()) else {
                            continue;
                        };
                        let base_env: Vec<(String, String)> = base_decl
                            .type_params
                            .iter()
                            .map(|param| type_param_name(param).to_owned())
                            .zip(args.iter().cloned())
                            .collect();
                        library_supertypes(
                            (index, registry),
                            &[base],
                            &base_env,
                            depth.saturating_add(1),
                            out,
                        );
                    }
                    continue;
                }
                TypeLookup::External { import_path } => import_path,
                TypeLookup::NotFound => {
                    let ResolvedType::External {
                        is_stdlib: _,
                        origin,
                        member: None,
                    } = classify_type_expr(index, registry, decl.file_id, &field.type_name)
                    else {
                        continue;
                    };
                    origin
                }
            };
            let head = trim_fast(
                field
                    .type_name
                    .split(['<', '['])
                    .next()
                    .unwrap_or(&field.type_name),
            );
            let written = if args.is_empty() {
                field.type_name.clone()
            } else {
                format!("{head}<{}>", args.join(", "))
            };
            out.push((origin, (decl.file_id, written)));
        }
    }
}

/// The declared type text of the member `step` of the workspace type `inner` (a method's
/// return type, or a field's type), with `inner`'s type arguments in place of its type
/// parameters, and the type arguments `step` writes for a generic method in place of the
/// method's own.
fn internal_member_text(
    index: &Workspace,
    inner: &InternalType,
    (step, arity): (&str, Option<u32>),
) -> Option<(FileId, String)> {
    let found = owner_member_text(index, inner, (step, arity))?;
    Some(infer::with_method_type_args(
        index,
        inner,
        (step, arity),
        found,
    ))
}

/// [`internal_member_text`] before a generic method's own type arguments are applied.
fn owner_member_text(
    index: &Workspace,
    inner: &InternalType,
    (step, arity): (&str, Option<u32>),
) -> Option<(FileId, String)> {
    let name = trim_fast(step.split(['(', '<', '[']).next()?);
    let (decl_file, text) = if step.contains('(') {
        method_return(index, (&inner.name, &inner.ids), name, arity, 0)?
    } else {
        index.find_type_field(&inner.ids, name, 0)?
    };
    let own_params = owner_type_params(index, &inner.name, &inner.ids);
    // A method a generic supertype declares is written in that supertype's type parameters,
    // bound by the supertype clauses on the way to it: `List<T> all()` of `Base<T>`, on a
    // `Repo extends Base<User>`, is a `List<User>`.
    let inherited = step
        .contains('(')
        .then(|| {
            let MethodLookup::Found(found) = index.find_type_methods(&inner.ids, name, 0) else {
                return None;
            };
            let callable = index.callables.get(found.first()?.idx())?;
            let TypeLookup::Found(owners) =
                index.lookup_type(callable.file_id, callable.owner_type.as_deref()?)
            else {
                return None;
            };
            let owner = *owners.iter().find(|id| !inner.ids.contains(id))?;
            let env: Vec<(String, String)> = own_params
                .iter()
                .cloned()
                .zip(inner.type_args.iter().map(|(_, arg)| arg.clone()))
                .collect();
            let args = supertype_args(index, &inner.ids, owner, &env, 0)?;
            let params: Vec<String> = index
                .types
                .get(owner.idx())?
                .type_params
                .iter()
                .map(|param| type_param_name(param).to_owned())
                .collect();
            Some((params, args))
        })
        .flatten();
    let (params, args) = match inherited {
        Some((params, args)) => (
            params,
            args.into_iter().map(|arg| (decl_file, arg)).collect(),
        ),
        None if inner.type_args.is_empty() => return Some((decl_file, text)),
        None => (own_params, inner.type_args.clone()),
    };
    Some(
        match substitute_type_params(&text, decl_file, &params, &args) {
            Substitution::Declared(raw) => (decl_file, raw.to_owned()),
            Substitution::Argument(arg_file, arg) => (arg_file, arg.to_owned()),
            Substitution::Container(replaced, _) => (decl_file, replaced),
        },
    )
}

/// Outcome of probing [`BINDING_SOURCE_MEMO`] before resolving a binding source.
enum BindingMemoProbe {
    /// Cached result found.
    Hit(ResolvedType),
    /// Key is already being resolved higher on the call stack.
    AlreadyOpen,
    /// Cache miss; key has been pushed onto the active stack.
    Miss,
}

/// Per-thread memoized [`resolve_binding_source`] for top-level (`depth == 1`) binding lookups.
fn resolve_binding_cached(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    enclosing_callable: Option<CallableId>,
    call_span: Span,
    binding: &IndexedBinding,
    depth: u8,
) -> ResolvedType {
    let epoch = index.lookup_memo_epoch;
    if depth != 1 || epoch == 0 {
        return resolve_binding_source(
            index,
            registry,
            file_id,
            enclosing_callable,
            call_span,
            &binding.source,
            depth,
        );
    }
    let is_explicit = matches!(binding.source, BindingSource::ExplicitType { type_name: _ });
    let (span_start, span_end) = if is_explicit {
        (0, 0)
    } else {
        (call_span.start_byte, call_span.end_byte)
    };
    let use_binding_key = is_explicit || call_span == binding.span;
    let span_key: BindingSpanKey = (binding.idx, span_start, span_end);

    let recording = dep::is_recording();
    let probe = BINDING_SOURCE_MEMO.with_borrow_mut(|memo| {
        if memo.epoch != epoch {
            memo.reset(epoch);
        }
        let cached = if use_binding_key {
            memo.by_binding.get(&binding.idx)
        } else {
            memo.by_span.get(&span_key)
        };
        if let Some((found, deps)) = cached {
            if !recording {
                return BindingMemoProbe::Hit(found.clone());
            }
            if let Some(saved) = *deps
                && dep::replay_slab(epoch, saved)
            {
                return BindingMemoProbe::Hit(found.clone());
            }
        }
        if memo.in_progress.contains(&span_key) {
            return BindingMemoProbe::AlreadyOpen;
        }
        memo.in_progress.push(span_key);
        BindingMemoProbe::Miss
    });
    match probe {
        BindingMemoProbe::Hit(found) => return found,
        BindingMemoProbe::AlreadyOpen => {
            // Unknown only because of what is being resolved around it: nothing an
            // inference in progress concludes from it may be kept.
            infer::note_cut();
            return ResolvedType::Unknown;
        }
        BindingMemoProbe::Miss => {}
    }

    let mark = dep::begin_memo_frame();
    let resolved = resolve_binding_source(
        index,
        registry,
        file_id,
        enclosing_callable,
        call_span,
        &binding.source,
        depth,
    );
    let deps = dep::finish_memo_frame_slab(epoch, mark);
    BINDING_SOURCE_MEMO.with_borrow_mut(|memo| {
        if memo.epoch == epoch {
            let _: Option<BindingSpanKey> = memo.in_progress.pop();
            if memo.in_progress.is_empty() {
                if use_binding_key {
                    drop(
                        memo.by_binding
                            .insert(binding.idx, (resolved.clone(), deps)),
                    );
                } else {
                    drop(memo.by_span.insert(span_key, (resolved.clone(), deps)));
                }
            }
        }
    });
    resolved
}

/// Resolves a [`BindingSource`] into a [`ResolvedType`].
#[expect(clippy::too_many_lines, reason = "one arm per binding source")]
fn resolve_binding_source(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    enclosing_callable: Option<CallableId>,
    call_span: Span,
    source: &BindingSource,
    depth: u8,
) -> ResolvedType {
    match source {
        BindingSource::ExplicitType { type_name } => {
            if let Some((bound_file, bound)) =
                type_param_bound(index, enclosing_callable, type_name)
            {
                classify_type_expr(index, registry, bound_file, &bound)
            } else {
                let scoped = nested_in_owner(index, enclosing_callable, type_name);
                let named = classify_type_expr(
                    index,
                    registry,
                    file_id,
                    scoped.as_deref().unwrap_or(type_name),
                );
                if named == ResolvedType::Unknown
                    && let Some(called) = generated_call_as_type(
                        index,
                        registry,
                        (file_id, enclosing_callable, call_span),
                        type_name,
                        depth,
                    )
                {
                    return called;
                }
                named
            }
        }
        BindingSource::CallReturn { expr, return_index } => {
            let ret_idx = usize::try_from(*return_index).unwrap_or(usize::MAX);
            // A value the language's tooling injects by name (a pytest fixture) is what the
            // function of that name returns, wherever the nearest one is defined.
            if let Some(injected) = expr
                .strip_suffix("()")
                .and_then(|callee| callee.split_once('.'))
                .and_then(|site| {
                    injected_definition(index, registry, file_id, site, enclosing_callable)
                })
            {
                // Read where it is defined, as a call written there would be (an unannotated
                // function is typed by what it returns).
                let callee_expr = injected.owner_type.as_deref().map_or_else(
                    || format!("{}()", injected.name),
                    |owner| format!("{owner}.{}()", injected.name),
                );
                return resolve_call_segment(
                    index,
                    registry,
                    injected.file_id,
                    None,
                    injected.span,
                    &callee_expr,
                    ret_idx,
                    depth.saturating_add(1),
                )
                .unwrap_or(ResolvedType::Unknown);
            }
            let direct = resolve_call_segment(
                index,
                registry,
                file_id,
                enclosing_callable,
                call_span,
                expr,
                ret_idx,
                depth,
            )
            .unwrap_or(ResolvedType::Unknown);
            if direct != ResolvedType::Unknown || ret_idx != 3 {
                return direct;
            }
            if let Some(ResolvedType::Internal(inner)) = resolve_call_segment(
                index,
                registry,
                file_id,
                enclosing_callable,
                call_span,
                expr,
                0,
                depth,
            ) && let Some((err_file, err_ty)) =
                owner_field(index, &inner.name, &inner.ids, "#err", file_id)
            {
                return classify_type_expr(index, registry, err_file, &err_ty);
            }
            ResolvedType::Unknown
        }
        BindingSource::FieldAccess { expr } => resolve_expr_type(
            index,
            registry,
            file_id,
            enclosing_callable,
            call_span,
            expr,
            depth,
        ),
        BindingSource::CollectionElem { collection } => {
            if let Some(streamed) = generated_stream_element(
                index,
                registry,
                (file_id, enclosing_callable, call_span),
                collection,
                depth,
            ) {
                return streamed;
            }
            let python = file_language(index, file_id) == Some("python");
            if let Some(elem) = resolve_declared_element(
                index,
                registry,
                (file_id, enclosing_callable, call_span),
                collection,
                depth,
            ) {
                return elem;
            }
            if file_language(index, file_id) == Some("rust")
                && !collection.ends_with("#elem")
                && depth < 4
            {
                let elem_expr = format!("{collection}#elem");
                let direct_elem = resolve_expr_type(
                    index,
                    registry,
                    file_id,
                    enclosing_callable,
                    call_span,
                    &elem_expr,
                    depth.saturating_add(1),
                );
                if direct_elem != ResolvedType::Unknown {
                    if let ResolvedType::External {
                        origin,
                        is_stdlib: _,
                        member: _,
                    } = &direct_elem
                        && !matches!(origin.as_str(), "Option" | "Result")
                        && matches!(
                            resolve_expr_type(
                                index,
                                registry,
                                file_id,
                                enclosing_callable,
                                call_span,
                                collection,
                                depth.saturating_add(1),
                            ),
                            ResolvedType::Internal(_)
                        )
                    {
                        let nested_expr = format!("{elem_expr}#elem");
                        let nested = resolve_expr_type(
                            index,
                            registry,
                            file_id,
                            enclosing_callable,
                            call_span,
                            &nested_expr,
                            depth.saturating_add(1),
                        );
                        if nested != ResolvedType::Unknown {
                            return nested;
                        }
                    }
                    return direct_elem;
                }
            }
            let coll_ty = resolve_expr_type(
                index,
                registry,
                file_id,
                enclosing_callable,
                call_span,
                collection,
                depth,
            );
            if python {
                return iterated_element(index, registry, &coll_ty);
            }
            if file_language(index, file_id) == Some("cpp") {
                let iter_elem = iterated_element(index, registry, &coll_ty);
                if iter_elem != ResolvedType::Unknown {
                    return iter_elem;
                }
            }
            // TS/JS: what `await` of a `Promise<string>` yields is never the promise itself
            // (an element no type names, such as a primitive, is unknown), nor is an element
            // of a library collection whose element type is not written
            // (`Object.keys(o).find(k => ..)`, `querySelectorAll(..).forEach(el => ..)`).
            if let ResolvedType::External {
                origin,
                is_stdlib: true,
                member: _,
            } = &coll_ty
                && (matches!(origin.as_str(), "Promise" | "PromiseLike")
                    || js_untyped_collection(index, file_id, &coll_ty))
            {
                return ResolvedType::Unknown;
            }
            unwrap_collection_alias(index, registry, &coll_ty)
        }
        BindingSource::Alias { target } => resolve_expr_type(
            index,
            registry,
            file_id,
            enclosing_callable,
            call_span,
            target,
            depth,
        ),
        BindingSource::CollectionKey { collection } => resolve_declared_key(
            index,
            registry,
            (file_id, enclosing_callable, call_span),
            collection,
            depth,
        )
        .unwrap_or(ResolvedType::Unknown),
        BindingSource::Merged { targets: _ } | BindingSource::FunctionValue { target: _ } => {
            ResolvedType::Unknown
        }
        BindingSource::OrFallback { declared, fallback } => {
            if let Some(expr) = declared.as_deref()
                && expr.contains('#')
            {
                let primary = resolve_expr_type(
                    index,
                    registry,
                    file_id,
                    enclosing_callable,
                    call_span,
                    expr,
                    depth.saturating_add(1),
                );
                if primary != ResolvedType::Unknown {
                    return primary;
                }
                let secondary = resolve_binding_source(
                    index,
                    registry,
                    file_id,
                    enclosing_callable,
                    call_span,
                    fallback,
                    depth.saturating_add(1),
                );
                if matches!(&secondary, ResolvedType::Internal(inner) if inner.ids.is_empty()) {
                    return ResolvedType::Unknown;
                }
                return secondary;
            }
            let first = declared.as_deref().map_or(ResolvedType::Unknown, |ty| {
                classify_type_expr(index, registry, file_id, ty)
            });
            let second = resolve_binding_source(
                index,
                registry,
                file_id,
                enclosing_callable,
                call_span,
                fallback,
                depth.saturating_add(1),
            );
            either_type(first, second)
        }
        BindingSource::LambdaParam {
            call: _,
            arg_index: _,
            param_index: _,
            declared: _,
        } => lambda_param_type(
            index,
            registry,
            (file_id, enclosing_callable, call_span),
            source,
            depth,
        )
        .map_or(ResolvedType::Unknown, |(decl_file, text)| {
            infer::classify_param_text(index, registry, decl_file, &text)
        }),
    }
}

/// The declared type text of a lambda parameter ([`BindingSource::LambdaParam`]) and the
/// file it is written in: parameter `param_index` of the single abstract method of the
/// functional interface the lambda is passed as (argument `arg_index` of the workspace method
/// `call` binds to, or of a library method the adapter knows) or declared as. `None` without
/// evidence, or when the overloads the call may bind to give it different types.
fn lambda_param_type(
    index: &Workspace,
    registry: &Registry,
    scope: (FileId, Option<CallableId>, Span),
    source: &BindingSource,
    depth: u8,
) -> Option<(FileId, String)> {
    let BindingSource::LambdaParam {
        call,
        arg_index,
        param_index,
        declared,
    } = source
    else {
        return None;
    };
    if depth > 4 {
        return None;
    }
    let (file_id, _, _) = scope;
    match (call, declared) {
        (Some(span), _) => lambda_argument_type(
            index,
            registry,
            file_id,
            *span,
            (*arg_index, *param_index),
            depth,
        ),
        (None, Some(fi)) => functional_param(index, registry, file_id, fi, *param_index),
        (None, None) => None,
    }
}

/// Free functions named `callee` in package/module `dir` accepting `arg_count` arguments,
/// following module re-exports (`pub use inner::helper;`) up to a bounded depth.
fn package_lambda_candidates<'idx>(
    index: &'idx Workspace,
    dir: &str,
    callee: &str,
    arg_count: u32,
    depth: u8,
) -> Vec<&'idx IndexedCallable> {
    let direct: Vec<_> = index
        .scope_callables_named(dir, callee)
        .filter_map(|cid| index.callables.get(cid.idx()))
        .filter(|method| method.owner_type.is_none() && method.accepts_arg_count(arg_count))
        .collect();
    if !direct.is_empty() || depth >= 4 {
        return direct;
    }
    let Some(scope_file) = index.file_by_path(dir) else {
        return Vec::new();
    };
    let Some(file) = index.files.get(scope_file.idx()) else {
        return Vec::new();
    };
    let mut found = Vec::new();
    for (import_idx, import) in file.imports.iter().enumerate() {
        let target_name = if import.is_glob {
            Some(callee)
        } else if import.alias.as_deref().or(import.symbol.as_deref()) == Some(callee) {
            import.symbol.as_deref().or(Some(callee))
        } else {
            None
        };
        let Some(sym) = target_name else {
            continue;
        };
        if let ImportTarget::File(target_id) = index.import_target(scope_file, import_idx)
            && target_id != scope_file
            && let Some(target_file) = index.files.get(target_id.idx())
        {
            found.extend(package_lambda_candidates(
                index,
                &target_file.rel_path,
                sym,
                arg_count,
                depth.saturating_add(1),
            ));
        }
    }
    found
}

/// [`lambda_param_type`] for a lambda passed as argument `arg_index` of the call at `span`.
#[expect(
    clippy::too_many_lines,
    reason = "handles internal receiver, library receiver, and bare-call closure param inference"
)]
fn lambda_argument_type(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    span: Span,
    (arg_index, param_index): (u32, u32),
    depth: u8,
) -> Option<(FileId, String)> {
    let call = index
        .calls_at_start(file_id, span.start_byte)
        .iter()
        .filter_map(|&(_, idx)| index.calls.get(idx))
        .find(|call| call.span == span && !call.is_property_access)?;
    let arg_count = call.arg_count?;
    let (candidates, owner_params, type_args, receiver_opt) =
        if let Some(receiver) = call.qualifier.as_deref().map(str::trim) {
            let receiver_type = resolve_expr_type(
                index,
                registry,
                file_id,
                call.enclosing_callable,
                span,
                receiver,
                depth.saturating_add(1),
            );
            if let ResolvedType::Internal(inner) = receiver_type {
                let InternalType {
                    name,
                    type_args,
                    ids,
                    wrappers: _,
                    generated_member: _,
                } = *inner;
                let owner_params = if type_args.is_empty() {
                    Vec::new()
                } else {
                    owner_type_params(index, &name, &ids)
                };
                let mut candidates: Vec<_> = owner_methods(index, &name, &ids, &call.callee)
                    .into_iter()
                    .filter_map(|cid| index.callables.get(cid.idx()))
                    .filter(|method| method.accepts_arg_count(arg_count))
                    .collect();
                let mut cand_owner_params = owner_params;
                let mut cand_type_args = type_args;
                if candidates.is_empty() && file_language(index, file_id) == Some("rust") {
                    for base in substituted_embedded_bases(index, registry, &ids, &cand_type_args) {
                        let base_cands: Vec<_> =
                            owner_methods(index, &base.name, &base.ids, &call.callee)
                                .into_iter()
                                .filter_map(|cid| index.callables.get(cid.idx()))
                                .filter(|method| {
                                    !method.consumes_self && method.accepts_arg_count(arg_count)
                                })
                                .collect();
                        if !base_cands.is_empty() {
                            cand_owner_params = if base.type_args.is_empty() {
                                Vec::new()
                            } else {
                                owner_type_params(index, &base.name, &base.ids)
                            };
                            cand_type_args = base.type_args;
                            candidates = base_cands;
                            break;
                        }
                    }
                    if candidates.is_empty()
                        && !receiver.ends_with("#elem")
                        && let ResolvedType::Internal(elem_inner) = resolve_expr_type(
                            index,
                            registry,
                            file_id,
                            call.enclosing_callable,
                            span,
                            &format!("{receiver}#elem"),
                            depth.saturating_add(1),
                        )
                        && !elem_inner.ids.is_empty()
                        && elem_inner.ids != ids
                    {
                        let elem_cands: Vec<_> =
                            owner_methods(index, &elem_inner.name, &elem_inner.ids, &call.callee)
                                .into_iter()
                                .filter_map(|cid| index.callables.get(cid.idx()))
                                .filter(|method| {
                                    !method.consumes_self && method.accepts_arg_count(arg_count)
                                })
                                .collect();
                        if !elem_cands.is_empty() {
                            cand_owner_params = if elem_inner.type_args.is_empty() {
                                Vec::new()
                            } else {
                                owner_type_params(index, &elem_inner.name, &elem_inner.ids)
                            };
                            cand_type_args = elem_inner.type_args;
                            candidates = elem_cands;
                        }
                    }
                    if candidates.is_empty()
                        && let Some(found) = in_scope_rust_trait_lambda_param(
                            index,
                            registry,
                            file_id,
                            (&ids, &call.callee, arg_count, arg_index, param_index),
                            &mut candidates,
                        )
                    {
                        return Some(found);
                    }
                }
                (
                    candidates,
                    cand_owner_params,
                    cand_type_args,
                    Some(receiver),
                )
            } else if let ResolvedType::Package(dir) = receiver_type {
                let candidates = package_lambda_candidates(index, &dir, &call.callee, arg_count, 0);
                (candidates, Vec::new(), Vec::new(), None)
            } else {
                // The functional interface the library's signature gives the argument, seen
                // from the receiver's type arguments and the other arguments; else the
                // adapter's own reading of the chain.
                return infer::library_lambda_param(
                    index,
                    registry,
                    call,
                    receiver,
                    (arg_index, param_index),
                )
                .or_else(|| {
                    library_call_param(
                        index,
                        registry,
                        (file_id, call.enclosing_callable, span),
                        receiver,
                        (&call.callee, arg_count, arg_index),
                        param_index,
                        depth,
                    )
                });
            }
        } else {
            let candidates: Vec<_> = contextual_bare_candidates(index, file_id, call)
                .into_iter()
                .filter(|method| method.accepts_arg_count(arg_count))
                .collect();
            (candidates, Vec::new(), Vec::new(), None)
        };
    if candidates.is_empty() {
        return None;
    }
    // Certain only when every closure-taking overload the call may bind to gives one type.
    let mut agreed: Option<((FileId, String), ResolvedType)> = None;
    for method in candidates {
        let resolved_idx = labeled_arg_index(call.arg_labels(), method, arg_index);
        let found_param = method_param_text_allowing_method_vars(
            index,
            method,
            resolved_idx,
            &owner_params,
            &type_args,
        )
        .and_then(|(param_file, param)| {
            functional_param(index, registry, param_file, &param, param_index)
        })
        // A generic method's parameter, with what the other arguments infer for its
        // type parameters (`Function<A, R>` as `Function<Pet, R>`).
        .or_else(|| {
            let (param_file, param) =
                infer::inferred_param_text(index, registry, call, method, resolved_idx)?;
            functional_param(index, registry, param_file, &param, param_index)
        })
        .or_else(|| {
            // When earlier parameters have defaults, a trailing closure at `arg_index`
            // binds to a later functional parameter (typically the last parameter).
            let start = usize::try_from(resolved_idx).ok()?.saturating_add(1);
            let mut fn_matches = (start..method.param_types.len()).filter_map(|idx| {
                let idx_u32 = u32::try_from(idx).ok()?;
                let (param_file, param) = method_param_text_allowing_method_vars(
                    index,
                    method,
                    idx_u32,
                    &owner_params,
                    &type_args,
                )?;
                functional_param(index, registry, param_file, &param, param_index)
            });
            let only = fn_matches.next()?;
            fn_matches.next().is_none().then_some(only)
        });
        let Some(mut found) = found_param else {
            continue;
        };
        if let Some(stripped) = found.1.strip_suffix("#generic") {
            let owned = stripped.to_owned();
            found.1 = owned;
        }
        if !owner_params.is_empty() && !type_args.is_empty() {
            match substitute_type_params(&found.1, found.0, &owner_params, &type_args) {
                Substitution::Declared(_) => {}
                Substitution::Argument(arg_file, arg) => {
                    found = (arg_file, arg.to_owned());
                }
                Substitution::Container(text, _) => {
                    found.1 = text;
                }
            }
        }
        if found.1 == "Self"
            && let Some(owner_name) = method.owner_type.as_deref()
        {
            owner_name.clone_into(&mut found.1);
        }
        let unsubstituted_method_params: Vec<String> = method
            .type_params
            .iter()
            .map(|param| type_param_name(param).to_owned())
            .collect();
        if mentions_type_param(&found.1, &unsubstituted_method_params) {
            // A function type written in place (`func(x: T) void`) still names the method's
            // type parameter: what the other arguments infer for it, when the adapter infers.
            let Some(inferred) =
                infer::inferred_param_text(index, registry, call, method, resolved_idx)
                    .and_then(|(param_file, param)| {
                        functional_param(index, registry, param_file, &param, param_index)
                    })
                    .filter(|(_, text)| !mentions_type_param(text, &unsubstituted_method_params))
            else {
                continue;
            };
            found = inferred;
        }
        if found.1 == "Self.Item#assoc" {
            let receiver = receiver_opt?;
            let elem_expr = format!("{receiver}#elem");
            let elem_ty = resolve_expr_type(
                index,
                registry,
                file_id,
                call.enclosing_callable,
                span,
                &elem_expr,
                depth.saturating_add(1),
            );
            if let ResolvedType::Internal(elem_inner) = elem_ty
                && let [elem_id] = elem_inner.ids.as_slice()
                && let Some(decl) = index.types.get(elem_id.idx())
            {
                found = (decl.file_id, decl.name.clone());
            } else {
                return None;
            }
        }
        if let Some(scoped) =
            nested_in_owner_scope(index, found.0, method.owner_type.as_deref(), &found.1)
        {
            found.1 = scoped;
        }
        let ty = classify_type_expr(index, registry, found.0, &found.1);
        if ty == ResolvedType::Unknown {
            return None;
        }
        match &agreed {
            Some((_, seen)) if *seen != ty => return None,
            Some(_) => {}
            None => agreed = Some((found, ty)),
        }
    }
    agreed.map(|(found, _)| found)
}

/// Resolves the contextual receiver type of an implicit member expression (`.foo(...)`,
/// `.prop`) passed as argument `ctx.arg_index` of the enclosing call at `ctx.call_span`.
///
/// Matches overloads by argument count and labels, unwraps `Optional<T>` (and collection
/// element types when `ctx.unwrap_element` is set), and returns a type only when every
/// matching overload agrees.
pub(crate) fn resolve_contextual_arg_type(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    ctx: ContextualArg,
    depth: u8,
) -> Option<(FileId, String, ResolvedType)> {
    if depth > 4 {
        return None;
    }
    let outer_call = index
        .calls_at_start(file_id, ctx.call_span.start_byte)
        .iter()
        .filter_map(|&(_, idx)| index.calls.get(idx))
        .find(|call| call.span == ctx.call_span && !call.is_property_access)?;
    let (candidates, owner_params, type_args) =
        contextual_outer_candidates(index, registry, file_id, outer_call, depth)?;
    let filtered: Vec<&IndexedCallable> = candidates
        .into_iter()
        .filter(|method| {
            outer_call
                .arg_count
                .is_none_or(|count| method.accepts_arg_count(count))
                && outer_call
                    .arg_labels()
                    .is_none_or(|labels| method.accepts_arg_labels(labels))
        })
        .collect();
    if filtered.is_empty() {
        return None;
    }
    let mut agreed: Option<(FileId, String, ResolvedType)> = None;
    for method in filtered {
        let resolved_idx = labeled_arg_index(outer_call.arg_labels(), method, ctx.arg_index);
        let Some((param_file, raw_param)) =
            method_param_text(index, method, resolved_idx, &owner_params, &type_args)
        else {
            continue;
        };
        let Some((target_file, target_text)) =
            unwrap_contextual_param_type(index, param_file, &raw_param, ctx.unwrap_element)
        else {
            continue;
        };
        let ty = classify_type_expr(index, registry, target_file, &target_text);
        if ty == ResolvedType::Unknown {
            return None;
        }
        match &agreed {
            Some((_, _, seen)) if *seen != ty => return None,
            Some(_) => {}
            None => agreed = Some((target_file, target_text, ty)),
        }
    }
    agreed
}

/// Candidate callables for the enclosing call of a [`ContextualArg`], together with the
/// receiver type's generic parameter names and bound arguments (empty for non-generic or
/// free-function calls).
#[expect(
    clippy::type_complexity,
    reason = "internal helper returning candidate list with receiver generic substitution context"
)]
fn contextual_outer_candidates<'ws>(
    index: &'ws Workspace,
    registry: &Registry,
    file_id: FileId,
    outer_call: &IndexedCall,
    depth: u8,
) -> Option<(
    Vec<&'ws IndexedCallable>,
    Vec<String>,
    Vec<(FileId, String)>,
)> {
    let recv_internal = if let Some(receiver) = outer_call.qualifier.as_deref().map(str::trim) {
        let ty = resolve_path_or_expr_type(
            index,
            registry,
            file_id,
            outer_call.enclosing_callable,
            outer_call.span,
            receiver,
            outer_call.qualifier_is_path,
        );
        match ty {
            ResolvedType::Internal(inner) => Some(*inner),
            ResolvedType::Package(_)
            | ResolvedType::External {
                is_stdlib: _,
                origin: _,
                member: _,
            }
            | ResolvedType::Union(_)
            | ResolvedType::Builtin
            | ResolvedType::InterfaceLiteral(_)
            | ResolvedType::Unknown => None,
        }
    } else if let Some(parent_ctx) = outer_call.contextual_arg() {
        match resolve_contextual_arg_type(
            index,
            registry,
            file_id,
            parent_ctx,
            depth.saturating_add(1),
        ) {
            Some((_, _, ResolvedType::Internal(inner))) => Some(*inner),
            _ => None,
        }
    } else {
        return Some((
            contextual_bare_candidates(index, file_id, outer_call),
            Vec::new(),
            Vec::new(),
        ));
    };
    let InternalType {
        name,
        type_args,
        ids,
        wrappers: _,
        generated_member: _,
    } = recv_internal?;
    let owner_params = if type_args.is_empty() {
        Vec::new()
    } else {
        owner_type_params(index, &name, &ids)
    };
    let candidates: Vec<&IndexedCallable> = owner_methods(index, &name, &ids, &outer_call.callee)
        .into_iter()
        .filter_map(|cid| index.callables.get(cid.idx()))
        .collect();
    (!candidates.is_empty()).then_some((candidates, owner_params, type_args))
}

/// Candidate callables for a bare enclosing call (implicit `self` method or free function).
fn contextual_bare_candidates<'ws>(
    index: &'ws Workspace,
    file_id: FileId,
    outer_call: &IndexedCall,
) -> Vec<&'ws IndexedCallable> {
    if let Some(enclosing) = outer_call
        .enclosing_callable
        .and_then(|cid| index.callables.get(cid.idx()))
        && let Some(owner) = enclosing.owner_type.as_deref()
        && let TypeLookup::Found(ids) = index.lookup_type(enclosing.file_id, owner)
    {
        let methods: Vec<&IndexedCallable> = owner_methods(index, owner, &ids, &outer_call.callee)
            .into_iter()
            .filter_map(|cid| index.callables.get(cid.idx()))
            .collect();
        if !methods.is_empty() {
            return methods;
        }
    }
    let lang = file_language(index, file_id);
    let dir = index
        .files
        .get(file_id.idx())
        .map(|file| file.dir_path.as_str());
    let all: Vec<&IndexedCallable> = index
        .callables_named(&outer_call.callee)
        .into_iter()
        .flatten()
        .filter_map(|cid| index.callables.get(cid.idx()))
        .filter(|callable| {
            callable.owner_type.is_none() && file_language(index, callable.file_id) == lang
        })
        .collect();
    let same_file: Vec<&IndexedCallable> = all
        .iter()
        .copied()
        .filter(|callable| callable.file_id == file_id)
        .collect();
    if !same_file.is_empty() {
        return same_file;
    }
    let same_dir: Vec<&IndexedCallable> = all
        .iter()
        .copied()
        .filter(|callable| {
            dir.is_some_and(|want| {
                index
                    .files
                    .get(callable.file_id.idx())
                    .is_some_and(|file| file.dir_path == want)
            })
        })
        .collect();
    if !same_dir.is_empty() {
        return same_dir;
    }
    all
}

/// Unwraps `Optional<T>` / `T?` and, when `unwrap_element` is set (the expression sits inside
/// an array literal `[.foo()]`), unwraps a collection element type (`Array<T>`, `[T]`,
/// `Set<T>`, `ContiguousArray<T>`, `ArraySlice<T>`, or an alias to one).
fn unwrap_contextual_param_type(
    index: &Workspace,
    file_id: FileId,
    raw: &str,
    unwrap_element: bool,
) -> Option<(FileId, String)> {
    let mut cur_file = file_id;
    let mut cur = unwrap_optional_text(raw).to_owned();
    if !unwrap_element {
        return (!cur.is_empty()).then_some((cur_file, cur));
    }
    for _ in 0..=MAX_ALIAS_HOPS {
        if let Some(elem) = indexed_element(&cur) {
            let unwrapped = unwrap_optional_text(elem);
            return (!unwrapped.is_empty()).then(|| (cur_file, unwrapped.to_owned()));
        }
        let Some((next_file, next_ty)) = defined_as(index, cur_file, &cur) else {
            break;
        };
        cur_file = next_file;
        unwrap_optional_text(&next_ty).clone_into(&mut cur);
    }
    None
}

/// Strips outer `Optional<...>` and trailing `?`/`!` wrappers from a type expression.
fn unwrap_optional_text(raw: &str) -> &str {
    let mut text = raw.trim();
    loop {
        if let Some(stripped) = text.strip_suffix(['?', '!']) {
            text = stripped.trim();
            continue;
        }
        if let Some(inner) = text
            .strip_prefix("Optional<")
            .or_else(|| text.strip_prefix("Swift.Optional<"))
            .and_then(|rest| rest.strip_suffix('>'))
        {
            text = inner.trim();
            continue;
        }
        return text;
    }
}

/// Maps positional `arg_index` to the matching parameter index on `method` using `call_labels`
/// when present, falling back to `arg_index`.
fn labeled_arg_index(
    call_labels: Option<&[Option<String>]>,
    method: &IndexedCallable,
    arg_index: u32,
) -> u32 {
    let at = usize::try_from(arg_index).ok();
    let label = at.and_then(|idx| call_labels?.get(idx)?.as_deref());
    label
        .and_then(|want| {
            method
                .param_labels
                .as_deref()?
                .iter()
                .position(|param| param.as_deref() == Some(want))
        })
        .and_then(|pos| u32::try_from(pos).ok())
        .unwrap_or(arg_index)
}

/// The declared type text of parameter `arg_index` of workspace `method`, with a wildcard
/// bound (`? super Option`) reduced to its bound and any owner type parameters instantiated
/// from `owner_args`; `None` when it still mentions an uninstantiated type parameter.
fn method_param_text(
    index: &Workspace,
    method: &IndexedCallable,
    arg_index: u32,
    owner_params: &[String],
    owner_args: &[(FileId, String)],
) -> Option<(FileId, String)> {
    method_param_text_within(index, method, arg_index, owner_params, owner_args, false)
}

/// Like [`method_param_text`], but keeps method-level type parameters (`R` in
/// `Function<Pet, R>`) so [`lambda_argument_type`] can extract a concrete lambda parameter
/// type before checking whether that extracted parameter still mentions method type params.
fn method_param_text_allowing_method_vars(
    index: &Workspace,
    method: &IndexedCallable,
    arg_index: u32,
    owner_params: &[String],
    owner_args: &[(FileId, String)],
) -> Option<(FileId, String)> {
    method_param_text_within(index, method, arg_index, owner_params, owner_args, true)
}

/// Shared worker for [`method_param_text`] and [`method_param_text_allowing_method_vars`].
fn method_param_text_within(
    index: &Workspace,
    method: &IndexedCallable,
    arg_index: u32,
    owner_params: &[String],
    owner_args: &[(FileId, String)],
    allow_method_vars: bool,
) -> Option<(FileId, String)> {
    let at = usize::try_from(arg_index).ok()?;
    let last = method.param_types.len().checked_sub(1)?;
    let raw = if method.is_variadic && at >= last {
        method.param_types.get(last)?.trim().strip_suffix("...")?
    } else {
        method.param_types.get(at)?.as_str()
    };
    let mut text: Cow<'_, str> = Cow::Borrowed(wildcard_bound(raw));
    let mut resolved_file = method.file_id;
    let mut substituted_params: Vec<&str> = Vec::new();
    for (param, (arg_file, arg_text)) in owner_params.iter().zip(owner_args.iter()) {
        let param_name = type_param_name(param);
        if let Cow::Owned(replaced) = replace_type_ident(&text, param_name, arg_text)
            && replaced != text.as_ref()
        {
            text = Cow::Owned(replaced);
            resolved_file = *arg_file;
            substituted_params.push(param_name);
        }
    }
    let mut params: Vec<String> = if allow_method_vars {
        Vec::new()
    } else {
        method
            .type_params
            .iter()
            .map(|param| type_param_name(param).to_owned())
            .collect()
    };
    if let Some(owner) = method.owner_type.as_deref() {
        for param in owner_type_params(index, owner, &[]) {
            let param_name = type_param_name(&param);
            if !substituted_params.contains(&param_name) {
                params.push(param_name.to_owned());
            }
        }
    }
    if text.starts_with("func(") {
        // For function types (`func(P0, P1) -> Ret`), an unsubstituted return-type parameter
        // (`-> R` or `-> Result<T, E>`) or sibling parameter does not invalidate a concrete
        // parameter at `param_index`; `lambda_argument_type` checks the extracted parameter.
        return Some((resolved_file, text.into_owned()));
    }
    (!mentions_type_param(&text, &params)).then(|| (resolved_file, text.into_owned()))
}

/// Replaces whole-identifier occurrences of `needle` in `text` with `replacement`.
fn replace_type_ident<'text>(text: &'text str, needle: &str, replacement: &str) -> Cow<'text, str> {
    if needle.is_empty() || !text.contains(needle) {
        return Cow::Borrowed(text);
    }
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    let mut changed = false;
    while let Some(pos) = rest.find(needle) {
        let before = rest.get(..pos).unwrap_or("");
        let after = rest.get(pos.saturating_add(needle.len())..).unwrap_or("");
        let left_ok = before
            .chars()
            .next_back()
            .is_none_or(|ch| !(ch.is_alphanumeric() || ch == '_'));
        let right_ok = after
            .chars()
            .next()
            .is_none_or(|ch| !(ch.is_alphanumeric() || ch == '_'));
        out.push_str(before);
        if left_ok && right_ok {
            out.push_str(replacement);
            changed = true;
        } else {
            out.push_str(needle);
        }
        rest = after;
    }
    if !changed {
        return Cow::Borrowed(text);
    }
    out.push_str(rest);
    Cow::Owned(out)
}

/// `bound` for a wildcard type argument `? super bound` / `? extends bound`, else `raw`.
fn wildcard_bound(raw: &str) -> &str {
    let text = raw.trim();
    text.strip_prefix('?')
        .map(str::trim_start)
        .and_then(|rest| {
            rest.strip_prefix("super ")
                .or_else(|| rest.strip_prefix("extends "))
        })
        .unwrap_or(text)
        .trim()
}

/// Whether type text `text` names any of `params` as a whole identifier.
fn mentions_type_param(text: &str, params: &[String]) -> bool {
    text.split(|ch: char| !(ch.is_alphanumeric() || ch == '_'))
        .any(|word| params.iter().any(|param| param == word))
}

/// The declared type text of parameter `param_index` of the single abstract method of the
/// functional interface `fi` written in `file_id`: from the workspace interface's declaration,
/// with its type parameters replaced by `fi`'s arguments, or from the adapter for a library
/// interface.
fn functional_param(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    fi: &str,
    param_index: u32,
) -> Option<(FileId, String)> {
    match classify_type_expr(index, registry, file_id, fi) {
        ResolvedType::Internal(inner) => {
            let [id] = inner.ids.as_slice() else {
                return None;
            };
            workspace_functional_param(index, *id, file_id, fi, param_index)
        }
        ResolvedType::External {
            is_stdlib: _,
            origin: _,
            member: _,
        }
        | ResolvedType::Builtin => {
            let adapter = index
                .files
                .get(file_id.idx())
                .and_then(|file| registry.by_id(file.language_id))?;
            let type_text = wildcard_bound(fi);
            adapter
                .library_lambda_param(LambdaTarget::Functional { type_text }, param_index)
                .map(|text| (file_id, text))
        }
        // A function type written in place (TS `(p: Pet) => void`, lowered `func(p: Pet) void`)
        // names no declaration: the adapter reads its parameters off the text.
        ResolvedType::Unknown if fi.trim_start().starts_with("func(") => {
            let adapter = index
                .files
                .get(file_id.idx())
                .and_then(|file| registry.by_id(file.language_id))?;
            adapter
                .library_lambda_param(LambdaTarget::Functional { type_text: fi }, param_index)
                .map(|text| (file_id, text))
        }
        ResolvedType::Package(_)
        | ResolvedType::Union(_)
        | ResolvedType::InterfaceLiteral(_)
        | ResolvedType::Unknown => None,
    }
}

/// [`functional_param`] for the workspace interface `id`, named by `fi` in `file_id`: its one
/// abstract instance method, when it declares no base an abstract method could come from.
fn workspace_functional_param(
    index: &Workspace,
    id: TypeId,
    file_id: FileId,
    fi: &str,
    param_index: u32,
) -> Option<(FileId, String)> {
    let decl = index.types.get(id.idx())?;
    if decl.fields.iter().any(|field| field.name.is_none()) {
        return None;
    }
    dep::record_u32(TableTag::MethodsOfType, id.0);
    let mut abstract_methods = index
        .methods_of_type
        .get(id.idx())
        .into_iter()
        .flatten()
        .filter_map(|&method_sym| index.type_methods.get(&(id, method_sym)))
        .flatten()
        .filter_map(|cid| index.callables.get(cid.idx()))
        .filter(|method| !method.has_body && !method.is_static);
    let (Some(sam), None) = (abstract_methods.next(), abstract_methods.next()) else {
        return None;
    };
    if !sam.type_params.is_empty() {
        return None;
    }
    let raw = sam
        .param_types
        .get(usize::try_from(param_index).ok()?)?
        .clone();
    let params: Vec<String> = decl
        .type_params
        .iter()
        .map(|param| type_param_name(param).to_owned())
        .collect();
    let args: Vec<(FileId, String)> = written_type_args(file_id, fi)
        .into_iter()
        .map(|(arg_file, arg)| (arg_file, wildcard_bound(&arg).to_owned()))
        .collect();
    let found = match substitute_type_params(&raw, sam.file_id, &params, &args) {
        Substitution::Declared(text) => (sam.file_id, text.to_owned()),
        Substitution::Argument(arg_file, text) => (arg_file, text.to_owned()),
        Substitution::Container(_, _) => return None,
    };
    (!mentions_type_param(&found.1, &params)).then_some(found)
}

/// [`lambda_param_type`] for a lambda passed to library method `method` on `receiver`: the
/// longest prefix of `receiver` with a declared or returned library type, and the library
/// steps after it, go to the adapter.
fn library_call_param(
    index: &Workspace,
    registry: &Registry,
    scope: (FileId, Option<CallableId>, Span),
    receiver: &str,
    (method, arg_count, arg_index): (&str, u32, u32),
    param_index: u32,
    depth: u8,
) -> Option<(FileId, String)> {
    let (file_id, _, _) = scope;
    let adapter = index
        .files
        .get(file_id.idx())
        .and_then(|file| registry.by_id(file.language_id))?;
    let chain_parts = split_chain(receiver);
    let parts = chain_parts.as_slice();
    for split in (1..=parts.len()).rev() {
        let prefix = parts.get(..split)?.join(".");
        let next = depth.saturating_add(1);
        let Some((decl_file, text)) = declared_type_text(index, registry, scope, &prefix, next)
            .or_else(|| returned_type_text(index, registry, scope, (&prefix, 0), next))
        else {
            continue;
        };
        // A workspace type whose step did not resolve, or a type the workspace cannot place,
        // leaves the chain untyped.
        if !matches!(
            classify_type_expr(index, registry, decl_file, &text),
            ResolvedType::External {
                is_stdlib: _,
                origin: _,
                member: _
            } | ResolvedType::Builtin
        ) {
            return None;
        }
        let steps: Vec<&str> = parts.get(split..)?.iter().map(|step| step.trim()).collect();
        return adapter
            .library_lambda_param(
                LambdaTarget::LibraryCall {
                    receiver_type: &text,
                    steps: &steps,
                    method,
                    arg_count,
                    arg_index,
                },
                param_index,
            )
            .map(|found| (decl_file, found));
    }
    None
}

/// The type of a value that is `first` or `second` at run time (`p or default()`): the one
/// type when they agree, else a [`ResolvedType::Union`] of the workspace and external types
/// among them, with an [`ResolvedType::Unknown`] member standing for an alternative the
/// workspace cannot type, so that no member's method is certain.
fn either_type(first: ResolvedType, second: ResolvedType) -> ResolvedType {
    if first == second {
        return first;
    }
    let mut members: Vec<ResolvedType> = Vec::new();
    let mut untyped = false;
    for alternative in [first, second] {
        let flattened = match alternative {
            ResolvedType::Union(inner) => inner,
            other @ (ResolvedType::Internal(_)
            | ResolvedType::Package(_)
            | ResolvedType::External {
                is_stdlib: _,
                origin: _,
                member: _,
            }
            | ResolvedType::Builtin
            | ResolvedType::InterfaceLiteral(_)
            | ResolvedType::Unknown) => vec![other],
        };
        for member in flattened {
            if matches!(
                member,
                ResolvedType::Internal(_)
                    | ResolvedType::External {
                        is_stdlib: _,
                        origin: _,
                        member: _
                    }
            ) {
                if !members.contains(&member) {
                    members.push(member);
                }
            } else {
                untyped = true;
            }
        }
    }
    if members.is_empty() {
        return ResolvedType::Unknown;
    }
    if untyped {
        members.push(ResolvedType::Unknown);
    }
    ResolvedType::Union(members)
}

/// `var.get()` on a Python `ContextVar[T]` returns the `T` the variable holds. With a default
/// (`var.get(fallback)`) it may return the default instead, so `T` is only one alternative;
/// `get(None)` adds nothing a method can be called on.
fn context_var_value(
    index: &Workspace,
    registry: &Registry,
    scope: (FileId, Option<CallableId>, Span),
    (recv, method, call): (&str, &str, &str),
    depth: u8,
) -> Option<ResolvedType> {
    if method != "get" || file_language(index, scope.0) != Some("python") {
        return None;
    }
    let (decl_file, declared) = declared_type_text(index, registry, scope, recv, depth)?;
    let raw = declared.trim();
    let open = raw.find('[')?;
    let held = raw.strip_suffix(']')?.get(open.saturating_add(1)..)?;
    if normalize_type_name(raw.get(..open)?) != "ContextVar" || count_top_level(held, ',') != 1 {
        return None;
    }
    let value = classify_type_expr(index, registry, decl_file, held.trim());
    let args = call
        .get(trailing_call_open(call)?.saturating_add(1)..)?
        .strip_suffix(')')?;
    Some(match args.trim() {
        "" | "None" => value,
        _ => either_type(value, ResolvedType::Unknown),
    })
}

/// Collects workspace trait (interface) `TypeId`s in scope at `file_id` (declared in the file
/// or brought in by its imports, including single-hop glob imports).
fn rust_in_scope_trait_ids(index: &Workspace, file_id: FileId) -> BTreeSet<TypeId> {
    let mut trait_ids: BTreeSet<TypeId> = BTreeSet::new();
    let Some(file) = index.files.get(file_id.idx()) else {
        return trait_ids;
    };
    for &tid in index.types_in_file(file_id) {
        if index
            .types
            .get(tid.idx())
            .is_some_and(|decl| decl.kind == TypeKind::Interface)
        {
            let _: bool = trait_ids.insert(tid);
        }
    }
    for (imp_idx, imp) in file.imports.iter().enumerate() {
        if imp.is_glob {
            if let ImportTarget::File(target) = index.import_target(file_id, imp_idx) {
                for &tid in index.types_in_file(target) {
                    if index
                        .types
                        .get(tid.idx())
                        .is_some_and(|decl| decl.kind == TypeKind::Interface)
                    {
                        let _: bool = trait_ids.insert(tid);
                    }
                }
            }
        } else {
            let local = imp
                .alias
                .as_deref()
                .or(imp.symbol.as_deref())
                .unwrap_or(imp.path.as_str());
            if let TypeLookup::Found(ids) = index.lookup_type(file_id, local) {
                for id in ids {
                    if index
                        .types
                        .get(id.idx())
                        .is_some_and(|decl| decl.kind == TypeKind::Interface)
                    {
                        let _: bool = trait_ids.insert(id);
                    }
                }
            }
        }
    }
    trait_ids
}

/// Returns whether `trait_id` is in scope at `file_id` (declared in `file_id`, imported
/// directly or cross-crate, or re-exported through a single-hop glob import).
fn rust_in_scope_blanket_traits(
    index: &Workspace,
    file_id: FileId,
    candidates: &[(TypeId, ResolvedType)],
) -> BTreeSet<TypeId> {
    let mut in_scope: BTreeSet<TypeId> = BTreeSet::new();
    let Some(file) = index.files.get(file_id.idx()) else {
        return in_scope;
    };
    let is_candidate = |tid: TypeId| candidates.iter().any(|(cand, _)| *cand == tid);
    for &tid in index.types_in_file(file_id) {
        if is_candidate(tid) {
            let _: bool = in_scope.insert(tid);
        }
    }
    for (imp_idx, imp) in file.imports.iter().enumerate() {
        if imp.is_glob {
            if let ImportTarget::File(target) = index.import_target(file_id, imp_idx) {
                for &tid in index.types_in_file(target) {
                    if is_candidate(tid) {
                        let _: bool = in_scope.insert(tid);
                    }
                }
                if let Some(target_file) = index.files.get(target.idx()) {
                    for (sub_idx, sub_imp) in target_file.imports.iter().enumerate() {
                        if !sub_imp.is_glob && index.import_visible(file_id, target, sub_idx) {
                            let local = sub_imp
                                .alias
                                .as_deref()
                                .or(sub_imp.symbol.as_deref())
                                .unwrap_or(sub_imp.path.as_str());
                            if let TypeLookup::Found(ids) = index.lookup_type(target, local) {
                                for id in ids {
                                    if is_candidate(id) {
                                        let _: bool = in_scope.insert(id);
                                    }
                                }
                            } else {
                                let sym = sub_imp.symbol.as_deref().unwrap_or(local);
                                if let Some(ids) = index.types_named(sym) {
                                    for &id in ids {
                                        if is_candidate(id) {
                                            let _: bool = in_scope.insert(id);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        } else {
            let local = imp
                .alias
                .as_deref()
                .or(imp.symbol.as_deref())
                .unwrap_or(imp.path.as_str());
            if let TypeLookup::Found(ids) = index.lookup_type(file_id, local) {
                for id in ids {
                    if is_candidate(id) {
                        let _: bool = in_scope.insert(id);
                    }
                }
            } else {
                let sym = imp.symbol.as_deref().unwrap_or(local);
                if let Some(ids) = index.types_named(sym) {
                    for &id in ids {
                        if is_candidate(id) {
                            let _: bool = in_scope.insert(id);
                        }
                    }
                }
            }
        }
    }
    in_scope
}

/// Resolves a unique return type from `(trait_id, resolved_type)` candidates produced by
/// stdlib blanket traits: requires the matching blanket trait to be in scope at `file_id`,
/// and returns `None` if multiple in-scope blanket traits disagree on the return type.
fn disambiguate_blanket_returns(
    index: &Workspace,
    file_id: FileId,
    candidates: Vec<(TypeId, ResolvedType)>,
) -> Option<ResolvedType> {
    if candidates.is_empty() {
        return None;
    }
    let in_scope = rust_in_scope_blanket_traits(index, file_id, &candidates);
    let mut scoped: Option<ResolvedType> = None;
    for (tid, ty) in candidates {
        if !in_scope.contains(&tid) {
            continue;
        }
        if let Some(prev) = &scoped {
            if *prev != ty {
                return None;
            }
        } else {
            scoped = Some(ty);
        }
    }
    scoped
}

/// Resolves the return type of a Rust method call `recv.m()` on a stdlib wrapper type
/// (`Arc<T>`, `Rc<T>`, `Box<T>`, `Pin<T>`, `Option<T>`, `Result<T, E>`) whose inner type
/// `owner` did not declare `method_name`, by checking workspace blanket impls recorded under
/// `index.stdlib_blankets_of(wrapper)` and instantiating `Self` and wrapper type arguments.
fn rust_wrapper_blanket_return(
    index: &Workspace,
    registry: &Registry,
    (file_id, enclosing_callable, call_span): (FileId, Option<CallableId>, Span),
    inner: &InternalType,
    (prefix, method_name, arity, return_index): (&str, &str, Option<u32>, usize),
    call_type_args: &[(FileId, String)],
) -> Option<ResolvedType> {
    let mut wrapper_names: Vec<String> = inner.wrappers.clone();
    if let Some((_, raw_wrap)) = declared_type_text(
        index,
        registry,
        (file_id, enclosing_callable, call_span),
        &format!("{prefix}#wrapper"),
        0,
    ) && !wrapper_names.contains(&raw_wrap)
    {
        wrapper_names.push(raw_wrap);
    }
    if wrapper_names.is_empty() {
        return None;
    }
    let owner_file = inner
        .ids
        .first()
        .and_then(|id| index.types.get(id.idx()))
        .map_or(file_id, |decl| decl.file_id);
    let inner_type_str = if inner.type_args.is_empty() {
        inner.name.clone()
    } else {
        let joined: Vec<&str> = inner
            .type_args
            .iter()
            .map(|(_, arg)| arg.as_str())
            .collect();
        format!("{}<{}>", inner.name, joined.join(", "))
    };
    for wrapper in &wrapper_names {
        let traits = index.stdlib_blankets_of(wrapper);
        if traits.is_empty() {
            continue;
        }
        let mut candidates: Vec<(TypeId, ResolvedType)> = Vec::new();
        for &trait_id in traits {
            let Some(trait_decl) = index.types.get(trait_id.idx()) else {
                continue;
            };
            let Some((ret_file, ret)) = method_return_with_args(
                index,
                (&trait_decl.name, &[trait_id]),
                method_name,
                arity,
                return_index,
                !call_type_args.is_empty(),
            ) else {
                continue;
            };
            let resolved = if clean_type_path(&ret) == "Self" {
                ResolvedType::Internal(Box::new(inner.clone()))
            } else {
                let mut params: Vec<String> = Vec::new();
                let mut args: Vec<(FileId, String)> = Vec::new();
                if ret.contains("Self") {
                    params.push("Self".to_owned());
                    args.push((owner_file, format!("{wrapper}<{inner_type_str}>")));
                }
                if let [only_param] = trait_decl.type_params.as_slice() {
                    params.push(type_param_name(only_param).to_owned());
                    args.push((owner_file, inner_type_str.clone()));
                }
                let m_params = method_type_params(index, &[trait_id], method_name, arity);
                if !m_params.is_empty() {
                    if call_type_args.is_empty() {
                        params.extend(m_params);
                    } else {
                        while args.len() < params.len() {
                            args.push((ret_file, String::new()));
                        }
                        params.extend(m_params);
                        args.extend(call_type_args.iter().cloned());
                    }
                }
                instantiate(index, registry, ret_file, &ret, (&params, &args))
            };
            if resolved != ResolvedType::Unknown {
                candidates.push((trait_id, resolved));
            }
        }
        if let Some(chosen) = disambiguate_blanket_returns(index, file_id, candidates) {
            return Some(chosen);
        }
    }
    None
}

/// Resolves the return type of a Rust method call `recv.m()` on an external stdlib receiver
/// (`Option<T>`, `Result<T, E>`, `Arc<T>`, `Vec<T>`, `slice`, etc.) via workspace blanket impls
/// recorded under `index.stdlib_blankets_of(short_origin)`.
fn rust_external_stdlib_blanket_return(
    index: &Workspace,
    registry: &Registry,
    (file_id, enclosing_callable, call_span): (FileId, Option<CallableId>, Span),
    (origin, member, is_stdlib): (&str, Option<&str>, bool),
    (prefix, method_name, arity, return_index): (&str, &str, Option<u32>, usize),
    call_type_args: &[(FileId, String)],
) -> Option<ResolvedType> {
    let short_origin = origin.rsplit(['.', ':']).next().unwrap_or(origin);
    let traits = index.stdlib_blankets_of(short_origin);
    if traits.is_empty() {
        return None;
    }
    let elem_info = declared_type_text(
        index,
        registry,
        (file_id, enclosing_callable, call_span),
        &format!("{prefix}#elem"),
        0,
    );
    let mut candidates: Vec<(TypeId, ResolvedType)> = Vec::new();
    for &trait_id in traits {
        let Some(trait_decl) = index.types.get(trait_id.idx()) else {
            continue;
        };
        let Some((ret_file, ret)) = method_return_with_args(
            index,
            (&trait_decl.name, &[trait_id]),
            method_name,
            arity,
            return_index,
            !call_type_args.is_empty(),
        ) else {
            continue;
        };
        let ret_clean = clean_type_path(&ret);
        let ret_param = ret_clean.strip_suffix("#generic").unwrap_or(&ret_clean);
        let resolved = if ret_clean == "Self" {
            ResolvedType::External {
                is_stdlib,
                origin: origin.to_owned(),
                member: member.map(str::to_owned),
            }
        } else if elem_info.is_none()
            && let [only_param] = trait_decl.type_params.as_slice()
            && ret_param == type_param_name(only_param)
        {
            resolve_rust_peeled_prefix(
                index,
                registry,
                (file_id, enclosing_callable, call_span),
                prefix,
                0,
            )
            .unwrap_or(ResolvedType::Unknown)
        } else {
            let mut params: Vec<String> = Vec::new();
            let mut args: Vec<(FileId, String)> = Vec::new();
            if let Some((elem_file, elem_ty)) = &elem_info
                && let [only_param] = trait_decl.type_params.as_slice()
            {
                params.push(type_param_name(only_param).to_owned());
                args.push((*elem_file, elem_ty.clone()));
            }
            let m_params = method_type_params(index, &[trait_id], method_name, arity);
            if !m_params.is_empty() {
                if call_type_args.is_empty() {
                    params.extend(m_params);
                } else {
                    while args.len() < params.len() {
                        args.push((ret_file, String::new()));
                    }
                    params.extend(m_params);
                    args.extend(call_type_args.iter().cloned());
                }
            }
            instantiate(index, registry, ret_file, &ret, (&params, &args))
        };
        if resolved != ResolvedType::Unknown {
            candidates.push((trait_id, resolved));
        }
    }
    disambiguate_blanket_returns(index, file_id, candidates)
}

/// Returns whether `rel_path` is a package/module entry file whose imports re-export symbols
/// for its enclosing directory (e.g. `__init__.py`, `index.ts`, `mod.rs`, `lib.rs`).
fn is_package_entry_file(rel_path: &str) -> bool {
    let base = rel_path.rsplit('/').next().unwrap_or(rel_path);
    matches!(
        base,
        "__init__.py"
            | "__init__.pyi"
            | "index.ts"
            | "index.tsx"
            | "index.mts"
            | "index.js"
            | "index.jsx"
            | "index.mjs"
            | "mod.rs"
            | "lib.rs"
    )
}

/// Resolves the return type of a free function `name` in package `scope`, following module
/// re-export imports (`from .other import f`, `export { f as g } from './other'`, glob
/// re-exports) and module-level function aliases up to `depth < 4`.
fn package_function_return(
    index: &Workspace,
    registry: &Registry,
    scope: &str,
    name: &str,
    return_index: usize,
    call_type_args: &[(FileId, String)],
    depth: u8,
) -> Option<ResolvedType> {
    let callable = package_function_decl(index, scope, name, return_index, depth)?;
    let ret = callable.return_types.get(return_index)?;
    Some(instantiate(
        index,
        registry,
        callable.file_id,
        ret,
        (&callable.type_params, call_type_args),
    ))
}

/// The free function `name` of package `scope` that declares a `return_index`th return type,
/// found as [`package_function_return`] finds it (re-exports and aliases followed).
fn package_function_decl<'idx>(
    index: &'idx Workspace,
    scope: &str,
    name: &str,
    return_index: usize,
    depth: u8,
) -> Option<&'idx IndexedCallable> {
    for cid in index.scope_callables_named(scope, name) {
        if let Some(callable) = index.callables.get(cid.idx())
            && callable.owner_type.is_none()
            && callable.return_types.get(return_index).is_some()
        {
            return Some(callable);
        }
    }
    if depth >= 4 {
        return None;
    }
    let scope_files: Vec<FileId> = index.file_by_path(scope).map_or_else(
        || {
            index
                .files_in_dir(scope)
                .iter()
                .copied()
                .filter(|fid| {
                    index
                        .files
                        .get(fid.idx())
                        .is_some_and(|file| is_package_entry_file(&file.rel_path))
                })
                .collect()
        },
        |exact| vec![exact],
    );
    for scope_file in scope_files {
        let Some(file) = index.files.get(scope_file.idx()) else {
            continue;
        };
        for binding in index.file_bindings_named(scope_file, name) {
            if binding.enclosing_callable.is_none()
                && let BindingSource::FunctionValue { target } = &binding.source
                && target != name
                && let Some(ret) = package_function_decl(
                    index,
                    &file.rel_path,
                    target,
                    return_index,
                    depth.saturating_add(1),
                )
            {
                return Some(ret);
            }
        }
        // Pass 1: explicit named re-export (`from .other import orig as name` / `export { orig as name }`).
        // Pass 2: glob re-export (`from .other import *` / `export * from './other'`).
        for pass_glob in [false, true] {
            for (import_idx, import) in file.imports.iter().enumerate() {
                if import.is_glob != pass_glob {
                    continue;
                }
                let target_name = if import.is_glob {
                    name
                } else if import.alias.as_deref().or(import.symbol.as_deref()) == Some(name) {
                    import.symbol.as_deref().unwrap_or(name)
                } else {
                    continue;
                };
                let target = index.import_target_ref(scope_file, import_idx).map_or_else(
                    || Cow::Owned(index.import_target(scope_file, import_idx)),
                    Cow::Borrowed,
                );
                let next_scope: Option<&str> = match target.as_ref() {
                    ImportTarget::File(target_id) if *target_id != scope_file => index
                        .files
                        .get(target_id.idx())
                        .map(|target_file| target_file.rel_path.as_str()),
                    ImportTarget::Dir(target_dir) if target_dir.as_str() != scope => {
                        Some(target_dir.as_str())
                    }
                    ImportTarget::File(_) | ImportTarget::Dir(_) | ImportTarget::External => None,
                };
                if let Some(next) = next_scope
                    && let Some(ret) = package_function_decl(
                        index,
                        next,
                        target_name,
                        return_index,
                        depth.saturating_add(1),
                    )
                {
                    return Some(ret);
                }
            }
        }
    }
    None
}

/// Resolves the return type of `ExternalType::trait_method(..)` in Rust when a unique
/// workspace trait in scope at `file_id` declares `method_name` with a concrete return type
/// (e.g. `TcpListener::as_ref(val)?` via `AsRefSteelVal::as_ref -> Result<SRef<Self>>`).
fn rust_in_scope_trait_return(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    method_name: &str,
    return_index: usize,
) -> Option<ResolvedType> {
    let trait_ids = rust_in_scope_trait_ids(index, file_id);
    let mut found_ret: Option<(FileId, String)> = None;
    for tid in trait_ids {
        let MethodLookup::Found(methods) = index.find_type_methods(&[tid], method_name, 0) else {
            continue;
        };
        for cid in methods {
            let Some(callable) = index.callables.get(cid.idx()) else {
                continue;
            };
            let Some(ret) = callable.return_types.get(return_index) else {
                continue;
            };
            if ret.is_empty() || ret == "#unknown" || ret == "Self" || ret.ends_with("#generic") {
                continue;
            }
            let ret_base = ret.split('<').next().unwrap_or(ret);
            let is_unsubstituted_param = callable
                .type_params
                .iter()
                .any(|tp| type_param_name(tp) == ret_base)
                || index.types.get(tid.idx()).is_some_and(|decl| {
                    decl.type_params
                        .iter()
                        .any(|tp| type_param_name(tp) == ret_base)
                });
            if is_unsubstituted_param {
                continue;
            }
            if let Some((_, prev)) = &found_ret {
                if prev != ret {
                    return None;
                }
            } else {
                found_ret = Some((callable.file_id, ret.clone()));
            }
        }
    }
    let (ret_file, ret_text) = found_ret?;
    let resolved = instantiate(index, registry, ret_file, &ret_text, (&[], &[]));
    (resolved != ResolvedType::Unknown).then_some(resolved)
}

/// Resolves the return type of a call expression string like `"NewServer()"` or
/// `"sorted_set.NewSortedSetFn[types.ClassName](nil)"`.
#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    clippy::cognitive_complexity,
    reason = "threading index, registry, scope context, expression, return index, and depth; one arm per kind of receiver"
)]
fn resolve_call_segment(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    enclosing_callable: Option<CallableId>,
    call_span: Span,
    expr: &str,
    return_index: usize,
    depth: u8,
) -> Option<ResolvedType> {
    if !expr.ends_with(')') {
        return None;
    }
    // A chain written across lines with comments between its links (`New(). // base\n
    // With("a")`) is the same chain without them.
    if let Some(uncommented) = strip_code_comments(expr) {
        return resolve_call_segment(
            index,
            registry,
            file_id,
            enclosing_callable,
            call_span,
            &uncommented,
            return_index,
            depth,
        );
    }
    let callee_part = expr.get(..trailing_call_open(expr)?)?.trim();
    // `(*windowsext.SymbolicLinkReparseBuffer)(ptr)`
    // (`pkg/filesystem/local_directory_windows.go`): a conversion to the parenthesized type.
    if let Some(inner) = callee_part
        .strip_prefix('(')
        .and_then(|rest| rest.strip_suffix(')'))
    {
        let named = inner.trim().trim_start_matches('*').trim();
        if !named.is_empty()
            && named.split('.').all(|seg| {
                !seg.is_empty() && seg.chars().all(|ch| ch.is_alphanumeric() || ch == '_')
            })
        {
            // A conversion to an imported package's type (`(http.HandlerFunc)(f)`) has that
            // type too.
            return conversion_type(index, file_id, named).or_else(|| {
                Some(classify_type_expr(index, registry, file_id, named)).filter(|resolved| {
                    matches!(
                        resolved,
                        ResolvedType::External {
                            is_stdlib: _,
                            origin: _,
                            member: _
                        }
                    )
                })
            });
        }
    }
    let (callee_without_args, called_member) = split_member_type_args(callee_part);
    let call_type_args = written_type_args(file_id, called_member);

    if let Some((prefix, method_name, is_path)) = split_last_member(callee_without_args) {
        let recv = resolve_chain(
            index,
            registry,
            file_id,
            enclosing_callable,
            call_span,
            prefix,
            is_path,
            depth.saturating_add(1),
        );
        // A generated function of a module outside the workspace (Go `userpb.NewFooClient`;
        // a checked-in `.pb.go` package is workspace code and typed as such).
        if matches!(
            recv,
            ResolvedType::External {
                is_stdlib: _,
                origin: _,
                member: _
            }
        ) && let Some(generated) =
            generated_function_return(index, registry, file_id, callee_without_args)
        {
            return Some(generated);
        }
        // A library call whose result the adapter knows (`fs::read_to_string(p)?` is a
        // `String`, `s.split(',')` yields `str`s).
        if let Some(known) =
            external_member_return(index, registry, file_id, &recv, (method_name, return_index))
        {
            return Some(known);
        }
        // `Util.checkNotNull(r, "r")`, `Objects.requireNonNull(r)`: a generic identity hands
        // back its argument, so the call has the argument's type.
        if return_index == 0
            && let Some(passed) = identity_return(
                (index, registry),
                (file_id, call_span),
                &recv,
                (prefix, method_name),
            )
        {
            return Some(passed);
        }
        // Rust fallible extension-trait combinators (`expr.context("...")?`,
        // `expr.buck_error_context("...")?`, `opt.internal_error("...")?`): preserve the
        // receiver's unwrapped value type rather than returning the trait's unsubstituted `T`.
        if !is_path
            && file_language(index, file_id) == Some("rust")
            && is_fallible_identity_ext_method(index, method_name, call_arg_count(expr))
        {
            if let ResolvedType::Internal(inner) = &recv
                && !matches!(inner.name.as_str(), "Result" | "Option")
            {
                return Some(recv);
            }
            if prefix.ends_with(')')
                && let Some(peeled) = resolve_call_segment(
                    index,
                    registry,
                    file_id,
                    enclosing_callable,
                    call_span,
                    prefix,
                    1,
                    depth.saturating_add(1),
                )
                && matches!(peeled, ResolvedType::Internal(_) | ResolvedType::Union(_))
            {
                return Some(peeled);
            }
            let elem_ty = resolve_chain(
                index,
                registry,
                file_id,
                enclosing_callable,
                call_span,
                &format!("{prefix}#elem"),
                false,
                depth.saturating_add(1),
            );
            if matches!(elem_ty, ResolvedType::Internal(_) | ResolvedType::Union(_)) {
                return Some(elem_ty);
            }
        }
        let internal_return = |owner: &str,
                               owner_type_args: Vec<(FileId, String)>,
                               owner_wrappers: &[String],
                               ids: &[TypeId]| {
            if index.is_generated_reference(file_id, ids) {
                return generated_member_return(
                    index,
                    registry,
                    file_id,
                    (owner, ids),
                    method_name,
                    return_index,
                );
            }
            let owner_params = if owner_type_args.is_empty() {
                Vec::new()
            } else {
                owner_type_params(index, owner, ids)
            };
            let arity = call_arg_count(expr);
            let Some((ret_file, ret)) = method_return_with_args(
                index,
                (owner, ids),
                method_name,
                arity,
                return_index,
                !call_type_args.is_empty(),
            )
            .or_else(|| {
                in_scope_rust_trait_method_return(
                    index,
                    file_id,
                    method_name,
                    arity,
                    return_index,
                    !call_type_args.is_empty(),
                )
            }) else {
                // `backend, _, name, err := bq.getBackend(ctx, n)`: a function-typed field.
                if let Some((ret_file, ret, owned)) =
                    field_func_return(index, (owner, ids), method_name, file_id, return_index)
                {
                    let field_params: &[String] = if owned { &owner_params } else { &[] };
                    let field_args: &[(FileId, String)] =
                        if owned { &owner_type_args } else { &[] };
                    return Some(instantiate(
                        index,
                        registry,
                        ret_file,
                        &ret,
                        (field_params, field_args),
                    ));
                }
                if matches!(method_name, "first" | "last" | "pop" | "get" | "get_mut")
                    && let Some((elem_file, elem_ty)) =
                        owner_field(index, owner, ids, "#elem", file_id)
                {
                    return Some(instantiate(
                        index,
                        registry,
                        elem_file,
                        &elem_ty,
                        (&owner_params, &owner_type_args),
                    ));
                }
                // Generic deref / type-parameter supertype (`Gc<Lambda>.captures()[i]`,
                // `Guard<Builder>.spawn()?`): check substituted bases for the method return.
                if depth < 4 && !owner_type_args.is_empty() {
                    for base in substituted_embedded_bases(index, registry, ids, &owner_type_args) {
                        let base_params = if base.type_args.is_empty() {
                            Vec::new()
                        } else {
                            owner_type_params(index, &base.name, &base.ids)
                        };
                        if let Some((ret_file, ret)) = method_return(
                            index,
                            (&base.name, &base.ids),
                            method_name,
                            arity,
                            return_index,
                        ) {
                            if clean_type_path(&ret) == "Self" {
                                return Some(ResolvedType::Internal(Box::new(base)));
                            }
                            let (mut params, mut args) = promoted_type_context(
                                index,
                                &base.ids,
                                (&base_params, &base.type_args),
                                PromotedMember::Method(method_name),
                                0,
                            )
                            .unwrap_or((base_params, base.type_args));
                            if ret.contains("Self")
                                && !params.iter().any(|param| param == "Self")
                                && let Some(base_decl) =
                                    base.ids.first().and_then(|id| index.types.get(id.idx()))
                            {
                                params.push("Self".to_owned());
                                args.push((base_decl.file_id, base_decl.name.clone()));
                            }
                            if !call_type_args.is_empty() {
                                params.extend(method_type_params(
                                    index,
                                    &base.ids,
                                    method_name,
                                    arity,
                                ));
                                args.extend(call_type_args.iter().cloned());
                            }
                            return Some(instantiate(
                                index,
                                registry,
                                ret_file,
                                &ret,
                                (&params, &args),
                            ));
                        }
                    }
                }
                return None;
            };
            if clean_type_path(&ret) == "Self" {
                return Some(ResolvedType::Internal(Box::new(InternalType {
                    name: owner.to_owned(),
                    ids: ids.to_vec(),
                    type_args: owner_type_args,
                    wrappers: owner_wrappers.to_vec(),
                    generated_member: None,
                })));
            }
            let (mut params, mut args) = promoted_type_context(
                index,
                ids,
                (&owner_params, &owner_type_args),
                PromotedMember::Method(method_name),
                0,
            )
            .unwrap_or((owner_params, owner_type_args));
            if args.is_empty()
                && file_language(index, file_id) == Some("rust")
                && let [only_param] = owner_type_params(index, owner, ids).as_slice()
            {
                let ret_clean = clean_type_path(&ret);
                let ret_param = ret_clean.strip_suffix("#generic").unwrap_or(&ret_clean);
                if ret_param == type_param_name(only_param)
                    && let Some(unwrapped) = resolve_rust_peeled_prefix(
                        index,
                        registry,
                        (file_id, enclosing_callable, call_span),
                        prefix,
                        depth,
                    )
                {
                    return Some(unwrapped);
                }
            }
            if ret.contains("Self")
                && !params.iter().any(|param| param == "Self")
                && let Some(owner_decl) = ids.first().and_then(|id| index.types.get(id.idx()))
            {
                params.push("Self".to_owned());
                args.push((owner_decl.file_id, owner_decl.name.clone()));
            }
            let method_params = method_type_params(index, ids, method_name, arity);
            if !method_params.is_empty() {
                if call_type_args.is_empty() {
                    params.extend(method_params);
                } else {
                    while args.len() < params.len() {
                        args.push((ret_file, String::new()));
                    }
                    params.extend(method_params);
                    args.extend(call_type_args.iter().cloned());
                }
            }
            let result = instantiate(index, registry, ret_file, &ret, (&params, &args));
            if return_index == 2
                && file_language(index, file_id) == Some("rust")
                && let ResolvedType::Internal(inner) = &result
                && let Some((elem_file, elem_ty)) =
                    owner_field(index, &inner.name, &inner.ids, "#elem", file_id)
            {
                let elem_params = if inner.type_args.is_empty() {
                    Vec::new()
                } else {
                    owner_type_params(index, &inner.name, &inner.ids)
                };
                let unwrapped = instantiate(
                    index,
                    registry,
                    elem_file,
                    &elem_ty,
                    (&elem_params, &inner.type_args),
                );
                if unwrapped != ResolvedType::Unknown {
                    return Some(unwrapped);
                }
            }
            Some(result)
        };
        // `x = self.table.get("k")` on stdlib/external collections: what the collection holds.
        // For workspace `Internal` types, try their own declared method return type first
        // (`CellResolver::get(&self, cell) -> Result<&CellInstance>`).
        if !matches!(recv, ResolvedType::Internal(_))
            && let Some(element) = accessed_element(
                (index, registry),
                (file_id, enclosing_callable, call_span),
                (&recv, prefix, method_name),
                is_path,
                depth,
            )
        {
            return Some(element);
        }
        return match recv {
            ResolvedType::Internal(inner) => {
                if let Some(rpc_method) = inner.generated_member.as_deref()
                    && index.is_generated_reference(file_id, &inner.ids)
                    && let Some(ret) = generated_multicallable_return(
                        index,
                        registry,
                        file_id,
                        &inner.ids,
                        rpc_method,
                        method_name,
                        return_index,
                    )
                {
                    return Some(ret);
                }
                internal_return(
                    &inner.name,
                    inner.type_args.clone(),
                    &inner.wrappers,
                    &inner.ids,
                )
                .or_else(|| {
                    if !is_path && file_language(index, file_id) == Some("rust") {
                        rust_wrapper_blanket_return(
                            index,
                            registry,
                            (file_id, enclosing_callable, call_span),
                            &inner,
                            (prefix, method_name, call_arg_count(expr), return_index),
                            &call_type_args,
                        )
                    } else {
                        None
                    }
                })
                .or_else(|| {
                    inherited_external_self_return(
                        (index, registry),
                        file_id,
                        &inner,
                        (method_name, return_index),
                    )
                })
                .or_else(|| {
                    let binding = find_binding_in_scope(
                        index,
                        file_id,
                        enclosing_callable,
                        call_span,
                        prefix,
                    )?;
                    for bound in binding.bounds() {
                        if let TypeLookup::Found(bound_ids) =
                            index.lookup_type(binding.file_id, bound)
                            && let Some(found) = internal_return(bound, Vec::new(), &[], &bound_ids)
                        {
                            return Some(found);
                        }
                    }
                    None
                })
                .or_else(|| {
                    accessed_element(
                        (index, registry),
                        (file_id, enclosing_callable, call_span),
                        (
                            &ResolvedType::Internal(Box::new(InternalType {
                                name: inner.name,
                                type_args: Vec::new(),
                                ids: inner.ids,
                                wrappers: Vec::new(),
                                generated_member: None,
                            })),
                            prefix,
                            method_name,
                        ),
                        is_path,
                        depth,
                    )
                })
            }
            // `prompt = self.prompt.copy()` on a `str | Text` receiver: what each workspace
            // member's method returns, an alternative it cannot type standing for the rest.
            ResolvedType::Union(members) => members
                .into_iter()
                .map(|member| match member {
                    ResolvedType::Internal(inner) => {
                        let InternalType {
                            name: owner,
                            type_args: owner_type_args,
                            ids,
                            wrappers: _,
                            generated_member: _,
                        } = *inner;
                        internal_return(&owner, owner_type_args, &[], &ids)
                            .unwrap_or(ResolvedType::Unknown)
                    }
                    ResolvedType::Package(_)
                    | ResolvedType::External {
                        is_stdlib: _,
                        origin: _,
                        member: _,
                    }
                    | ResolvedType::Union(_)
                    | ResolvedType::Builtin
                    | ResolvedType::InterfaceLiteral(_)
                    | ResolvedType::Unknown => ResolvedType::Unknown,
                })
                .reduce(either_type)
                .filter(|returned| *returned != ResolvedType::Unknown),
            ResolvedType::Package(dir) => {
                if let Some(ret) = package_function_return(
                    index,
                    registry,
                    &dir,
                    method_name,
                    return_index,
                    &call_type_args,
                    0,
                ) {
                    return Some(ret);
                }
                if depth < 8
                    && let Some(binding) = scope_global_binding(index, &dir, method_name)
                    && !binding.name.starts_with('{')
                    && let Some(ret) = global_binding_call_return(
                        index,
                        registry,
                        binding,
                        (expr, method_name),
                        return_index,
                        depth,
                    )
                {
                    return Some(ret);
                }
                conversion_type(index, file_id, callee_without_args)
            }
            // What an external method returns is not known to the workspace, except when a
            // stdlib blanket impl or unique in-scope workspace trait declares that method
            // (e.g. `TcpListener::as_ref` via `AsRefSteelVal::as_ref -> Result<SRef<Self>>`).
            ResolvedType::External {
                is_stdlib,
                origin,
                member,
            } => {
                if let Some(value) = context_var_value(
                    index,
                    registry,
                    (file_id, enclosing_callable, call_span),
                    (prefix, method_name, expr),
                    depth,
                ) {
                    return Some(value);
                }
                if file_language(index, file_id) == Some("rust") {
                    if !is_path
                        && let Some(ret) = rust_external_stdlib_blanket_return(
                            index,
                            registry,
                            (file_id, enclosing_callable, call_span),
                            (&origin, member.as_deref(), is_stdlib),
                            (prefix, method_name, call_arg_count(expr), return_index),
                            &call_type_args,
                        )
                    {
                        return Some(ret);
                    }
                    if let Some(ret) = rust_in_scope_trait_return(
                        index,
                        registry,
                        file_id,
                        method_name,
                        return_index,
                    ) {
                        return Some(ret);
                    }
                }
                let receiver = ResolvedType::External {
                    is_stdlib,
                    origin,
                    member,
                };
                // A constructor of an external type, called by its path (`Parser::new()`,
                // `HashMap::with_capacity(n)`, `T::default()`), makes a value of that type.
                if is_path
                    && return_index == 0
                    && matches!(
                        receiver,
                        ResolvedType::External {
                            is_stdlib: _,
                            origin: _,
                            member: Some(_),
                        }
                    )
                    && matches!(method_name, "new" | "default" | "with_capacity")
                {
                    return Some(receiver);
                }
                // A library method whose result the adapter knows (Python `__enter__` of a
                // session or file hands out the manager itself).
                if file_language(index, file_id) != Some("rust")
                    && let Some(known) = external_member_return(
                        index,
                        registry,
                        file_id,
                        &receiver,
                        (method_name, return_index),
                    )
                {
                    return Some(known);
                }
                // A class of the module, called, constructs an instance of it
                // (`requests.Session()`).
                if return_index == 0
                    && matches!(
                        receiver,
                        ResolvedType::External {
                            is_stdlib: _,
                            origin: _,
                            member: None,
                        }
                    )
                    && constructs_by_name(index, registry, file_id, method_name)
                {
                    return Some(external_member(&receiver, method_name));
                }
                Some(ResolvedType::Unknown)
            }
            // A listed method of an anonymous interface returns what it declares.
            ResolvedType::InterfaceLiteral(literal) => {
                let InterfaceLiteralType {
                    file_id: literal_file,
                    methods,
                } = *literal;
                Some(methods.iter().find(|sig| sig.name == method_name).map_or(
                    ResolvedType::Builtin,
                    |sig| {
                        sig.return_types
                            .get(return_index)
                            .map_or(ResolvedType::Unknown, |ret| {
                                classify_type_expr(index, registry, literal_file, ret)
                            })
                    },
                ))
            }
            ResolvedType::Builtin => Some(ResolvedType::Builtin),
            ResolvedType::Unknown if is_path => {
                conversion_type(index, file_id, callee_without_args)
            }
            ResolvedType::Unknown => None,
        };
    }

    if let Some(bound) = bound_method_return(
        index,
        registry,
        (file_id, enclosing_callable, call_span),
        (expr, callee_without_args),
        return_index,
        depth,
    ) {
        return Some(bound);
    }

    bare_callee_return(
        index,
        registry,
        file_id,
        callee_without_args,
        return_index,
        &call_type_args,
    )
    .or_else(|| {
        global_function_value_return(
            index,
            registry,
            (file_id, enclosing_callable, call_span),
            (expr, callee_without_args),
            return_index,
            depth,
        )
    })
    .or_else(|| {
        returned_function_value_return(
            index,
            registry,
            (file_id, enclosing_callable, call_span),
            callee_without_args,
            return_index,
        )
    })
    .or_else(|| {
        // A call of an imported external function the adapter types (Python
        // `defaultdict(list)` after `from collections import defaultdict`), or of an imported
        // external class, which constructs an instance of it (`Path("a")` after
        // `from pathlib import Path`).
        if return_index != 0
            || !callee_without_args
                .chars()
                .all(|ch| ch.is_alphanumeric() || ch == '_')
        {
            return None;
        }
        let imported = resolve_chain(
            index,
            registry,
            file_id,
            enclosing_callable,
            call_span,
            callee_without_args,
            false,
            depth.saturating_add(1),
        );
        // A global function of the runtime (TS/JS `fetch(url)`, `String(x)`), named by itself:
        // the adapter types its result as the member of that name of the global.
        if let ResolvedType::External {
            is_stdlib: true,
            origin,
            member: None,
        } = &imported
            && origin == callee_without_args
        {
            return external_member_return(
                index,
                registry,
                file_id,
                &imported,
                (callee_without_args, 0),
            );
        }
        let ResolvedType::External {
            is_stdlib,
            origin,
            member: Some(name),
        } = &imported
        else {
            return None;
        };
        let module = ResolvedType::External {
            is_stdlib: *is_stdlib,
            origin: origin.clone(),
            member: None,
        };
        if !name.contains('.')
            && let Some(known) =
                external_member_return(index, registry, file_id, &module, (name.as_str(), 0))
        {
            return Some(known);
        }
        constructs_by_name(index, registry, file_id, callee_without_args).then_some(imported)
    })
}

/// What `method`, declared by no workspace type of `inner`'s hierarchy but inherited from
/// an external base (Python `class Session(contextlib.AbstractContextManager)` and
/// `with Session() as s`), returns when the adapter says the base's method hands back the
/// receiver itself ([`Adapter::external_member_return`] `"Self"`, the `__enter__`
/// convention): the workspace type `inner`, not the base. `None` otherwise.
fn inherited_external_self_return(
    (index, registry): (&Workspace, &Registry),
    file_id: FileId,
    inner: &InternalType,
    (method, return_index): (&str, usize),
) -> Option<ResolvedType> {
    let adapter = index
        .files
        .get(file_id.idx())
        .and_then(|file| registry.by_id(file.language_id));
    let MethodLookup::ExternalEmbed {
        import_path,
        type_name,
    } = adapter.map_or_else(
        || index.find_type_methods(&inner.ids, method, 0),
        |lang| {
            index.find_type_methods_matching(&inner.ids, method, 0, &|base, meth| {
                lang.external_base_member(base, meth)
            })
        },
    )
    else {
        return None;
    };
    let is_stdlib = adapter.is_some_and(|lang| lang.is_stdlib_import(&import_path));
    let cleaned = clean_type_path(&type_name);
    let base = ResolvedType::External {
        is_stdlib,
        origin: import_path,
        member: Some(cleaned.rsplit('.').next().unwrap_or(&cleaned).to_owned()),
    };
    let returned = external_member_return(index, registry, file_id, &base, (method, return_index))?;
    (returned == base).then(|| ResolvedType::Internal(Box::new(inner.clone())))
}

/// Whether calling `name` (a plain capitalized identifier) constructs an instance of the
/// class it names, in the language of `file_id` ([`Adapter::capitalized_calls_construct`]).
fn constructs_by_name(index: &Workspace, registry: &Registry, file_id: FileId, name: &str) -> bool {
    name.chars().next().is_some_and(char::is_uppercase)
        && name.chars().all(|ch| ch.is_alphanumeric() || ch == '_')
        && index
            .files
            .get(file_id.idx())
            .and_then(|file| registry.by_id(file.language_id))
            .is_some_and(Adapter::capitalized_calls_construct)
}

/// Resolves a call `expr` through a [`BindingSource::FunctionValue`] target (a workspace
/// function, method, or class constructor).
fn function_value_call_return(
    index: &Workspace,
    registry: &Registry,
    binding: &IndexedBinding,
    (expr, callee, target): (&str, &str, &str),
    return_index: usize,
    depth: u8,
) -> Option<ResolvedType> {
    if target == "<closure>" || depth >= 8 || target == callee {
        return None;
    }
    let args = expr.get(trailing_call_open(expr)?..)?;
    if let Some(resolved) = resolve_call_segment(
        index,
        registry,
        binding.file_id,
        binding.enclosing_callable,
        binding.span,
        &format!("{target}{args}"),
        return_index,
        depth.saturating_add(1),
    ) && resolved != ResolvedType::Unknown
    {
        return Some(resolved);
    }
    if return_index == 0
        && !matches!(
            index.lookup_type(binding.file_id, target),
            TypeLookup::NotFound
        )
    {
        let ty = classify_type_expr(index, registry, binding.file_id, target);
        if ty != ResolvedType::Unknown {
            return Some(ty);
        }
    }
    None
}

/// What a bare call `get_style(s)` returns when a local binds the callee to a method read
/// off a value (`get_style = console.get_style`): that of `console.get_style(s)`, unknown
/// when that is not typed, since the local shadows any function of the name.
fn bound_method_return(
    index: &Workspace,
    registry: &Registry,
    (file_id, enclosing_callable, call_span): (FileId, Option<CallableId>, Span),
    (expr, callee): (&str, &str),
    return_index: usize,
    depth: u8,
) -> Option<ResolvedType> {
    let binding = find_binding_in_scope(index, file_id, enclosing_callable, call_span, callee)
        .filter(|binding| binding.enclosing_callable.is_some())?;
    match &binding.source {
        BindingSource::ExplicitType { type_name } => func_type_return(type_name, return_index)
            .map(|ret| classify_type_expr(index, registry, binding.file_id, ret)),
        BindingSource::FunctionValue { target } => function_value_call_return(
            index,
            registry,
            binding,
            (expr, callee, target),
            return_index,
            depth,
        ),
        BindingSource::FieldAccess { expr: bound } => {
            let args = expr.get(trailing_call_open(expr)?..)?;
            Some(
                resolve_call_segment(
                    index,
                    registry,
                    binding.file_id,
                    binding.enclosing_callable,
                    binding.span,
                    &format!("{bound}{args}"),
                    return_index,
                    depth.saturating_add(1),
                )
                .unwrap_or(ResolvedType::Unknown),
            )
        }
        BindingSource::CallReturn {
            expr: _,
            return_index: _,
        }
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
    }
}

/// Resolves a call `expr` on a package-level variable `binding` named `callee`: the result
/// its declared function type states (`var Make func() *Thing`), or that of the function or
/// method it is bound to (`var Make = lib.NewThing`).
fn global_binding_call_return(
    index: &Workspace,
    registry: &Registry,
    binding: &IndexedBinding,
    (expr, callee): (&str, &str),
    return_index: usize,
    depth: u8,
) -> Option<ResolvedType> {
    match &binding.source {
        BindingSource::ExplicitType { type_name } => func_type_return(type_name, return_index)
            .map(|ret| classify_type_expr(index, registry, binding.file_id, ret)),
        BindingSource::FunctionValue { target } => function_value_call_return(
            index,
            registry,
            binding,
            (expr, callee, target),
            return_index,
            depth,
        ),
        BindingSource::FieldAccess { expr: target }
            if target != "<closure>" && depth < 8 && target != callee =>
        {
            let args = expr.get(trailing_call_open(expr)?..)?;
            resolve_call_segment(
                index,
                registry,
                binding.file_id,
                None,
                binding.span,
                &format!("{target}{args}"),
                return_index,
                depth.saturating_add(1),
            )
        }
        BindingSource::CallReturn {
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
    }
}

/// What a bare call `f(..)` returns when no function is named `f` and `f` is a package-level
/// variable holding a function: the result its declared function type states (`var Make
/// func() *Thing`), or that of the function or method it is bound to (`var Make =
/// lib.NewThing`).
/// `None` for a local, or any other value.
fn global_function_value_return(
    index: &Workspace,
    registry: &Registry,
    (file_id, enclosing_callable, call_span): (FileId, Option<CallableId>, Span),
    (expr, callee): (&str, &str),
    return_index: usize,
    depth: u8,
) -> Option<ResolvedType> {
    let binding = find_binding_in_scope(index, file_id, enclosing_callable, call_span, callee)
        .filter(|binding| binding.enclosing_callable.is_none())?;
    global_binding_call_return(
        index,
        registry,
        binding,
        (expr, callee),
        return_index,
        depth,
    )
}

/// What a bare call `f(..)` through a value returns when that value is a function another
/// function of the same file returned: `const ky = createInstance(); ky(url)` (or `ky`
/// imported from that module, through its `export default ky`) runs the function
/// `createInstance` returns ([`hir::Callable::returned_values`]), so the call has that
/// function's declared result. `None` unless every returned function names one result.
fn returned_function_value_return(
    index: &Workspace,
    registry: &Registry,
    (file_id, enclosing_callable, call_span): (FileId, Option<CallableId>, Span),
    callee: &str,
    return_index: usize,
) -> Option<ResolvedType> {
    if !callee
        .chars()
        .all(|ch| ch.is_alphanumeric() || ch == '_' || ch == '$')
    {
        return None;
    }
    let mut binding = find_binding_in_scope(index, file_id, enclosing_callable, call_span, callee)
        .or_else(|| imported_global_binding(index, file_id, callee))?;
    for _ in 0_u8..4 {
        match &binding.source {
            BindingSource::Alias { target } if binding.enclosing_callable.is_none() => {
                binding = index
                    .file_bindings_named(binding.file_id, target)
                    .filter(|next| next.enclosing_callable.is_none())
                    .last()?;
            }
            BindingSource::CallReturn {
                expr,
                return_index: made_slot,
            } => {
                let maker_name = expr.trim().strip_suffix(')')?.split_once('(')?.0.trim();
                let mut agreed: Option<ResolvedType> = None;
                for &maker_id in index.file_callables_named(binding.file_id, maker_name) {
                    let maker = index.callables.get(maker_id.idx())?;
                    if maker.owner_type.is_some() {
                        return None;
                    }
                    let mut named_any = false;
                    for returned in &maker.returned_values {
                        if returned.return_index.unwrap_or(0) != *made_slot {
                            continue;
                        }
                        let (None, Some(name)) = (&returned.qualifier, &returned.name) else {
                            return None;
                        };
                        for &fn_id in index.file_callables_named(maker.file_id, name) {
                            let returned_fn = index.callables.get(fn_id.idx())?;
                            let ret = returned_fn.return_types.get(return_index)?;
                            let ty = classify_type_expr(index, registry, returned_fn.file_id, ret);
                            if agreed.as_ref().is_some_and(|prev| *prev != ty) {
                                return None;
                            }
                            agreed = Some(ty);
                            named_any = true;
                        }
                    }
                    if !named_any {
                        return None;
                    }
                }
                return agreed;
            }
            BindingSource::ExplicitType { type_name: _ }
            | BindingSource::Alias { target: _ }
            | BindingSource::FieldAccess { expr: _ }
            | BindingSource::CollectionElem { collection: _ }
            | BindingSource::CollectionKey { collection: _ }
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
            } => return None,
        }
    }
    None
}

/// What a bare call `f(..)` returns: an imported function's result, else that of a function
/// of the caller's directory (a method only where bare calls have an implicit receiver), else the type a conversion `T(x)` names.
#[expect(
    clippy::too_many_lines,
    reason = "sequential bare callee lookup: macros, imports, local scope, conversions, global values"
)]
fn bare_callee_return(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    callee_without_args: &str,
    return_index: usize,
    call_type_args: &[(FileId, String)],
) -> Option<ResolvedType> {
    if let Some(macro_name) = callee_without_args.strip_prefix("#macro_") {
        let lookup_name = format!("{macro_name}!");
        let mut agreed: Option<ResolvedType> = None;
        for &cid in index.callables_named(&lookup_name).into_iter().flatten() {
            let Some(callable) = index.callables.get(cid.idx()) else {
                continue;
            };
            if callable.kind != CallableKind::Macro {
                continue;
            }
            let Some(ret) = callable.return_types.get(return_index) else {
                continue;
            };
            let resolved = classify_type_expr(index, registry, callable.file_id, ret);
            if matches!(resolved, ResolvedType::Internal(_)) {
                match &agreed {
                    None => agreed = Some(resolved),
                    Some(prev) if *prev == resolved => {}
                    Some(_) => return None,
                }
            }
        }
        return agreed;
    }
    if let Some(imported) = imported_function_return(
        index,
        registry,
        file_id,
        callee_without_args,
        return_index,
        call_type_args,
    ) {
        return Some(imported);
    }
    let dir = index
        .files
        .get(file_id.idx())
        .map(|file| file.dir_path.as_str())?;
    // A bare call names a method only through an implicit receiver (Java's `this`); in Go
    // `NewWriter()` never runs a method `(*T).NewWriter` of the same directory.
    let methods_too = index
        .files
        .get(file_id.idx())
        .and_then(|file| registry.by_id(file.language_id))
        .is_none_or(Adapter::implicit_self_bare_calls);
    for cid in index
        .file_callables_named(file_id, callee_without_args)
        .iter()
        .copied()
        .chain(index.dir_callables_named(dir, callee_without_args))
    {
        if let Some(callable) = index.callables.get(cid.idx())
            && (methods_too || callable.owner_type.is_none())
            && let Some(ret) = callable.return_types.get(return_index)
        {
            return Some(instantiate(
                index,
                registry,
                callable.file_id,
                ret,
                (&callable.type_params, call_type_args),
            ));
        }
    }
    if index
        .files
        .get(file_id.idx())
        .and_then(|file| registry.by_id(file.language_id))
        .is_some_and(Adapter::bare_calls_search_imported_files)
        && let Some(found) = included_callee_return(
            index,
            registry,
            file_id,
            callee_without_args,
            return_index,
            call_type_args,
        )
    {
        return Some(found);
    }
    if let Some((declaring_path, symbol)) = global_value_name(index, file_id, callee_without_args)
        && let Some(declaring_file) = index.file_by_path(&declaring_path)
    {
        let mut agreed: Option<ResolvedType> = None;
        for &cid in index.file_callables_named(declaring_file, &symbol) {
            let Some(callable) = index.callables.get(cid.idx()) else {
                continue;
            };
            if callable.owner_type.is_some() {
                continue;
            }
            let Some(ret) = callable.return_types.get(return_index) else {
                continue;
            };
            let resolved = instantiate(
                index,
                registry,
                callable.file_id,
                ret,
                (&callable.type_params, call_type_args),
            );
            if resolved != ResolvedType::Unknown {
                match &agreed {
                    None => agreed = Some(resolved),
                    Some(prev) if *prev == resolved => {}
                    Some(_) => {
                        agreed = None;
                        break;
                    }
                }
            }
        }
        if agreed.is_some() {
            return agreed;
        }
    }
    conversion_type(index, file_id, callee_without_args)
}

/// Searches transitively `#include`d files (up to 4 hops) for a free function named `callee`
/// and instantiates its `return_index` return type.
fn included_callee_return(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    callee: &str,
    return_index: usize,
    call_type_args: &[(FileId, String)],
) -> Option<ResolvedType> {
    let mut visited: FxHashSet<FileId> = FxHashSet::default();
    let _: bool = visited.insert(file_id);
    let mut frontier: Vec<FileId> = vec![file_id];
    for _ in 0..4_u8 {
        let mut next_frontier = Vec::new();
        for cur in frontier {
            let Some(cur_file) = index.files.get(cur.idx()) else {
                continue;
            };
            for (import_idx, import) in cur_file.imports.iter().enumerate() {
                if import.symbol.is_some() || import.alias.is_some() || import.is_glob {
                    continue;
                }
                if let ImportTarget::File(target) = index.import_target(cur, import_idx)
                    && visited.insert(target)
                {
                    for &cid in index.file_callables_named(target, callee) {
                        if let Some(callable) = index.callables.get(cid.idx())
                            && callable.owner_type.is_none()
                            && let Some(ret) = callable.return_types.get(return_index)
                        {
                            return Some(instantiate(
                                index,
                                registry,
                                callable.file_id,
                                ret,
                                (&callable.type_params, call_type_args),
                            ));
                        }
                    }
                    next_frontier.push(target);
                }
            }
        }
        if next_frontier.is_empty() {
            break;
        }
        frontier = next_frontier;
    }
    None
}

/// What a bare call of a function the file imports by name returns (`use crate::a::make;`
/// or `from m import make`, then `make()`). The import is authoritative: when the scope it
/// names offers several free functions of that name whose results differ, the result is
/// [`ResolvedType::Unknown`]. `None` when `callee` is not an imported workspace function.
#[expect(
    clippy::too_many_lines,
    reason = "checks direct imported callables, disambiguates overloads, and falls back to re-export chains"
)]
fn imported_function_return(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    callee: &str,
    return_index: usize,
    call_type_args: &[(FileId, String)],
) -> Option<ResolvedType> {
    let import = index
        .find_import(file_id, callee)
        .and_then(|import_idx| index.files.get(file_id.idx())?.imports.get(import_idx))?;
    let symbol = import.symbol.as_deref()?;
    let Some((ResolvedType::Package(scope), resolved_symbol)) =
        match_file_import_with_symbol(index, registry, file_id, callee)
    else {
        return None;
    };
    let effective_symbol = resolved_symbol.as_deref().unwrap_or(symbol);
    let mut found: Option<(FileId, &str, &[String])> = None;
    let mut resolved_found: Option<ResolvedType> = None;
    for cid in index.scope_callables_named(&scope, effective_symbol) {
        let Some(callable) = index.callables.get(cid.idx()) else {
            continue;
        };
        if callable.owner_type.is_some() {
            continue;
        }
        let Some(ret) = callable.return_types.get(return_index) else {
            continue;
        };
        match found {
            None => found = Some((callable.file_id, ret.as_str(), &callable.type_params)),
            Some((_, seen, _)) if seen == ret.as_str() => {}
            Some((prev_file, prev_ret, prev_params)) => {
                let prev_resolved = resolved_found.get_or_insert_with(|| {
                    instantiate(
                        index,
                        registry,
                        prev_file,
                        prev_ret,
                        (prev_params, call_type_args),
                    )
                });
                let cur_resolved = instantiate(
                    index,
                    registry,
                    callable.file_id,
                    ret.as_str(),
                    (&callable.type_params, call_type_args),
                );
                if *prev_resolved != cur_resolved {
                    fn stdlib_wrapper_origin(ty: &ResolvedType) -> Option<&str> {
                        match ty {
                            ResolvedType::External {
                                is_stdlib: true,
                                origin,
                                member: _,
                            } if matches!(origin.as_str(), "Result" | "Option") => {
                                Some(origin.as_str())
                            }
                            ResolvedType::Internal(inner) => inner
                                .wrappers
                                .iter()
                                .find(|wrap| matches!(wrap.as_str(), "Result" | "Option"))
                                .map(String::as_str),
                            ResolvedType::Package(_)
                            | ResolvedType::External {
                                is_stdlib: _,
                                origin: _,
                                member: _,
                            }
                            | ResolvedType::Union(_)
                            | ResolvedType::Builtin
                            | ResolvedType::InterfaceLiteral(_)
                            | ResolvedType::Unknown => None,
                        }
                    }
                    if let (Some(prev_origin), Some(cur_origin)) = (
                        stdlib_wrapper_origin(prev_resolved),
                        stdlib_wrapper_origin(&cur_resolved),
                    ) && prev_origin == cur_origin
                    {
                        *prev_resolved = ResolvedType::External {
                            is_stdlib: true,
                            origin: prev_origin.to_owned(),
                            member: None,
                        };
                    } else {
                        return Some(ResolvedType::Unknown);
                    }
                }
            }
        }
    }
    if let Some(resolved) = resolved_found {
        return Some(resolved);
    }
    let Some((ret_file, ret, type_params)) = found else {
        return package_function_return(
            index,
            registry,
            &scope,
            effective_symbol,
            return_index,
            call_type_args,
            1,
        );
    };
    Some(instantiate(
        index,
        registry,
        ret_file,
        ret,
        (type_params, call_type_args),
    ))
}

/// Whether `step`, a path step, is a segment (not a call) of the external module or type
/// `current`: `Error` in `io::Error::new`, `File` in `fs::File::open`.
fn external_path_segment(current: &ResolvedType, step: &str) -> bool {
    matches!(
        current,
        ResolvedType::External {
            is_stdlib: _,
            origin: _,
            member: _,
        }
    ) && !step.contains(['(', '[', '<'])
}

/// Whether `step`, a path step, calls a constructor of the external type `current`
/// (`Parser::new()`, `HashMap::with_capacity(n)`, `T::default()`): its value is of that type.
fn external_path_constructor(current: &ResolvedType, step: &str) -> bool {
    matches!(
        current,
        ResolvedType::External {
            is_stdlib: _,
            origin: _,
            member: Some(_),
        }
    ) && step
        .split_once('(')
        .is_some_and(|(name, _)| matches!(trim_fast(name), "new" | "default" | "with_capacity"))
}

/// The value one step (`field`, `method(..)`) reaches from the external value `current`:
/// the type the adapter gives that member ([`Adapter::external_member_return`], a call's
/// result or a field's or package variable's type), else, for a field step on a module (an
/// origin without a member path) of a language whose module members may be modules
/// ([`Adapter::external_module_members_are_namespaces`], Python `os.path`), that member named
/// by its path ([`external_member`]). Anything else, a method's result or a field of a value,
/// is [`ResolvedType::Unknown`]: an external boundary id names a real module, type or
/// function (`ext::<module>.<Type>.<method>`), never an access path such as
/// `re.compile.match` or `net/http.Request.URL.Query`.
fn external_step(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    current: &ResolvedType,
    step: &str,
) -> ResolvedType {
    let ResolvedType::External {
        is_stdlib: _,
        origin: _,
        member,
    } = current
    else {
        return ResolvedType::Unknown;
    };
    let name = trim_fast(step.split(['(', '<', '[']).next().unwrap_or(step));
    if let Some(known) = external_member_return(index, registry, file_id, current, (name, 0)) {
        return known;
    }
    let namespaces = index
        .files
        .get(file_id.idx())
        .and_then(|file| registry.by_id(file.language_id))
        .is_none_or(Adapter::external_module_members_are_namespaces);
    if step.contains('(') || member.is_some() || !namespaces {
        return ResolvedType::Unknown;
    }
    external_member(current, step)
}

/// Byte offset of the `(` opening the argument list that ends `expr` (`a.b(x).c(y)` -> the
/// `(` before `y`), or `None` if `expr` does not end with a call.
pub(crate) fn trailing_call_open(expr: &str) -> Option<usize> {
    let mut depth: u32 = 0;
    for (idx, byte) in expr.bytes().enumerate().rev() {
        match byte {
            b')' => depth = depth.saturating_add(1),
            b'(' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(idx);
                }
            }
            _ => {}
        }
    }
    None
}

/// The index groups after a call's argument list: `[0]` in `(a, b)[0]`, or `None` when
/// nothing but index groups follows the arguments.
fn trailing_index_after_call(rest: &str) -> Option<&str> {
    let mut depth: u32 = 0;
    for (idx, byte) in rest.bytes().enumerate() {
        match byte {
            b'(' => depth = depth.saturating_add(1),
            b')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    let suffix = rest.get(idx.saturating_add(1)..)?.trim_start();
                    return suffix.starts_with('[').then_some(suffix);
                }
            }
            _ => {}
        }
    }
    None
}

/// Splits `recv.member` / `Path::member` at the last top-level separator, returning
/// `(prefix, member, separator_is_path)`, each without the whitespace around the separator (a
/// chain split across lines: `New().\n\tWith("a")`).
fn split_last_member(callee: &str) -> Option<(&str, &str, bool)> {
    let mut depth: u32 = 0;
    let bytes = callee.as_bytes();
    for (idx, byte) in bytes.iter().copied().enumerate().rev() {
        match byte {
            b')' | b']' | b'>' => depth = depth.saturating_add(1),
            b'(' | b'[' | b'<' => depth = depth.saturating_sub(1),
            b'.' if depth == 0 => {
                return Some((
                    trim_fast(callee.get(..idx)?),
                    trim_fast(callee.get(idx.saturating_add(1)..)?),
                    false,
                ));
            }
            b':' if depth == 0 && idx > 0 && bytes.get(idx.saturating_sub(1)) == Some(&b':') => {
                return Some((
                    trim_fast(callee.get(..idx.saturating_sub(1))?),
                    trim_fast(callee.get(idx.saturating_add(1)..)?),
                    true,
                ));
            }
            _ => {}
        }
    }
    None
}

/// `expr` without its `//` line and `/* */` block comments (outside string literals), or
/// `None` when it has none.
fn strip_code_comments(expr: &str) -> Option<String> {
    if !expr.contains("//") && !expr.contains("/*") {
        return None;
    }
    let mut out = String::with_capacity(expr.len());
    let mut chars = expr.chars().peekable();
    let mut quote: Option<char> = None;
    let mut stripped = false;
    while let Some(ch) = chars.next() {
        if let Some(open) = quote {
            out.push(ch);
            if ch == '\\' && open != '`' {
                if let Some(escaped) = chars.next() {
                    out.push(escaped);
                }
            } else if ch == open {
                quote = None;
            } else {
                // Any other character of the literal is kept as it is.
            }
            continue;
        }
        match (ch, chars.peek().copied()) {
            ('"' | '`' | '\'', _) => {
                quote = Some(ch);
                out.push(ch);
            }
            ('/', Some('/')) => {
                stripped = true;
                for skipped in chars.by_ref() {
                    if skipped == '\n' {
                        out.push('\n');
                        break;
                    }
                }
            }
            ('/', Some('*')) => {
                stripped = true;
                let _: Option<char> = chars.next();
                let mut prev = ' ';
                for skipped in chars.by_ref() {
                    if prev == '*' && skipped == '/' {
                        break;
                    }
                    prev = skipped;
                }
                out.push(' ');
            }
            _ => out.push(ch),
        }
    }
    stripped.then_some(out)
}

/// Splits a callee (`w.Sub[l].Iter`, `NewSet[T]`, `iter.collect::<Vec<_>>`) into itself
/// without its trailing type arguments, and those arguments as written. Only a balanced
/// bracket group ending the callee is type arguments: an index earlier in the chain
/// (`Sub[l]`) stays for [`resolve_chain`].
pub(crate) fn split_member_type_args(callee: &str) -> (&str, &str) {
    let bytes = callee.as_bytes();
    let mut depth: u32 = 0;
    let mut args_open = None;
    for (idx, byte) in bytes.iter().copied().enumerate().rev() {
        match byte {
            b']' => depth = depth.saturating_add(1),
            b'>' if bytes.get(idx.saturating_sub(1)) != Some(&b'=') => {
                depth = depth.saturating_add(1);
            }
            b'[' | b'<' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    args_open = Some(idx);
                    break;
                }
            }
            _ if depth == 0 => break,
            _ => {}
        }
    }
    let Some(open) = args_open else {
        return (callee, "");
    };
    let before = callee.get(..open).unwrap_or(callee).trim_end();
    let base = before.strip_suffix("::").unwrap_or(before).trim_end();
    (base, callee.get(open..).unwrap_or_default())
}

/// Returns the internal type named by a conversion callee (`T(x)`, `pkg.T(x)`), if any.
pub(crate) fn conversion_type(
    index: &Workspace,
    file_id: FileId,
    callee: &str,
) -> Option<ResolvedType> {
    match index.lookup_type(file_id, callee) {
        TypeLookup::Found(ids) => Some(ResolvedType::internal(
            normalize_type_name(callee).to_owned(),
            Vec::new(),
            ids,
        )),
        TypeLookup::External { import_path: _ } | TypeLookup::NotFound => None,
    }
}

/// Checks if `name` matches an import alias or package basename in `file_id`.
pub(crate) fn match_file_import(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    name: &str,
) -> Option<ResolvedType> {
    match_file_import_at_with_symbol(index, registry, file_id, name, 0).map(|(ty, _)| ty)
}

/// [`match_file_import`] also returning the renamed target symbol when following barrel
/// re-exports (`export { orig as alias } from './target'`).
fn match_file_import_with_symbol(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    name: &str,
) -> Option<(ResolvedType, Option<String>)> {
    match_file_import_at_with_symbol(index, registry, file_id, name, 0)
}

/// [`match_file_import_with_symbol`] with a re-export chain depth.
fn match_file_import_at_with_symbol(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    name: &str,
    depth: u8,
) -> Option<(ResolvedType, Option<String>)> {
    if depth > 4 {
        return None;
    }
    let Some(first_idx) = index.find_import(file_id, name) else {
        let loaded = loaded_submodule_import(index, file_id, name)?;
        return match index.import_target(file_id, loaded) {
            ImportTarget::Dir(dir) => Some((ResolvedType::Package(dir), None)),
            ImportTarget::File(target) => index
                .files
                .get(target.idx())
                .map(|target_file| (ResolvedType::Package(target_file.rel_path.clone()), None)),
            ImportTarget::External => None,
        };
    };
    let first = match_import_at_with_symbol(index, registry, file_id, first_idx, name, depth);
    if file_language(index, file_id) == Some("rust") {
        // In Rust, mutually-exclusive `#[cfg(...)]` `pub use` re-exports in the same file may
        // bind the same name to different workspace types (`#[cfg(feature = "a")] pub use a::T;`
        // and `#[cfg(not(feature = "a"))] pub use b::T;`). Merge all public internal targets so
        // static analysis considers every cfg branch as a possible target without leaking
        // private inline-`mod` `use` items.
        if let Some(file) = index.files.get(file_id.idx()) {
            let first_is_pub = file
                .imports
                .get(first_idx)
                .is_some_and(|import| !import.is_private);
            let mut merged: Option<(InternalType, Option<String>)> = match &first {
                Some((ResolvedType::Internal(inner), sym)) => {
                    Some(((**inner).clone(), sym.clone()))
                }
                _ => None,
            };
            if first_is_pub || merged.is_none() {
                for (import_idx, import) in file
                    .imports
                    .iter()
                    .enumerate()
                    .skip(first_idx.saturating_add(1))
                {
                    if !import.is_glob
                        && (!import.is_private || merged.is_none())
                        && import.alias.as_deref().or(import.symbol.as_deref()) == Some(name)
                        && let Some((ResolvedType::Internal(extra), extra_sym)) =
                            match_import_at_with_symbol(
                                index, registry, file_id, import_idx, name, depth,
                            )
                    {
                        if let Some((ref mut base, _)) = merged {
                            for id in extra.ids {
                                if !base.ids.contains(&id) {
                                    base.ids.push(id);
                                }
                            }
                        } else {
                            merged = Some((*extra, extra_sym));
                            if !first_is_pub {
                                break;
                            }
                        }
                    }
                }
            }
            if let Some((inner, sym)) = merged {
                return Some((ResolvedType::Internal(Box::new(inner)), sym));
            }
        }
        return first;
    }
    if matches!(first, Some((ResolvedType::Internal(_), _))) {
        return first;
    }
    // A file may re-export both a derive macro and a trait under the same name
    // (`pub use foo_derive::Bar; pub use crate::bar::Bar;`); prefer an internal type.
    if let Some(file) = index.files.get(file_id.idx()) {
        for (import_idx, import) in file
            .imports
            .iter()
            .enumerate()
            .skip(first_idx.saturating_add(1))
        {
            if !import.is_glob
                && import.alias.as_deref().or(import.symbol.as_deref()) == Some(name)
                && let Some(resolved @ (ResolvedType::Internal(_), _)) =
                    match_import_at_with_symbol(index, registry, file_id, import_idx, name, depth)
            {
                return Some(resolved);
            }
        }
    }
    first
}

/// For `pkg.exceptions` in `pkg/utils.py` (`raise
/// pkg.exceptions.AppError(..)`): the file has a plain `import pkg`, and
/// its own `from pkg.exceptions import ..` loads that submodule, which makes it the
/// package's `exceptions` attribute. Returns the index of an import of the module `name` that
/// the same file makes (`from name import X`), when its first segment is bound by a plain
/// `import`. A module that is only imported elsewhere binds nothing.
fn loaded_submodule_import(index: &Workspace, file_id: FileId, name: &str) -> Option<usize> {
    let (head, _) = name.split_once('.')?;
    let file = index.files.get(file_id.idx())?;
    let head_import = file.imports.get(index.find_import(file_id, head)?)?;
    if head_import.path != head || head_import.symbol.is_some() || head_import.alias.is_some() {
        return None;
    }
    let loaded = file.imports.iter().position(|import| import.path == name)?;
    Some(loaded)
}

/// What the import `import_idx` of `file_id`, binding `name`, reaches ([`match_file_import`]
/// for one given import, such as a function-local one), also returning the target symbol name
/// after following barrel re-export alias renames (`export { orig as alias } from './target'`).
pub(crate) fn match_import_at_with_symbol(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    import_idx: usize,
    name: &str,
    depth: u8,
) -> Option<(ResolvedType, Option<String>)> {
    let file = index.files.get(file_id.idx())?;
    let adapter = registry.by_id(file.language_id);
    let import = file.imports.get(import_idx)?;
    // The file the import reaches only as the one enclosing an inline module it names.
    let mut enclosing = None;
    let resolved_target = index.import_target_ref(file_id, import_idx).map_or_else(
        || Cow::Owned(index.import_target(file_id, import_idx)),
        Cow::Borrowed,
    );
    let scope: &str = match resolved_target.as_ref() {
        ImportTarget::Dir(dir) => dir.as_str(),
        &ImportTarget::File(target) => {
            if !index.import_names_file(file_id, import_idx, target) {
                enclosing = Some(target);
            }
            index
                .files
                .get(target.idx())
                .map_or("", |target_file| target_file.rel_path.as_str())
        }
        ImportTarget::External => {
            let generated = index.lookup_generated(file_id, name);
            if !generated.is_empty() {
                return Some((
                    ResolvedType::internal(
                        normalize_type_name(name).to_owned(),
                        Vec::new(),
                        generated,
                    ),
                    None,
                ));
            }
            if index.workspace_package_dir(file_id, &import.path).is_some() {
                // A package laid out under a workspace source root is workspace code.
                return None;
            }
            return member_or_external_import(index, registry, file_id, (import, adapter), depth);
        }
    };
    if let Some(symbol) = import.symbol.as_deref() {
        // A module importing a name from itself (`from . import impl` in a package's own
        // `__init__.py`) binds nothing of that name before the import does: it names the
        // submodule, which looking the name up in the module again would never reach.
        if matches!(resolved_target.as_ref(), &ImportTarget::File(target) if target == file_id)
            && let Some(submodule) =
                adapter.and_then(|lang| own_submodule(index, lang, file_id, &import.path, symbol))
        {
            return Some((ResolvedType::Package(submodule), None));
        }
        if let Some((bound, inner_sym)) = inline_module_type(index, scope, &import.path, symbol)
            .map(|ty| (ty, None))
            .or_else(|| {
                // `crate::lib::std::convert::Into` reaches `lib.rs` only as the file enclosing an
                // inline module: what that file binds or re-exports is not the module's.
                enclosing.map_or_else(
                    || {
                        imported_symbol_type_with_symbol(
                            index, registry, file_id, scope, symbol, depth,
                        )
                    },
                    |target| {
                        enclosed_declared_type(index, target, scope, symbol)
                            .or_else(|| {
                                // Inline module re-export (`pub mod plumbing { pub use crate::x::T; }`
                                // in `lib.rs`): follow only public re-exports visible to `file_id`.
                                index
                                    .find_reexport(file_id, target, symbol)
                                    .and_then(|_| {
                                        match_file_import_at_with_symbol(
                                            index,
                                            registry,
                                            target,
                                            symbol,
                                            depth.saturating_add(1),
                                        )
                                        .map(|(ty, _)| ty)
                                    })
                                    .filter(|resolved| {
                                        matches!(resolved, ResolvedType::Internal(_))
                                    })
                            })
                            .map(|ty| (ty, None))
                    },
                )
            })
        {
            return Some((bound, inner_sym.or_else(|| Some(symbol.to_owned()))));
        }
        // A workspace module that declares no such item but includes generated code
        // (`mod pb { tonic::include_proto!("user.v1"); }` then `use crate::pb::User`).
        let generated = index.lookup_generated(file_id, name);
        if !generated.is_empty() {
            return Some((
                ResolvedType::internal(normalize_type_name(name).to_owned(), Vec::new(), generated),
                None,
            ));
        }
        return Some((
            ResolvedType::Package(scope.to_owned()),
            Some(symbol.to_owned()),
        ));
    }
    Some((ResolvedType::Package(scope.to_owned()), None))
}

/// The workspace file the module path `spec`, written in `file_id`, names: the first of the
/// adapter's candidates for it that is indexed.
fn module_spec_file(
    index: &Workspace,
    adapter: &dyn Adapter,
    file_id: FileId,
    spec: &str,
) -> Option<FileId> {
    let importer = index.files.get(file_id.idx())?;
    adapter
        .resolve_import_candidates(&importer.rel_path, spec)
        .iter()
        .find_map(|candidate| index.file_by_path(candidate))
}

/// What an import of `file_id` that reaches no workspace file or package names. A module
/// path through a workspace module that is no file of its own (`pkg.sub.engine`) is what the
/// parent module binds under that name ([`module_member_binding`]), never a library
/// boundary; any other is the library boundary of its path (`use std::collections::HashMap`,
/// `from requests import Session`, Starlark `load(.., "paths")`), with the item the import
/// names inside its module.
fn member_or_external_import(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    (import, adapter): (&Import, Option<&dyn Adapter>),
    depth: u8,
) -> Option<(ResolvedType, Option<String>)> {
    if import.symbol.is_none()
        && !import.is_glob
        && let Some(bound) = module_member_binding(index, registry, file_id, &import.path, depth)
    {
        return bound;
    }
    let is_stdlib = adapter.is_some_and(|lang| lang.is_stdlib_import(&import.path));
    let member = import.symbol.clone().filter(|_| !import.is_glob);
    Some((
        ResolvedType::External {
            is_stdlib,
            origin: import.path.clone(),
            member,
        },
        None,
    ))
}

/// The path of the submodule `symbol` of the module `module_spec` that `file_id` is
/// (`from . import impl` in `pkg/__init__.py` -> `pkg/impl.py`), where the language's module
/// paths name submodules that way ([`Adapter::module_member_spec`]).
fn own_submodule(
    index: &Workspace,
    adapter: &dyn Adapter,
    file_id: FileId,
    module_spec: &str,
    symbol: &str,
) -> Option<String> {
    let separator = if module_spec.ends_with('.') { "" } else { "." };
    let spec = format!("{module_spec}{separator}{symbol}");
    let (parent, member) = adapter.module_member_spec(&spec)?;
    if member != symbol || parent != module_spec {
        return None;
    }
    let submodule = module_spec_file(index, adapter, file_id, &spec).filter(|id| *id != file_id)?;
    Some(index.files.get(submodule.idx())?.rel_path.clone())
}

/// What the module path `spec` of `file_id` names when it is no workspace file itself but its
/// parent module is ([`Adapter::module_member_spec`]): whatever the parent binds under the
/// last segment (Python `pkg.sub.engine` under `from . import impl as engine` in
/// `pkg/sub/__init__.py` is the module `pkg/sub/impl.py`). `Some(None)` when the parent is
/// workspace code that binds no such name the index can follow: the path is then no library
/// boundary either. `None` when no parent of the path is in the workspace.
#[expect(
    clippy::option_option,
    reason = "three outcomes: not a member path, a member the parent does not bind, a binding"
)]
fn module_member_binding(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    spec: &str,
    depth: u8,
) -> Option<Option<(ResolvedType, Option<String>)>> {
    if depth > 4 {
        return None;
    }
    let file = index.files.get(file_id.idx())?;
    let adapter = registry.by_id(file.language_id)?;
    let (parent_spec, member) = adapter.module_member_spec(spec)?;
    let Some(parent) = module_spec_file(index, adapter, file_id, &parent_spec) else {
        // The parent may itself be a name its own parent binds (`pkg.facade.engine.run`).
        let grandparent = module_member_binding(
            index,
            registry,
            file_id,
            &parent_spec,
            depth.saturating_add(1),
        )?;
        let Some((ResolvedType::Package(scope), _)) = grandparent else {
            return Some(None);
        };
        return Some(imported_symbol_type_with_symbol(
            index,
            registry,
            file_id,
            &scope,
            &member,
            depth.saturating_add(1),
        ));
    };
    let parent_file = index.files.get(parent.idx())?;
    Some(imported_symbol_type_with_symbol(
        index,
        registry,
        file_id,
        &parent_file.rel_path,
        &member,
        depth.saturating_add(1),
    ))
}

/// The type `symbol` the file `target` (at `scope`) declares under its bare name, for an
/// import reaching it as the file enclosing an inline module: `use crate::tests::TempDir`
/// (`crates/ignore/src/walk.rs`) names the `pub struct TempDir` of `lib.rs`'s
/// `#[cfg(test)] mod tests`, whose items the Rust adapter names bare. Only a top-level item
/// shares that bare name, and the module path reaches it only through a `use` (`use super::X`,
/// the same type) or a glob; so a file that imports `symbol` or globs a workspace module, which
/// could give the inline module another `symbol`, binds nothing.
fn enclosed_declared_type(
    index: &Workspace,
    target: FileId,
    scope: &str,
    symbol: &str,
) -> Option<ResolvedType> {
    let file = index.files.get(target.idx())?;
    let globs_workspace = file.imports.iter().enumerate().any(|(import_idx, import)| {
        import.is_glob
            && !matches!(
                index.import_target(target, import_idx),
                ImportTarget::External
            )
    });
    if globs_workspace || index.find_import(target, symbol).is_some() {
        return None;
    }
    declared_scope_type(index, scope, symbol)
}

/// Types declared in `scope` (a file path or directory) whose exact name is `name`,
/// intersecting `types_named(name)` with `scope_types(scope)` via the smaller side.
fn scope_types_named(index: &Workspace, scope: &str, name: &str) -> Vec<TypeId> {
    let Some(named) = index.types_named(name) else {
        return Vec::new();
    };
    let in_scope = index.scope_types(scope);
    if in_scope.is_empty() {
        return Vec::new();
    }
    if named.len() <= in_scope.len() {
        named
            .iter()
            .copied()
            .filter(|id| {
                index
                    .types
                    .get(id.idx())
                    .is_some_and(|decl| index.file_in_scope(decl.file_id, scope))
            })
            .collect()
    } else {
        in_scope
            .iter()
            .copied()
            .filter(|id| {
                index
                    .types
                    .get(id.idx())
                    .is_some_and(|decl| decl.name == name)
            })
            .collect()
    }
}

/// Nested types `{decl.name}.{member}` declared in the same file as any `decl` in `ids`.
fn nested_member_type_ids(index: &Workspace, ids: &[TypeId], member: &str) -> Vec<TypeId> {
    let mut nested_ids = Vec::new();
    let mut target = String::new();
    for id in ids {
        let Some(decl) = index.types.get(id.idx()) else {
            continue;
        };
        let file_types = index
            .types_by_file
            .get(decl.file_id.idx())
            .map_or(&[][..], Vec::as_slice);
        let expected_len = decl
            .name
            .len()
            .saturating_add(1)
            .saturating_add(member.len());
        if file_types.len() <= 16 {
            for &other_id in file_types {
                if let Some(other) = index.types.get(other_id.idx())
                    && other.name.len() == expected_len
                    && other.name.starts_with(decl.name.as_str())
                    && other.name.as_bytes().get(decl.name.len()) == Some(&b'.')
                    && other.name.ends_with(member)
                {
                    nested_ids.push(other_id);
                }
            }
        } else {
            target.clear();
            target.reserve(expected_len);
            target.push_str(&decl.name);
            target.push('.');
            target.push_str(member);
            if let Some(named) = index.types_named(&target) {
                for &other_id in named {
                    if index
                        .types
                        .get(other_id.idx())
                        .is_some_and(|other| other.file_id == decl.file_id)
                    {
                        nested_ids.push(other_id);
                    }
                }
            }
        }
    }
    nested_ids
}

/// The workspace types the scope `scope` (a file path or directory) declares as `symbol`.
fn declared_scope_type(index: &Workspace, scope: &str, symbol: &str) -> Option<ResolvedType> {
    let ids = scope_types_named(index, scope, symbol);
    (!ids.is_empty()).then(|| ResolvedType::internal(symbol.to_owned(), Vec::new(), ids))
}

/// The type `symbol` names inside an inline module of the file `scope` that the import path
/// ends in: Rust `use self::drain_guard::DrainGuard;` where `drain_guard` is a `mod { .. }`
/// block of the importing file, whose type the index names `drain_guard.DrainGuard`.
fn inline_module_type(
    index: &Workspace,
    scope: &str,
    import_path: &str,
    symbol: &str,
) -> Option<ResolvedType> {
    if index.scope_types(scope).is_empty() {
        return None;
    }
    let mut rev_segs = import_path.rsplit("::");
    let last = rev_segs.next()?;
    if matches!(last, "self" | "super" | "crate" | "") {
        return None;
    }
    let mut dotted =
        String::with_capacity(last.len().saturating_add(1).saturating_add(symbol.len()));
    dotted.push_str(last);
    dotted.push('.');
    dotted.push_str(symbol);
    let ids = scope_types_named(index, scope, &dotted);
    if !ids.is_empty() {
        return Some(ResolvedType::internal(dotted, Vec::new(), ids));
    }
    let prev = rev_segs.next()?;
    if matches!(prev, "self" | "super" | "crate" | "") {
        return None;
    }
    dotted.clear();
    dotted.reserve(
        prev.len()
            .saturating_add(1)
            .saturating_add(last.len())
            .saturating_add(1)
            .saturating_add(symbol.len()),
    );
    dotted.push_str(prev);
    dotted.push('.');
    dotted.push_str(last);
    dotted.push('.');
    dotted.push_str(symbol);
    let two_seg_ids = scope_types_named(index, scope, &dotted);
    (!two_seg_ids.is_empty()).then(|| ResolvedType::internal(dotted, Vec::new(), two_seg_ids))
}

/// [`imported_symbol_type_with_symbol`] discarding the renamed target symbol name.
fn imported_symbol_type(
    index: &Workspace,
    registry: &Registry,
    viewer: FileId,
    scope: &str,
    symbol: &str,
    depth: u8,
) -> Option<ResolvedType> {
    imported_symbol_type_with_symbol(index, registry, viewer, scope, symbol, depth)
        .map(|(ty, _)| ty)
}

/// Resolves a symbol imported from the workspace scope `scope` (a file path or directory) to
/// what it denotes: a type, the type of a package-level binding, or (following re-export
/// chains such as `from .logger import logger` in an `__init__` or `export { orig as alias }`
/// in a barrel) whatever the scope itself imported under that name, as file `viewer` sees it
/// ([`Workspace::find_reexport`]), together with any renamed target symbol name.
/// Returns `None` for callables and sub-modules, which the caller keeps as a package scope.
fn imported_symbol_type_with_symbol(
    index: &Workspace,
    registry: &Registry,
    viewer: FileId,
    scope: &str,
    symbol: &str,
    depth: u8,
) -> Option<(ResolvedType, Option<String>)> {
    let epoch = index.lookup_memo_epoch;
    if depth == 0
        && epoch != 0
        && file_language(index, viewer) != Some("rust")
        && let Some(scope_file) = index.file_by_path(scope)
        && let Some(sym_id) = index.interner.get(symbol)
    {
        let recording = dep::is_recording();
        let hit = IMPORTED_SYMBOL_MEMO.with_borrow_mut(|memo| {
            if memo.0 != epoch {
                memo.0 = epoch;
                memo.1.clear();
            }
            let (cached, deps) = memo.1.get(&(scope_file, sym_id))?;
            if recording {
                let saved = (*deps)?;
                if !dep::replay_slab(epoch, saved) {
                    return None;
                }
            }
            Some(cached.clone())
        });
        if let Some(cached) = hit {
            return cached;
        }
        let mark = dep::begin_memo_frame();
        let mut glob_visited = FxHashSet::default();
        let result = imported_symbol_type_with_symbol_inner(
            index,
            registry,
            viewer,
            scope,
            symbol,
            depth,
            &mut glob_visited,
        );
        let deps = dep::finish_memo_frame_slab(epoch, mark);
        IMPORTED_SYMBOL_MEMO.with_borrow_mut(|memo| {
            if memo.0 == epoch {
                drop(memo.1.insert((scope_file, sym_id), (result.clone(), deps)));
            }
        });
        return result;
    }
    let mut glob_visited = FxHashSet::default();
    imported_symbol_type_with_symbol_inner(
        index,
        registry,
        viewer,
        scope,
        symbol,
        depth,
        &mut glob_visited,
    )
}

/// Worker for [`imported_symbol_type_with_symbol`] carrying a visited-scope set across
/// `glob_reexported_type` hops so cyclic/diamond barrel graphs cannot re-traverse scopes
/// exponentially.
fn imported_symbol_type_with_symbol_inner(
    index: &Workspace,
    registry: &Registry,
    viewer: FileId,
    scope: &str,
    symbol: &str,
    depth: u8,
    glob_visited: &mut FxHashSet<String>,
) -> Option<(ResolvedType, Option<String>)> {
    if depth > 4 {
        return None;
    }
    if let Some(mut declared) = declared_scope_type(index, scope, symbol) {
        // In Rust, a module may contain both a `#[cfg(...)]`-gated local type declaration and
        // a mutually-exclusive `#[cfg(not(...))] pub use ...::Symbol;` re-export. Merge both
        // so static analysis resolves methods across all cfg branches.
        if file_language(index, viewer) == Some("rust")
            && let ResolvedType::Internal(ref mut base) = declared
        {
            for file_id in index.scope_files(scope) {
                if index.find_reexport(viewer, file_id, symbol).is_some()
                    && let Some((ResolvedType::Internal(extra), _)) =
                        match_file_import_at_with_symbol(
                            index,
                            registry,
                            file_id,
                            symbol,
                            depth.saturating_add(1),
                        )
                {
                    for id in extra.ids {
                        if !base.ids.contains(&id) {
                            base.ids.push(id);
                        }
                    }
                }
            }
        }
        return Some((declared, None));
    }
    if let Some(binding) = scope_global_binding(index, scope, symbol) {
        // `my_macro = _macro_impl` (Starlark, Python `public = _impl`): another name for a
        // function of the module, which a call through the import runs; not a value whose
        // type owns the call. The package scope follows the alias (`emit_package_call`).
        if names_module_function(index, scope, binding) {
            return None;
        }
        return Some((
            resolve_binding_cached(
                index,
                registry,
                binding.file_id,
                None,
                binding.scope_span,
                binding,
                depth.saturating_add(1),
            ),
            None,
        ));
    }
    let declares_callable = index.scope_callables_named(scope, symbol).any(|cid| {
        index
            .callables
            .get(cid.idx())
            .is_some_and(|callable| callable.owner_type.is_none())
    });
    if declares_callable {
        return None;
    }
    // Re-export: a file of the scope imports `symbol` itself.
    let files = index.scope_files(scope);
    // A private `use` (Rust `use crate::internal::Needed;`) binds the name for its own
    // module and those nested in it only.
    if files
        .iter()
        .any(|file_id| index.find_reexport(viewer, *file_id, symbol).is_some())
    {
        return files
            .into_iter()
            .filter(|file_id| index.find_reexport(viewer, *file_id, symbol).is_some())
            .find_map(|file_id| {
                match_file_import_at_with_symbol(
                    index,
                    registry,
                    file_id,
                    symbol,
                    depth.saturating_add(1),
                )
            });
    }
    // Out-of-line submodule (`use starlark_syntax::codemap;` where `starlark_syntax/src/lib.rs`
    // declares `pub mod codemap;`): resolves to the submodule file as a package scope.
    if let Some(submod) = files
        .iter()
        .find_map(|file_id| index.mod_file_named(*file_id, symbol))
        .and_then(|mod_id| index.files.get(mod_id.idx()))
    {
        return Some((ResolvedType::Package(submod.rel_path.clone()), None));
    }
    glob_reexported_type(
        index,
        registry,
        viewer,
        &files,
        symbol,
        depth.saturating_add(1),
        glob_visited,
    )
    .map(|ty| (ty, None))
}

/// What `symbol` denotes in the one workspace module a glob import of `files` brings it in
/// from (`from .types import *`, `pub use self::inner::*`). Several modules offering it are
/// ambiguous, and nothing is returned.
fn glob_reexported_type(
    index: &Workspace,
    registry: &Registry,
    viewer: FileId,
    files: &[FileId],
    symbol: &str,
    depth: u8,
    glob_visited: &mut FxHashSet<String>,
) -> Option<ResolvedType> {
    // The same type through two globs (`pub use self::internal::*` and a module that
    // re-exports it again) is one binding.
    let mut distinct: Vec<ResolvedType> = Vec::new();
    for &file_id in files {
        let Some(file) = index.files.get(file_id.idx()) else {
            continue;
        };
        for (import_idx, import) in file.imports.iter().enumerate() {
            if !import.is_glob || !index.import_visible(viewer, file_id, import_idx) {
                continue;
            }
            let scope = match index.import_target(file_id, import_idx) {
                ImportTarget::Dir(dir) => dir,
                ImportTarget::File(module) => {
                    let Some(target_file) = index.files.get(module.idx()) else {
                        continue;
                    };
                    target_file.rel_path.clone()
                }
                ImportTarget::External => continue,
            };
            if files
                .iter()
                .any(|existing| index.file_in_scope(*existing, &scope))
                || !glob_visited.insert(scope.clone())
            {
                continue;
            }
            if let Some((found, _)) = imported_symbol_type_with_symbol_inner(
                index,
                registry,
                file_id,
                &scope,
                symbol,
                depth,
                glob_visited,
            ) && matches!(found, ResolvedType::Internal(_))
                && !distinct.contains(&found)
            {
                distinct.push(found);
                if distinct.len() > 1 {
                    return None;
                }
            }
        }
    }
    match distinct.as_slice() {
        [found] => Some(found.clone()),
        _ => None,
    }
}

/// The type of the argument a generic identity method returns (`<T> T checkNotNull(T ref,
/// ..)` declared in the workspace, or the JDK's `Objects.requireNonNull` and Guava's
/// `Preconditions.checkNotNull`), read from the argument types the adapter records on the
/// call `prefix.method(..)` inside `call_span`; `None` when `method` is no such identity, the
/// argument is untyped, or its type is no workspace type.
fn identity_return(
    (index, registry): (&Workspace, &Registry),
    (file_id, call_span): (FileId, Span),
    recv: &ResolvedType,
    (raw_prefix, method): (&str, &str),
) -> Option<ResolvedType> {
    let arg_at = match recv {
        ResolvedType::Internal(inner) => {
            let mut positions = owner_methods(index, &inner.name, &inner.ids, method)
                .into_iter()
                .filter_map(|cid| index.callables.get(cid.idx()))
                .map(|callable| {
                    let [raw_ret] = callable.return_types.as_slice() else {
                        return None;
                    };
                    let ret = raw_ret.trim();
                    if !callable
                        .type_params
                        .iter()
                        .any(|param| type_param_name(param) == ret)
                    {
                        return None;
                    }
                    let mut at = callable
                        .param_types
                        .iter()
                        .enumerate()
                        .filter(|(_, param)| param.trim() == ret)
                        .map(|(at, _)| at);
                    let first = at.next()?;
                    at.next().is_none().then_some(first)
                });
            let first = positions.next()??;
            positions.all(|at| at == Some(first)).then_some(first)?
        }
        ResolvedType::External {
            origin,
            member,
            is_stdlib: _,
        } => {
            let path = member.as_deref().unwrap_or(origin.as_str());
            let owner = path.rsplit(['.', '/', ':', '$']).next().unwrap_or(path);
            matches!(
                (owner, method),
                ("Objects", "requireNonNull") | ("Preconditions", "checkNotNull")
            )
            .then_some(0)?
        }
        ResolvedType::Package(_)
        | ResolvedType::Builtin
        | ResolvedType::InterfaceLiteral(_)
        | ResolvedType::Union(_)
        | ResolvedType::Unknown => return None,
    };
    let prefix = trim_fast(raw_prefix);
    let mut passed = index
        .calls_in_byte_range(file_id, call_span.start_byte, call_span.end_byte)
        .iter()
        .filter_map(|&(_, idx)| index.calls.get(idx))
        .filter(|call| {
            call.callee == method
                && call
                    .qualifier
                    .as_deref()
                    .map(str::trim)
                    .is_some_and(|qualifier| {
                        qualifier.replace('.', "/") == prefix.replace('.', "/")
                            // A bare call retried on a receiver the adapter listed for it
                            // (a statically imported `checkNotNull(r)` in a subclass).
                            || qualifier == "this"
                                && call.outer_receivers().iter().any(|receiver| {
                                    receiver.replace('.', "/") == prefix.replace('.', "/")
                                })
                    })
        })
        .map(|call| call.arg_types().get(arg_at).cloned().flatten());
    let first = passed.next()??;
    if !passed.all(|other| other.as_deref() == Some(first.as_str())) {
        return None;
    }
    let resolved = classify_type_expr(index, registry, file_id, &first);
    matches!(resolved, ResolvedType::Internal(_)).then_some(resolved)
}

/// What a method a workspace type has without declaring it returns, when the language's
/// library fixes it: `java.lang.Object`'s (`o.toString()` is a `String`,
/// [`Adapter::provided_method_trait`]) or an enum's (`e.name()`,
/// [`Adapter::enum_provided_method`]), typed by [`Adapter::external_member_return`].
fn provided_member_return(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    (owner, ids): (&str, &[TypeId]),
    method: &str,
) -> Option<ResolvedType> {
    if ids.is_empty() || !owner_methods(index, owner, ids, method).is_empty() {
        return None;
    }
    let adapter = index
        .files
        .get(file_id.idx())
        .and_then(|file| registry.by_id(file.language_id))?;
    let is_enum = ids.iter().all(|id| {
        index
            .types
            .get(id.idx())
            .is_some_and(|decl| decl.kind == TypeKind::Enum)
    });
    let provider = adapter.provided_method_trait(method).or_else(|| {
        is_enum
            .then(|| adapter.enum_provided_method(method))
            .flatten()
            .map(|(base, _)| base)
    })?;
    let ret = adapter.external_member_return(true, provider, method, 0)?;
    let provider_type = ResolvedType::External {
        is_stdlib: true,
        origin: provider.to_owned(),
        member: None,
    };
    external_member_return(index, registry, file_id, &provider_type, (method, 0))
        .or_else(|| (ret == "Self").then_some(provider_type))
}

/// Whether `method` on the workspace enum `ids` is one the language gives every enum and
/// that returns the enum itself (Java `Color.valueOf(s)`), which the enum does not declare.
fn returns_enum_itself(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    (owner, ids): (&str, &[TypeId]),
    method: &str,
) -> bool {
    !ids.is_empty()
        && index
            .files
            .get(file_id.idx())
            .and_then(|file| registry.by_id(file.language_id))
            .and_then(|adapter| adapter.enum_provided_method(method))
            .is_some_and(|(_, returns_self)| returns_self)
        && ids.iter().all(|id| {
            index
                .types
                .get(id.idx())
                .is_some_and(|decl| decl.kind == TypeKind::Enum)
        })
        && owner_methods(index, owner, ids, method).is_empty()
}

/// The module-level binding an explicit import of `name` in `file_id` names in the workspace
/// file it imports from (`from pkg.globals import _cv_app`): the last one of that name there.
fn imported_global_binding<'idx>(
    index: &'idx Workspace,
    file_id: FileId,
    name: &str,
) -> Option<&'idx IndexedBinding> {
    let file = index.files.get(file_id.idx())?;
    file.imports
        .iter()
        .enumerate()
        .filter(|(_, import)| {
            !import.is_glob && import.alias.as_deref().or(import.symbol.as_deref()) == Some(name)
        })
        .find_map(|(import_idx, import)| {
            let ImportTarget::File(target) = index.import_target(file_id, import_idx) else {
                return None;
            };
            let symbol = import.symbol.as_deref().unwrap_or(name);
            index
                .file_bindings_named(target, symbol)
                .filter(|binding| binding.enclosing_callable.is_none())
                .last()
        })
}

/// Whether the module-level `binding` of `scope` names one of the scope's top-level
/// functions (`my_macro = _macro_impl`, recorded as a function value or an alias).
fn names_module_function(index: &Workspace, scope: &str, binding: &IndexedBinding) -> bool {
    let target = match &binding.source {
        BindingSource::FunctionValue { target } | BindingSource::Alias { target } => {
            target.as_str()
        }
        BindingSource::ExplicitType { type_name: _ }
        | BindingSource::CallReturn {
            expr: _,
            return_index: _,
        }
        | BindingSource::FieldAccess { expr: _ }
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
        } => return false,
    };
    // The binding may be one a file of the scope re-exports (TS `export { f } from './m'`
    // where `m` has `export const f = impl as unknown as F`): the function is the
    // declaring file's.
    let declaring = index
        .files
        .get(binding.file_id.idx())
        .map(|file| file.rel_path.as_str());
    [Some(scope), declaring.filter(|path| *path != scope)]
        .into_iter()
        .flatten()
        .any(|dir| {
            index.scope_callables_named(dir, target).any(|cid| {
                index
                    .callables
                    .get(cid.idx())
                    .is_some_and(|callable| callable.owner_type.is_none())
            })
        })
}

/// The type of the value a use at `call_span` reads through the local `binding` (resolved as
/// `resolved`), widened by the earlier bindings of the name it may read instead when
/// `binding` is made in a conditional arm the use is outside of ([`Binding::arm`]):
/// `y = A()` then `if flag: y = B()` gives `A | B`, as do the two arms of an `if`/`else` or
/// a `try` body and its handler. Each alternative is a union member, so a call on it reaches
/// every type's method as a possible target.
///
/// [`Binding::arm`]: uhdiff_hir::hir::Binding::arm
fn with_arm_alternatives(
    (index, registry): (&Workspace, &Registry),
    call_span: Span,
    binding: &IndexedBinding,
    resolved: ResolvedType,
    depth: u8,
) -> ResolvedType {
    let contains_use =
        |arm: Span| arm.start_byte <= call_span.start_byte && call_span.end_byte <= arm.end_byte;
    let Some(arm) = binding.arm().filter(|arm| !contains_use(*arm)) else {
        return resolved;
    };
    if binding.enclosing_callable.is_none() || depth > 8 {
        return resolved;
    }
    let mut earlier: Vec<&IndexedBinding> = index
        .file_bindings_named(binding.file_id, &binding.name)
        .filter(|other| {
            other.enclosing_callable == binding.enclosing_callable
                && other.span.start_byte < binding.span.start_byte
                && call_span.start_byte >= other.scope_span.start_byte
                && call_span.end_byte <= other.scope_span.end_byte
                && !other
                    .exclusive_with()
                    .iter()
                    .any(|branch| contains_use(*branch))
        })
        .collect();
    earlier.sort_by_key(|other| Reverse(other.span.start_byte));
    // An alternative's arm, once taken, overwrites what an earlier binding of a narrower or
    // the same arm made.
    let mut taken: Vec<Span> = vec![arm];
    let mut alternatives: Vec<ResolvedType> = vec![resolved];
    for other in earlier {
        let other_arm = other.arm();
        if let Some(inner) = other_arm
            && taken.iter().any(|outer| {
                outer.start_byte <= inner.start_byte && inner.end_byte <= outer.end_byte
            })
        {
            continue;
        }
        alternatives.push(resolve_binding_cached(
            index,
            registry,
            other.file_id,
            other.enclosing_callable,
            other.span,
            other,
            depth.saturating_add(1),
        ));
        match other_arm {
            Some(conditional) if !contains_use(conditional) => taken.push(conditional),
            // Made on every path to the use: nothing earlier reaches it.
            Some(_) | None => break,
        }
    }
    alternatives
        .into_iter()
        .reduce(either_type)
        .unwrap_or(ResolvedType::Unknown)
}

/// Finds the innermost matching binding for `name` visible at `call_span`,
/// including package-level globals declared in sibling files of the same directory.
#[expect(
    clippy::too_many_lines,
    reason = "checks enclosing callable, file globals, sibling directory globals, and memo replay"
)]
pub(crate) fn find_binding_in_scope<'idx>(
    index: &'idx Workspace,
    file_id: FileId,
    enclosing_callable: Option<CallableId>,
    call_span: Span,
    name: &str,
) -> Option<&'idx IndexedBinding> {
    let file = index.files.get(file_id.idx());
    let mut best_local: Option<&IndexedBinding> = None;
    let mut best_local_rank: Option<(bool, Reverse<u32>, u32)> = None;
    let mut best_global: Option<&IndexedBinding> = None;
    // A local declared after the use (it starts past the use's end) is not yet in scope there.
    let earlier_uses_read_later = file.is_some_and(|indexed| indexed.locals_type_earlier_uses);
    // A Python or Starlark name assigned anywhere in a function is its local throughout, so
    // a local declared after the use hides every outer binding there and the use has no type.
    let mut later_local = false;

    for binding in index.file_bindings_named(file_id, name) {
        if binding.enclosing_callable == enclosing_callable && enclosing_callable.is_some() {
            let excluded = binding.exclusive_with().iter().any(|branch| {
                call_span.start_byte >= branch.start_byte && call_span.end_byte <= branch.end_byte
            });
            let in_scope = !excluded
                && call_span.start_byte >= binding.scope_span.start_byte
                && call_span.end_byte <= binding.scope_span.end_byte;
            let declared_before =
                earlier_uses_read_later || binding.span.start_byte < call_span.end_byte;
            later_local |= in_scope && !declared_before;
            if in_scope && declared_before {
                // Rank: declared strictly before the use site, then tightest scope, then the
                // latest declaration (so `s := s.Inner()` resolves its source to the outer `s`).
                // A use inside the assignment that makes the binding (`x = x.conv()`) runs
                // before it binds. A binding that opens its own scope (a closure parameter, a
                // match arm) binds before the body that uses it, and a loop target's element
                // source is not an assignment.
                let own_value = binding.scope_span.start_byte < binding.span.start_byte
                    && call_span.end_byte <= binding.span.end_byte
                    && matches!(
                        binding.source,
                        BindingSource::CallReturn {
                            expr: _,
                            return_index: _
                        } | BindingSource::FieldAccess { expr: _ }
                            | BindingSource::OrFallback {
                                declared: _,
                                fallback: _
                            }
                    );
                let binding_rank = (
                    binding.span.start_byte < call_span.start_byte && !own_value,
                    Reverse(
                        binding
                            .scope_span
                            .end_byte
                            .saturating_sub(binding.scope_span.start_byte),
                    ),
                    binding.span.start_byte,
                );
                if best_local_rank.is_none_or(|prev_rank| binding_rank >= prev_rank) {
                    best_local = Some(binding);
                    best_local_rank = Some(binding_rank);
                }
            }
            continue;
        }
        if binding.enclosing_callable.is_none() {
            // The last same-file global wins.
            best_global = Some(binding);
        }
    }
    if best_local.is_none()
        && later_local
        && matches!(
            file.map(|indexed| indexed.language_id),
            Some("python" | "starlark")
        )
    {
        return None;
    }
    if best_local.is_some() || best_global.is_some() {
        return best_local.or(best_global);
    }

    // Otherwise the global of that name declared in a sibling file of the directory, in a
    // language whose directory is one scope for globals (a Go package, C/C++ `extern`s, a
    // Swift module); a module-scoped language's file sees another file's globals only through
    // an import. Several such globals (build-tag variants) give none: no file order picks one.
    // Because `best_global` is `None`, `file_id` declares no globals named `name`, so the
    // unique global in `target_dir` with `candidate_file.id != file_id` is identical to the
    // unique global in `target_dir` overall and can be cached by `(dir_first_file, name_sym)`.
    let indexed_file = file?;
    if module_scoped_globals(indexed_file.language_id) {
        return None;
    }
    let target_dir = indexed_file.dir_path.as_str();
    let dir_files = index.files_in_dir(target_dir);
    if dir_files.len() <= 1 {
        return None;
    }
    dep::record_str(TableTag::GlobalsByName, name);
    let name_sym = index.interner.get(name)?;
    let epoch = index.lookup_memo_epoch;
    let recording = dep::is_recording();
    if epoch != 0
        && let Some(&dir_key) = dir_files.first()
    {
        let hit = DIR_GLOBAL_MEMO.with_borrow_mut(|memo| {
            if memo.0 != epoch {
                memo.0 = epoch;
                memo.1.clear();
            }
            let &(cached_idx, deps) = memo.1.get(&(dir_key, name_sym))?;
            if recording {
                let saved = deps?;
                if !dep::replay_slab(epoch, saved) {
                    return None;
                }
            }
            Some(cached_idx)
        });
        if let Some(cached_idx) = hit {
            return index.bindings.get(cached_idx?);
        }
        let mark = dep::begin_memo_frame();
        let found = unique_global_where(index, name, |candidate_file| {
            candidate_file.dir_path == target_dir
        });
        let deps = dep::finish_memo_frame_slab(epoch, mark);
        let found_idx = found.and_then(|binding| usize::try_from(binding.idx).ok());
        DIR_GLOBAL_MEMO.with_borrow_mut(|memo| {
            if memo.0 == epoch {
                let _: Option<(Option<usize>, Option<DepSlice>)> =
                    memo.1.insert((dir_key, name_sym), (found_idx, deps));
            }
        });
        return found;
    }
    unique_global_where(index, name, |candidate_file| {
        candidate_file.id != file_id && candidate_file.dir_path == target_dir
    })
}

/// Whether a file of `language` sees only its own module's globals (and what it imports):
/// Python, Starlark, Rust, TypeScript/JavaScript, Zig, and Java (which has none).
fn module_scoped_globals(language: &str) -> bool {
    matches!(
        language,
        "python" | "starlark" | "rust" | "zig" | "ts" | "tsx" | "js" | "jsx" | "java"
    )
}

/// The only file/package global named `name` whose declaring file satisfies `in_scope`;
/// `None` when there is none or several (declared in different files).
fn unique_global_where<'idx>(
    index: &'idx Workspace,
    name: &str,
    in_scope: impl Fn(&IndexedFile) -> bool,
) -> Option<&'idx IndexedBinding> {
    let mut found: Option<&IndexedBinding> = None;
    for binding in index
        .globals_named(name)?
        .iter()
        .filter_map(|idx| index.bindings.get(*idx))
    {
        if !index
            .files
            .get(binding.file_id.idx())
            .is_some_and(&in_scope)
        {
            continue;
        }
        match found {
            // Several declarations in one file: the last one, as within a file.
            Some(prev) if prev.file_id == binding.file_id => found = Some(binding),
            Some(_) => return None,
            None => found = Some(binding),
        }
    }
    found
}

/// The first file/package global named `name` (in [`Workspace::bindings`] order) whose
/// declaring file satisfies `in_scope`.
fn first_global_where<'idx>(
    index: &'idx Workspace,
    name: &str,
    in_scope: impl Fn(&IndexedFile) -> bool,
) -> Option<&'idx IndexedBinding> {
    index
        .globals_named(name)?
        .iter()
        .filter_map(|idx| index.bindings.get(*idx))
        .find(|binding| {
            index
                .files
                .get(binding.file_id.idx())
                .is_some_and(&in_scope)
        })
}

/// The first global named `name` declared in the package scope `scope` (a file path or
/// directory), following barrel re-exports up to 4 hops deep.
fn scope_global_binding<'idx>(
    index: &'idx Workspace,
    scope: &str,
    name: &str,
) -> Option<&'idx IndexedBinding> {
    let Some(scope_file) = index.file_by_path(scope) else {
        return first_global_where(index, name, |file| file.dir_path == scope);
    };
    let epoch = index.lookup_memo_epoch;
    if epoch != 0
        && let Some(name_sym) = index.interner.get(name)
    {
        let recording = dep::is_recording();
        let hit = SCOPE_GLOBAL_MEMO.with_borrow_mut(|memo| {
            if memo.0 != epoch {
                memo.0 = epoch;
                memo.1.clear();
            }
            let &(cached_idx, deps) = memo.1.get(&(scope_file, name_sym))?;
            if recording {
                let saved = deps?;
                if !dep::replay_slab(epoch, saved) {
                    return None;
                }
            }
            Some(cached_idx)
        });
        if let Some(cached_idx) = hit {
            return index.bindings.get(cached_idx?);
        }
        let mark = dep::begin_memo_frame();
        let mut visited: FxHashSet<(FileId, &str)> = FxHashSet::default();
        let found = scope_global_binding_file(index, scope_file, name, 0, &mut visited);
        let deps = dep::finish_memo_frame_slab(epoch, mark);
        let found_idx = found.and_then(|binding| usize::try_from(binding.idx).ok());
        SCOPE_GLOBAL_MEMO.with_borrow_mut(|memo| {
            if memo.0 == epoch {
                let _: Option<(Option<usize>, Option<DepSlice>)> =
                    memo.1.insert((scope_file, name_sym), (found_idx, deps));
            }
        });
        return found;
    }
    let mut visited: FxHashSet<(FileId, &str)> = FxHashSet::default();
    scope_global_binding_file(index, scope_file, name, 0, &mut visited)
}

/// Recursive helper for [`scope_global_binding`] on file scopes, bounded by `depth` and
/// deduplicated by `(FileId, name)`.
fn scope_global_binding_file<'idx, 'name>(
    index: &'idx Workspace,
    scope_file: FileId,
    name: &'name str,
    depth: u8,
    visited: &mut FxHashSet<(FileId, &'name str)>,
) -> Option<&'idx IndexedBinding>
where
    'idx: 'name,
{
    if !visited.insert((scope_file, name)) {
        return None;
    }
    dep::record_str(TableTag::GlobalsByName, name);
    if let Some(binding) = index
        .file_bindings_named(scope_file, name)
        .find(|binding| binding.enclosing_callable.is_none())
    {
        return Some(binding);
    }
    if depth >= 4 {
        return None;
    }
    let file = index.files.get(scope_file.idx())?;
    let mut found: Option<&'idx IndexedBinding> = None;
    for (import_idx, import) in file.imports.iter().enumerate() {
        let reexport_name = if import.is_glob {
            Some(name)
        } else if import.alias.as_deref().or(import.symbol.as_deref()) == Some(name) {
            import.symbol.as_deref().or(Some(name))
        } else {
            None
        };
        let Some(target_name) = reexport_name else {
            continue;
        };
        if let ImportTarget::File(target_id) = index.import_target(scope_file, import_idx)
            && target_id != scope_file
            && let Some(candidate) = scope_global_binding_file(
                index,
                target_id,
                target_name,
                depth.saturating_add(1),
                visited,
            )
        {
            if found.is_some() {
                return None;
            }
            found = Some(candidate);
        }
    }
    found
}

/// The function values the variable `name` may hold at `call_span`, each with whether it is a
/// member read (`m := t.M`, a method value or a stored field) rather than a function name.
///
/// A local in scope shadows a package-level variable of that name, and an inner block's
/// declaration (`h := b` inside `if`) shadows an outer one: of the locals whose scope covers
/// the call, only the innermost variable's bindings count, its declaration and the
/// assignments to it, which all share its scope's end. A binding never counts in its
/// [`Binding::exclusive_with`] regions. A variable bound otherwise (a parameter, a call's
/// result) holds no known function value. Without a local, the file's package-level function
/// values count.
///
/// [`Binding::exclusive_with`]: uhdiff_hir::hir::Binding::exclusive_with
pub(crate) fn find_function_values_in_scope(
    index: &Workspace,
    file_id: FileId,
    enclosing_callable: Option<CallableId>,
    call_span: Span,
    name: &str,
) -> Vec<(String, bool)> {
    let locals: Vec<&IndexedBinding> = index
        .file_bindings_named(file_id, name)
        .filter(|binding| {
            binding.enclosing_callable == enclosing_callable
                && enclosing_callable.is_some()
                && call_span.start_byte >= binding.scope_span.start_byte
                && call_span.end_byte <= binding.scope_span.end_byte
                // Code in an excluded region never sees the binding's value.
                && !binding.exclusive_with().iter().any(|region| {
                    call_span.start_byte >= region.start_byte
                        && call_span.end_byte <= region.end_byte
                })
        })
        .collect();
    let innermost = locals
        .iter()
        .map(|binding| binding.scope_span.end_byte)
        .min();
    let mut targets = Vec::new();
    for binding in index.file_bindings_named(file_id, name) {
        let counts = innermost.map_or_else(
            || binding.enclosing_callable.is_none(),
            |end| {
                locals.iter().any(|local| ptr::eq(*local, binding))
                    && binding.scope_span.end_byte == end
            },
        );
        if !counts {
            continue;
        }
        if let BindingSource::FunctionValue { target } = &binding.source {
            targets.push((target.clone(), false));
        } else if let BindingSource::FieldAccess { expr } = &binding.source {
            targets.push((expr.clone(), true));
        } else {
            // Another value: no function this variable is known to hold.
        }
    }
    targets
}

/// A type's parameter names and the arguments bound to them, each with the file it is written in.
type TypeContext = (Vec<String>, Vec<(FileId, String)>);

/// The type parameters and arguments a method promoted from an embedded generic field
/// returns through: for `type CSByP struct{ ByP[CS] }`, `c.Ptr(i)` runs `ByP[T].Ptr`
/// with `T = CS`. `None` when `ids` declare `method` themselves, or when the embedded
/// fields that could provide it are not exactly one unique workspace type at the nearest
/// depth (the owner's own parameters then apply, as before).
/// Whether [`promoted_type_context`] is looking for a promoted method or field.
#[derive(Clone, Copy)]
enum PromotedMember<'name> {
    /// Method declared on an embedded type.
    Method(&'name str),
    /// Named field declared on an embedded type.
    Field(&'name str),
}

/// Returns the `(type_params, type_args)` of the embedded generic type that declares `member`.
fn promoted_type_context(
    index: &Workspace,
    ids: &[TypeId],
    (params, args): (&[String], &[(FileId, String)]),
    member: PromotedMember<'_>,
    depth: u8,
) -> Option<TypeContext> {
    let declares = |type_ids: &[TypeId]| match member {
        PromotedMember::Method(method) => type_ids
            .iter()
            .any(|id| index.methods_of(*id, method).is_some()),
        PromotedMember::Field(field_name) => type_ids.iter().any(|id| {
            index.types.get(id.idx()).is_some_and(|decl| {
                decl.fields
                    .iter()
                    .any(|field| field.name.as_deref() == Some(field_name))
            })
        }),
    };
    if depth >= 4
        || !ids.iter().any(|id| {
            index
                .types
                .get(id.idx())
                .is_some_and(|decl| decl.fields.iter().any(|field| field.name.is_none()))
        })
        || declares(ids)
    {
        return None;
    }
    let mut providers: Vec<(TypeId, Vec<(FileId, String)>)> = Vec::new();
    for id in ids {
        let Some(decl) = index.types.get(id.idx()) else {
            continue;
        };
        for field in decl.fields.iter().filter(|field| field.name.is_none()) {
            let TypeLookup::Found(found) = index.lookup_type(decl.file_id, &field.type_name) else {
                continue;
            };
            let [base] = found.as_slice() else {
                continue;
            };
            let mut base_args = Vec::new();
            for_each_bracket_arg(&field.type_name, |arg| {
                let resolved_arg = params
                    .iter()
                    .position(|param| *param == arg.trim())
                    .and_then(|at| args.get(at).cloned())
                    .unwrap_or_else(|| (decl.file_id, arg.to_owned()));
                base_args.push(resolved_arg);
            });
            providers.push((*base, base_args));
        }
    }
    let mut direct_match: Option<usize> = None;
    for (idx, (base, _)) in providers.iter().enumerate() {
        if declares(&[*base]) {
            if direct_match.is_some() {
                return None;
            }
            direct_match = Some(idx);
        }
    }
    if let Some(match_idx) = direct_match {
        let (base, base_args) = providers.swap_remove(match_idx);
        let base_params = owner_type_params(index, "", &[base]);
        return Some((base_params, base_args));
    }
    let [(base, base_args)] = providers.as_slice() else {
        return None;
    };
    let base_params = owner_type_params(index, "", &[*base]);
    promoted_type_context(
        index,
        &[*base],
        (&base_params, base_args),
        member,
        depth.saturating_add(1),
    )
}

/// Returns the declared generic `type_params` (names only) for the resolved owner type.
fn owner_type_params(index: &Workspace, owner_type: &str, ids: &[TypeId]) -> Vec<String> {
    let type_ids: &[TypeId] = if ids.is_empty() {
        index.types_named(owner_type).unwrap_or(&[])
    } else {
        ids
    };
    for type_id in type_ids {
        if let Some(type_decl) = index.types.get(type_id.idx())
            && !type_decl.type_params.is_empty()
        {
            return type_decl
                .type_params
                .iter()
                .map(|param| type_param_name(param).to_owned())
                .collect();
        }
    }
    Vec::new()
}

/// The nested type a bare `type_name` names in a method of its owner, in a language whose
/// simple names do not match nested types ([`crate::language::Adapter::nested_types_match_simple_name`]):
/// `CleanupNode` in `Iterator::~Iterator()` (`table/iterator.cc`) is
/// `Iterator.CleanupNode`, declared in `include/storage/iterator.h`. A member function's scope
/// is searched before the namespace's, so the owner's (then each enclosing class's) nested
/// type of that name is the one meant. The adapter qualifies the uses it can see itself;
/// this covers an out-of-line definition whose class is declared in another file.
pub(crate) fn nested_in_owner(
    index: &Workspace,
    enclosing_callable: Option<CallableId>,
    type_name: &str,
) -> Option<String> {
    let callable = index.callables.get(enclosing_callable?.idx())?;
    nested_in_owner_scope(
        index,
        callable.file_id,
        callable.owner_type.as_deref(),
        type_name,
    )
}

/// Resolves `type_name` (possibly carrying generic arguments like `Context<HoldingView>`)
/// against `owner_type` and its enclosing `~`/`.` scopes when declared in another file.
fn nested_in_owner_scope(
    index: &Workspace,
    file_id: FileId,
    owner_type: Option<&str>,
    type_name: &str,
) -> Option<String> {
    let file = index.files.get(file_id.idx());
    let simple_names = file.is_none_or(|found| found.nested_simple_names);
    if simple_names {
        return None;
    }
    let is_swift = file.is_some_and(|found| found.language_id == "swift");
    let trimmed = type_name.trim();
    let (raw_bare, generic_suffix) = trimmed
        .find('<')
        .map_or((trimmed, ""), |pos| trimmed.split_at(pos));
    let bare = raw_bare.trim();
    if bare.is_empty()
        || !bare
            .chars()
            .all(|ch| ch.is_alphanumeric() || ch == '_' || (is_swift && ch == '~'))
    {
        return None;
    }
    let owner = owner_type.filter(|own| !own.contains('<'))?;
    let sep = if is_swift { '~' } else { '.' };
    iter::successors(Some(owner), |scope| {
        scope.rsplit_once(sep).map(|pair| pair.0)
    })
    .map(|scope| format!("{scope}{sep}{bare}"))
    .find(|scoped| match index.lookup_type(file_id, scoped) {
        TypeLookup::Found(ids) => {
            is_swift
                || ids.iter().any(|id| {
                    index
                        .types
                        .get(id.idx())
                        .is_some_and(|decl| decl.name == *scoped)
                })
        }
        TypeLookup::External { import_path: _ } | TypeLookup::NotFound => false,
    })
    .map(|scoped| {
        if generic_suffix.is_empty() {
            scoped
        } else {
            format!("{scoped}{generic_suffix}")
        }
    })
}

/// If `type_name` names a type parameter of `enclosing_callable` (or of its owner type) that
/// declares a constraint (`"T Item"`, `"T: Item"`), returns the constraint and the file it is
/// declared in.
fn type_param_bound(
    index: &Workspace,
    enclosing_callable: Option<CallableId>,
    type_name: &str,
) -> Option<(FileId, String)> {
    if index.constrained_type_param_names.is_empty() {
        return None;
    }
    let callable = index.callables.get(enclosing_callable?.idx())?;
    let check_owner = callable.owner_type.is_some() && index.has_generic_types;
    if callable.type_params.is_empty() && !check_owner {
        return None;
    }
    let cleaned = clean_type_path(type_name);
    if cleaned.contains('.')
        || !index
            .constrained_type_param_names
            .contains(cleaned.as_ref())
    {
        return None;
    }
    let extract_bound = |entry: &str| {
        type_param_constraint(entry)
            .filter(|bound| !bound.contains(['|', '~']))
            .and_then(|bound| bound.split(['+', ',']).next())
            .map(|bound| (callable.file_id, bound.trim().to_owned()))
    };
    if let Some(entry) = callable
        .type_params
        .iter()
        .find(|entry| type_param_name(entry) == cleaned)
    {
        return extract_bound(entry);
    }
    if !check_owner {
        return None;
    }
    let owner = callable.owner_type.as_deref()?;
    let owner_ids = match index.lookup_type(callable.file_id, owner) {
        TypeLookup::Found(ids) => ids,
        TypeLookup::External { import_path: _ } | TypeLookup::NotFound => return None,
    };
    owner_ids
        .into_iter()
        .filter_map(|id| index.types.get(id.idx()))
        .flat_map(|decl| decl.type_params.iter())
        .find(|entry| type_param_name(entry) == cleaned)
        .and_then(|entry| extract_bound(entry))
}

/// Returns `true` when `method` is declared by a workspace `Result`/`Option`-only extension
/// trait (`stdlib_blanket_traits["Result" | "Option"]` and not implemented on other stdlib
/// types) and returns an unsubstituted generic type parameter (preserving `T` across error
/// context / error mapping combinators).
fn is_fallible_identity_ext_method(index: &Workspace, method: &str, arity: Option<u32>) -> bool {
    for stdlib_ty in ["Result", "Option"] {
        let traits = index.stdlib_blankets_of(stdlib_ty);
        if traits.is_empty() {
            continue;
        }
        for &trait_id in traits {
            if !is_fallible_only_trait(index, trait_id) {
                continue;
            }
            let Some(decl) = index.types.get(trait_id.idx()) else {
                continue;
            };
            for cid in owner_methods(index, &decl.name, &[trait_id], method) {
                let Some(callable) = index.callables.get(cid.idx()) else {
                    continue;
                };
                if let Some(count) = arity
                    && !callable.accepts_arg_count(count)
                {
                    continue;
                }
                if let Some(ret) = callable.return_types.first() {
                    let clean_ret = ret.strip_suffix("#generic").unwrap_or(ret);
                    let unwrapped_ret = clean_ret
                        .find('<')
                        .and_then(|open| {
                            let head = clean_ret.get(..open)?;
                            let short = head.rsplit(['.', ':']).next().unwrap_or(head);
                            if matches!(short, "Result" | "Option") && clean_ret.ends_with('>') {
                                let inner = clean_ret.get(
                                    open.saturating_add(1)..clean_ret.len().saturating_sub(1),
                                )?;
                                Some(trim_fast(inner.split(',').next().unwrap_or(inner)))
                            } else {
                                None
                            }
                        })
                        .unwrap_or(clean_ret);
                    let unwrapped_clean = unwrapped_ret
                        .strip_suffix("#generic")
                        .unwrap_or(unwrapped_ret);
                    if ret.ends_with("#generic")
                        || unwrapped_ret.ends_with("#generic")
                        || decl.type_params.iter().any(|tp| tp == unwrapped_clean)
                        || callable.type_params.iter().any(|tp| tp == unwrapped_clean)
                    {
                        return true;
                    }
                }
            }
        }
    }
    false
}

/// Returns `true` when `trait_id` is registered in `stdlib_blanket_traits` exclusively for
/// `Result` and/or `Option` (not a general serialization/hashing trait like `StrongHash` or
/// `Serialize` implemented on primitives/slices/structs).
#[expect(
    clippy::iter_over_hash_type,
    reason = "order-independent membership check across stdlib blanket trait keys"
)]
pub(crate) fn is_fallible_only_trait(index: &Workspace, trait_id: TypeId) -> bool {
    for (stdlib_ty, traits) in &index.stdlib_blanket_traits {
        if !matches!(stdlib_ty.as_str(), "Result" | "Option") && traits.contains(&trait_id) {
            return false;
        }
    }
    true
}

/// Returns the methods named `method` on a resolved owner type (by declaration when `ids`
/// is known, else by name).
pub(crate) fn owner_methods(
    index: &Workspace,
    owner: &str,
    ids: &[TypeId],
    method: &str,
) -> Vec<CallableId> {
    if ids.is_empty() {
        return index.find_owner_methods(owner, method, 0);
    }
    match index.find_type_methods(ids, method, 0) {
        MethodLookup::Found(found) => found,
        MethodLookup::ExternalEmbed {
            import_path: _,
            type_name: _,
        }
        | MethodLookup::NotFound => {
            // Rust `impl ExtTrait for dyn Trait + '_`: trait-object receivers (`&dyn Trait`)
            // resolve to `Trait`'s `TypeId`, while the impl's methods are owned by `dyn Trait`.
            for &tid in ids {
                if let Some(decl) = index.types.get(tid.idx())
                    && decl.kind == TypeKind::Interface
                    && file_language(index, decl.file_id) == Some("rust")
                {
                    let dyn_methods =
                        index.find_owner_methods(&format!("dyn {}", decl.name), method, 0);
                    if !dyn_methods.is_empty() {
                        return dyn_methods;
                    }
                }
            }
            Vec::new()
        }
    }
}

/// The overloads of `method` whose return a call with `arity` arguments takes: the owner's
/// own (`own`), unless none of them accepts that many arguments and a base declares ones
/// that do. A Java override of one overload (`E attr(String, String)`) still inherits the
/// base's other arities (`String attr(String)`), and their return types differ.
fn arity_overloads(
    index: &Workspace,
    ids: &[TypeId],
    method: &str,
    arity: Option<u32>,
    own: Vec<CallableId>,
) -> Vec<CallableId> {
    let Some(count) = arity else {
        return own;
    };
    let accepted = own.iter().any(|cid| {
        index
            .callables
            .get(cid.idx())
            .is_some_and(|callable| callable.accepts_arg_count(count))
    });
    if accepted || own.is_empty() {
        return own;
    }
    let inherited = base_overloads(index, ids, method, count);
    if inherited.is_empty() { own } else { inherited }
}

/// Borrowed fold state for [`Agreed`]: tracks agreement across candidates with zero heap
/// allocations until a single agreed type is converted to an owned `String`.
#[derive(Clone, Copy)]
enum AgreedRef<'text> {
    /// No candidate observed yet.
    NoCandidates,
    /// Every candidate so far agrees with `(file_id, raw_type, normalized_name)`.
    Type(FileId, &'text str, &'text str),
    /// Candidates disagree.
    Disagree,
}

impl<'text> AgreedRef<'text> {
    /// Incorporates one `(declaring file, raw return type)` candidate into the fold.
    fn push(&mut self, file: FileId, raw: &'text str) {
        match *self {
            Self::NoCandidates => {
                *self = Self::Type(file, raw, normalize_type_name(raw));
            }
            Self::Type(_, _, first_norm) => {
                if normalize_type_name(raw) != first_norm {
                    *self = Self::Disagree;
                }
            }
            Self::Disagree => {}
        }
    }

    /// The agreed type, `None` if the candidates disagree; `Err` without candidates.
    fn settled(self) -> Result<Option<(FileId, String)>, ()> {
        match self {
            Self::NoCandidates => Err(()),
            Self::Type(file, raw, _) => Ok(Some((file, raw.to_owned()))),
            Self::Disagree => Ok(None),
        }
    }
}

/// The number of arguments of the trailing call in `expr` (`f(a, g(b))` -> 2), or `None` if
/// `expr` is not a call or its argument list is empty: adapters write receiver chains with
/// the arguments dropped (Java `a.what().want()`, Swift `s.request().validate()`), so an
/// empty `()` does not show that the call takes no arguments.
fn call_arg_count(expr: &str) -> Option<u32> {
    let open = trailing_call_open(expr)?;
    let args = expr
        .get(open.saturating_add(1)..)?
        .strip_suffix(')')?
        .trim();
    if args.is_empty() {
        return None;
    }
    u32::try_from(count_top_level(args, ',')).ok()
}

/// The `return_index`-th result type of invoking the function-typed field `name` of a
/// workspace type (`s.factory()` with `factory func() *T`), and whether the owner's type
/// parameters apply to it. A field of a named function type
/// (`pkg/builder/demultiplexing_build_queue.go` `getBackend`
/// `DemultiplexedBuildQueueGetter`, a `func(..) (BuildQueue, ..)`) returns what
/// that one declaration's signature says.
pub(crate) fn field_func_return(
    index: &Workspace,
    (owner, ids): (&str, &[TypeId]),
    name: &str,
    fallback_file: FileId,
    return_index: usize,
) -> Option<(FileId, String, bool)> {
    let (field_file, field_ty) = owner_field(index, owner, ids, name, fallback_file)?;
    if let Some(ret) = func_type_return(&field_ty, return_index) {
        return Some((field_file, ret.to_owned(), true));
    }
    let TypeLookup::Found(found) = index.lookup_type(field_file, field_ty.trim()) else {
        return None;
    };
    let [id] = found.as_slice() else {
        return None;
    };
    let decl = index.types.get(id.idx())?;
    if decl.kind != TypeKind::Alias {
        return None;
    }
    let ret = func_type_return(decl.alias_target.as_deref()?, return_index)?;
    Some((decl.file_id, ret.to_owned(), false))
}

/// Returns the declaring file and raw `return_index`-th return type of method `method` on a
/// resolved owner type: from a concrete method, else from the interface signature
/// ([`crate::hir::MethodSig::return_types`]), else from the implementations when they all
/// declare the same type. Only overloads accepting `arity` arguments (when known) count, and
/// overloads that disagree on the type leave it unknown.
/// Returns the method-level generic type parameter names of `method` on `ids` (matching
/// `arity` when available), used to substitute explicit turbofish/generic call arguments.
fn method_type_params(
    index: &Workspace,
    ids: &[TypeId],
    method: &str,
    arity: Option<u32>,
) -> Vec<String> {
    let MethodLookup::Found(cids) = index.find_type_methods(ids, method, 0) else {
        return Vec::new();
    };
    let matching: Vec<_> = cids
        .iter()
        .filter_map(|cid| index.callables.get(cid.idx()))
        .filter(|callable| arity.is_none_or(|count| callable.accepts_arg_count(count)))
        .filter(|callable| !callable.type_params.is_empty())
        .collect();
    if let [only] = matching.as_slice() {
        return only.type_params.clone();
    }
    // Overloads that all declare the same type parameters (`<T> T read(String, Class<T>)`,
    // `<T> T read(Reader, Class<T>)`) declare those.
    if let Some((first, others)) = matching.split_first()
        && others
            .iter()
            .all(|other| other.type_params == first.type_params)
    {
        return first.type_params.clone();
    }
    let all_with_params: Vec<_> = cids
        .iter()
        .filter_map(|cid| index.callables.get(cid.idx()))
        .filter(|callable| !callable.type_params.is_empty())
        .collect();
    if let [only] = all_with_params.as_slice() {
        return only.type_params.clone();
    }
    Vec::new()
}

/// Folds interface method signatures matching `method` across `expanded` into an [`AgreedRef`],
/// preferring arity-matching signatures when present.
fn interface_sig_return<'ws>(
    index: &'ws Workspace,
    expanded: &[TypeId],
    method: &str,
    arity: Option<u32>,
    return_index: usize,
) -> AgreedRef<'ws> {
    let mut exact = AgreedRef::NoCandidates;
    let mut any_sig = AgreedRef::NoCandidates;
    for iface in expanded {
        for (file, sig) in index.interface_method_set_ref(*iface) {
            if sig.name != method {
                continue;
            }
            let Some(ret) = sig.return_types.get(return_index) else {
                continue;
            };
            let matches_arity = arity.is_none_or(|count| {
                usize::try_from(count).is_ok_and(|len| sig.param_types.len() == len)
            });
            if matches_arity {
                exact.push(*file, ret.as_str());
            } else if matches!(exact, AgreedRef::NoCandidates) {
                any_sig.push(*file, ret.as_str());
            } else {
                // Exact arity signatures already exist; fallback is unused.
            }
        }
    }
    if matches!(exact, AgreedRef::NoCandidates) {
        any_sig
    } else {
        exact
    }
}

/// Resolves the return type at `return_index` of `method` on `ids` (matching `arity` when
/// available), returning the declaring file and raw return type text.
pub(crate) fn method_return(
    index: &Workspace,
    (owner, ids): (&str, &[TypeId]),
    method: &str,
    arity: Option<u32>,
    return_index: usize,
) -> Option<(FileId, String)> {
    method_return_with_args(index, (owner, ids), method, arity, return_index, false)
}

/// [`method_return`], preserving method-level type parameter names (instead of eagerly
/// collapsing them to their trait bounds) when `has_call_type_args` is `true` so call-site
/// turbofish arguments (`table.slots_of::<Value<C>>()`) can substitute them directly.
fn method_return_with_args(
    index: &Workspace,
    (owner, ids): (&str, &[TypeId]),
    method: &str,
    arity: Option<u32>,
    return_index: usize,
    has_call_type_args: bool,
) -> Option<(FileId, String)> {
    let from_callables = |cids: &[CallableId]| -> AgreedRef<'_> {
        let mut accepted = AgreedRef::NoCandidates;
        let mut fallback = AgreedRef::NoCandidates;
        for cid in cids {
            let Some(callable) = index.callables.get(cid.idx()) else {
                continue;
            };
            let Some(ret) = callable.return_types.get(return_index) else {
                continue;
            };
            let resolved = if callable.type_params.is_empty() || has_call_type_args {
                ret.as_str()
            } else {
                let cleaned = clean_type_path(ret);
                let is_owner_param = ids
                    .iter()
                    .filter_map(|id| index.types.get(id.idx()))
                    .flat_map(|decl| decl.type_params.iter().map(|entry| type_param_name(entry)))
                    .any(|param| param == cleaned.as_ref());
                if is_owner_param {
                    ret.as_str()
                } else {
                    callable
                        .type_params
                        .iter()
                        .find(|entry| type_param_name(entry) == cleaned.as_ref())
                        .and_then(|entry| type_param_constraint(entry))
                        .unwrap_or(ret.as_str())
                }
            };
            if arity.is_none_or(|count| callable.accepts_arg_count(count)) {
                accepted.push(callable.file_id, resolved);
            } else if matches!(accepted, AgreedRef::NoCandidates) {
                fallback.push(callable.file_id, resolved);
            } else {
                // Arity-matching candidates already exist; fallback is unused.
            }
        }
        if matches!(accepted, AgreedRef::NoCandidates) {
            fallback
        } else {
            accepted
        }
    };
    let own = owner_methods(index, owner, ids, method);
    if let Ok(found) = from_callables(&arity_overloads(index, ids, method, arity, own)).settled() {
        if let Some((ret_file, ret_ty)) = found {
            let scope = if owner.is_empty() {
                ids.first()
                    .and_then(|id| index.types.get(id.idx()))
                    .map(|decl| decl.name.as_str())
            } else {
                Some(owner)
            };
            let qualified =
                nested_in_owner_scope(index, ret_file, scope, &ret_ty).unwrap_or(ret_ty);
            return Some((ret_file, qualified));
        }
        // Check inherited trait default methods (e.g. `trait Dupe { fn dupe(&self) -> Self }`)
        // before giving up on a concrete type's return type.
        if !ids.is_empty() {
            let default_ids: Vec<CallableId> = index
                .inherited_defaults(ids, method)
                .into_iter()
                .map(|(cid, _)| cid)
                .collect();
            if let Ok(Some((ret_file, ret_ty))) = from_callables(&default_ids).settled() {
                return Some((ret_file, ret_ty));
            }
        }
        // When a trait has both a required method and a blanket impl whose concrete return
        // type differs from the trait's associated-type bound, fall back to the trait's
        // declared signature rather than discarding the bound.
        let is_interface = ids.iter().any(|id| {
            index
                .types
                .get(id.idx())
                .is_some_and(|decl| decl.kind == TypeKind::Interface)
        });
        if !is_interface {
            return None;
        }
    }
    let expanded = index.expand_aliases(ids);
    if let Ok(found) = interface_sig_return(index, &expanded, method, arity, return_index).settled()
    {
        return found;
    }
    // Implementations only stand in for the interface when they all agree on the type.
    let mut agreed: Option<(FileId, String)> = None;
    for iface in &expanded {
        for impl_id in index.interface_impls_of(*iface) {
            let Ok(settled) =
                from_callables(&owner_methods(index, "", &[*impl_id], method)).settled()
            else {
                continue;
            };
            let found = settled?;
            match &agreed {
                None => agreed = Some(found),
                Some((_, first)) if normalize_type_name(first) == normalize_type_name(&found.1) => {
                }
                Some(_) => return None,
            }
        }
    }
    agreed
}

/// Resolves the peeled (`return_index = 1`) inner payload type of a Rust fallible-result
/// receiver expression (e.g. `foo().buck_error_context(...)` where `foo()` returned a single-param
/// `Result<T>` alias whose `return_index = 0` omitted `<T>` and `return_index = 1` holds `T`).
fn resolve_rust_peeled_prefix(
    index: &Workspace,
    registry: &Registry,
    (file_id, enclosing_callable, call_span): (FileId, Option<CallableId>, Span),
    prefix: &str,
    depth: u8,
) -> Option<ResolvedType> {
    if depth >= 6 {
        return None;
    }
    let trimmed = prefix.trim().trim_end_matches(['.', '?']).trim();
    if trimmed.is_empty() {
        return None;
    }
    if trimmed.ends_with(')') {
        let peeled = resolve_call_segment(
            index,
            registry,
            file_id,
            enclosing_callable,
            call_span,
            trimmed,
            1,
            depth.saturating_add(1),
        )?;
        if peeled != ResolvedType::Unknown {
            return Some(peeled);
        }
    }
    if let Some(binding) =
        find_binding_in_scope(index, file_id, enclosing_callable, call_span, trimmed)
    {
        if let BindingSource::CallReturn {
            expr,
            return_index: 0,
        } = &binding.source
        {
            let peeled = resolve_call_segment(
                index,
                registry,
                binding.file_id,
                binding.enclosing_callable,
                binding.span,
                expr,
                1,
                depth.saturating_add(1),
            )?;
            if peeled != ResolvedType::Unknown {
                return Some(peeled);
            }
        } else if let BindingSource::FieldAccess { expr } = &binding.source
            && let Some(peeled) = resolve_rust_peeled_prefix(
                index,
                registry,
                (binding.file_id, binding.enclosing_callable, binding.span),
                expr,
                depth.saturating_add(1),
            )
        {
            return Some(peeled);
        } else {
            // Other binding sources fall through to `#elem` lookup below.
        }
    }
    let elem = resolve_expr_type(
        index,
        registry,
        file_id,
        enclosing_callable,
        call_span,
        &format!("{trimmed}#elem"),
        depth.saturating_add(1),
    );
    (elem != ResolvedType::Unknown).then_some(elem)
}

/// Resolves Rust closure parameter types via inherited trait default methods or in-scope
/// workspace traits when the receiver's inherent methods did not match `callee`.
fn in_scope_rust_trait_lambda_param<'idx>(
    index: &'idx Workspace,
    registry: &Registry,
    file_id: FileId,
    (ids, callee, arg_count, arg_index, param_index): (&[TypeId], &str, u32, u32, u32),
    candidates: &mut Vec<&'idx IndexedCallable>,
) -> Option<(FileId, String)> {
    if !ids.is_empty() {
        *candidates = index
            .inherited_defaults(ids, callee)
            .into_iter()
            .filter_map(|(cid, _)| index.callables.get(cid.idx()))
            .filter(|method| method.accepts_arg_count(arg_count))
            .collect();
        if !candidates.is_empty() {
            return None;
        }
    }
    let in_scope = in_scope_rust_traits(index, file_id);
    for &tid in &in_scope {
        if let Some(decl) = index.types.get(tid.idx()) {
            candidates.extend(
                owner_methods(index, &decl.name, &[tid], callee)
                    .into_iter()
                    .filter_map(|cid| index.callables.get(cid.idx()))
                    .filter(|method| method.accepts_arg_count(arg_count)),
            );
        }
    }
    if !candidates.is_empty() {
        return None;
    }
    let mut sig_agreed: Option<((FileId, String), ResolvedType)> = None;
    for tid in in_scope {
        for (sig_file, sig) in index.interface_method_set_ref(tid) {
            if sig.name != callee
                || usize::try_from(arg_count).is_ok_and(|n| sig.param_types.len() != n)
            {
                continue;
            }
            let Some(param_str) = usize::try_from(arg_index)
                .ok()
                .and_then(|i| sig.param_types.get(i))
            else {
                continue;
            };
            let Some((pf, pty)) =
                functional_param(index, registry, *sig_file, param_str, param_index)
            else {
                continue;
            };
            let resolved = classify_type_expr(index, registry, pf, &pty);
            if resolved == ResolvedType::Unknown {
                continue;
            }
            match &sig_agreed {
                Some((_, prev)) if *prev != resolved => return None,
                Some(_) => {}
                None => sig_agreed = Some(((pf, pty), resolved)),
            }
        }
    }
    sig_agreed.map(|(found, _)| found)
}

/// Collects all workspace traits (`TypeKind::Interface`) in scope in a Rust file (local traits,
/// direct imports, and one-level glob imports).
fn in_scope_rust_traits(index: &Workspace, file_id: FileId) -> BTreeSet<TypeId> {
    let mut traits: BTreeSet<TypeId> = BTreeSet::new();
    let Some(file) = index.files.get(file_id.idx()) else {
        return traits;
    };
    if file.language_id != "rust" {
        return traits;
    }
    for &tid in index.types_in_file(file_id) {
        if index
            .types
            .get(tid.idx())
            .is_some_and(|decl| decl.kind == TypeKind::Interface)
        {
            let _: bool = traits.insert(tid);
        }
    }
    for (imp_idx, imp) in file.imports.iter().enumerate() {
        if imp.is_glob {
            if let ImportTarget::File(target) = index.import_target(file_id, imp_idx) {
                for &tid in index.types_in_file(target) {
                    if index
                        .types
                        .get(tid.idx())
                        .is_some_and(|decl| decl.kind == TypeKind::Interface)
                    {
                        let _: bool = traits.insert(tid);
                    }
                }
            }
            continue;
        }
        let local = imp
            .alias
            .as_deref()
            .or(imp.symbol.as_deref())
            .unwrap_or(imp.path.as_str());
        if let TypeLookup::Found(ids) = index.lookup_type(file_id, local) {
            for id in ids {
                if index
                    .types
                    .get(id.idx())
                    .is_some_and(|decl| decl.kind == TypeKind::Interface)
                {
                    let _: bool = traits.insert(id);
                }
            }
        }
    }
    traits
}

/// Resolves the return type of a Rust trait method call (`x.ext_method()`) via in-scope
/// workspace traits when the receiver type itself does not declare or inherit the method
/// (e.g. blanket impls `impl<T> Trait for Arc<T>` or cross-crate extension traits).
fn in_scope_rust_trait_method_return(
    index: &Workspace,
    file_id: FileId,
    method: &str,
    arity: Option<u32>,
    return_index: usize,
    has_call_type_args: bool,
) -> Option<(FileId, String)> {
    let file = index.files.get(file_id.idx())?;
    if file.language_id != "rust"
        || index.callables_named(method).is_none()
        || matches!(
            method,
            "clone"
                | "fmt"
                | "hash"
                | "eq"
                | "ne"
                | "cmp"
                | "partial_cmp"
                | "default"
                | "from"
                | "into"
                | "try_from"
                | "try_into"
                | "deref"
                | "deref_mut"
                | "drop"
                | "as_ref"
                | "as_mut"
                | "borrow"
                | "borrow_mut"
                | "to_string"
                | "to_owned"
                | "next"
                | "size_hint"
                | "index"
                | "index_mut"
                | "serialize"
                | "deserialize"
                | "read"
                | "write"
                | "flush"
                | "poll"
        )
    {
        return None;
    }
    let traits = in_scope_rust_traits(index, file_id);
    let mut agreed: Option<(FileId, String)> = None;
    for tid in traits {
        let Some(decl) = index.types.get(tid.idx()) else {
            continue;
        };
        let Some(mut found) = method_return_with_args(
            index,
            (&decl.name, &[tid]),
            method,
            arity,
            return_index,
            has_call_type_args,
        ) else {
            continue;
        };
        let ret_clean = clean_type_path(&found.1);
        let ret_param = ret_clean.strip_suffix("#generic").unwrap_or(&ret_clean);
        if let [only_param] = decl.type_params.as_slice()
            && ret_param == type_param_name(only_param)
        {
            "Self".clone_into(&mut found.1);
        }
        match &agreed {
            None => agreed = Some(found),
            Some((_, prev)) if normalize_type_name(prev) == normalize_type_name(&found.1) => {}
            Some(_) => return None,
        }
    }
    agreed
}

/// Returns the declaring file and raw type of field `field` on a resolved owner type.
pub(crate) fn owner_field(
    index: &Workspace,
    owner: &str,
    ids: &[TypeId],
    field: &str,
    fallback_file: FileId,
) -> Option<(FileId, String)> {
    if ids.is_empty() {
        return index
            .find_field_type(owner, field, 0)
            .filter(|ty| !ty.is_empty())
            .map(|ty| (fallback_file, ty));
    }
    // A field typed by its assigned value has no declared type; see [`field_value_type`].
    if let Some(found) = index
        .find_type_field(ids, field, 0)
        .filter(|(_, ty)| !ty.is_empty())
    {
        return Some(found);
    }
    // Cross-file extension computed properties (`is_property == true`) are indexed as callables
    // on `owner_type` rather than fields on the primary `TypeDecl`.
    let mut agreed: Option<(FileId, String)> = None;
    for cid in owner_methods(index, owner, ids, field) {
        let Some(callable) = index.callables.get(cid.idx()) else {
            continue;
        };
        if !callable.is_property {
            continue;
        }
        let Some(raw_ret) = callable.return_types.first().filter(|ty| !ty.is_empty()) else {
            continue;
        };
        let ret = nested_in_owner_scope(
            index,
            callable.file_id,
            callable.owner_type.as_deref(),
            raw_ret,
        )
        .unwrap_or_else(|| raw_ret.clone());
        match &agreed {
            Some((_, prev)) if prev != &ret => return None,
            Some(_) => {}
            None => agreed = Some((callable.file_id, ret)),
        }
    }
    agreed
}

/// The type of a field typed by the value assigned to it (`self.console = get_console()`),
/// on `ids` or the bases they embed: the value resolved in the declaring file. With an
/// `element_suffix` (`[k]`), what those index groups read from the value
/// ([`indexed_source_value`]).
fn field_value_type(
    index: &Workspace,
    registry: &Registry,
    ids: &[TypeId],
    (field, element_suffix): (&str, Option<&str>),
    depth: u8,
) -> ResolvedType {
    if depth > 12 {
        return ResolvedType::Unknown;
    }
    for id in ids {
        let Some(decl) = index.types.get(id.idx()) else {
            continue;
        };
        if let Some(named) = decl
            .fields
            .iter()
            .find(|candidate| candidate.name.as_deref() == Some(field))
        {
            return named.value.as_ref().map_or(ResolvedType::Unknown, |value| {
                let whole = resolve_binding_source(
                    index,
                    registry,
                    decl.file_id,
                    None,
                    named.span,
                    value,
                    depth.saturating_add(1),
                );
                match element_suffix {
                    Some(suffix) => indexed_source_value(
                        index,
                        registry,
                        (decl.file_id, None, named.span),
                        value,
                        (suffix, &whole),
                        depth,
                    ),
                    None => whole,
                }
            });
        }
        for base in decl
            .fields
            .iter()
            .filter(|candidate| candidate.name.is_none())
        {
            if let TypeLookup::Found(found) = index.lookup_type(decl.file_id, &base.type_name) {
                let bases: Vec<TypeId> = found.into_iter().filter(|other| other != id).collect();
                let inherited = field_value_type(
                    index,
                    registry,
                    &bases,
                    (field, element_suffix),
                    depth.saturating_add(1),
                );
                if inherited != ResolvedType::Unknown {
                    return inherited;
                }
            }
        }
    }
    ResolvedType::Unknown
}

/// A declared type with a generic's type parameters replaced by concrete arguments.
enum Substitution<'text> {
    /// No parameter occurs: the text as declared.
    Declared(&'text str),
    /// The type is a parameter (`T`, `*T`, `[]T`): its argument and the file that wrote it.
    Argument(FileId, &'text str),
    /// A parameterized container (`*SortedSet[T]` -> `SortedSet[ClassName]`), with each
    /// argument and the file that wrote it.
    Container(String, Vec<(FileId, String)>),
}

/// Classifies `raw`, declared in `decl_file`, with the generic `(params, args)` substituted.
fn instantiate(
    index: &Workspace,
    registry: &Registry,
    decl_file: FileId,
    raw: &str,
    (params, args): (&[String], &[(FileId, String)]),
) -> ResolvedType {
    let substituted = substitute_type_params(raw, decl_file, params, args);
    classify_substituted(index, registry, decl_file, substituted)
}

/// Generic type arguments written in `file_id`'s `expr` (`Map[K, V]`, `make<T>()`).
fn written_type_args(file_id: FileId, expr: &str) -> Vec<(FileId, String)> {
    let mut args = Vec::new();
    for_each_bracket_arg(expr, |arg| args.push((file_id, arg.to_owned())));
    args
}

/// Substitutes `owner_type_args` into any anonymous/embedded supertype (`field.name.is_none()`)
/// of `ids` whose `type_name` mentions one of the owner's declared type parameters (e.g.,
/// `impl<T> Deref for Wrap<T> { type Target = T; }` -> `Field(None, "T")`, or `Field(None, "Inner<T>")`).
///
/// Returns the resolved internal target types, excluding `ids` themselves to avoid cycles.
pub(crate) fn substituted_embedded_bases(
    index: &Workspace,
    registry: &Registry,
    ids: &[TypeId],
    owner_type_args: &[(FileId, String)],
) -> Vec<InternalType> {
    if owner_type_args.is_empty() || ids.is_empty() {
        return Vec::new();
    }
    let mut out: Vec<InternalType> = Vec::new();
    for id in ids {
        let Some(decl) = index.types.get(id.idx()) else {
            continue;
        };
        if decl.type_params.is_empty() {
            continue;
        }
        let params: Vec<String> = decl
            .type_params
            .iter()
            .map(|param| type_param_name(param).to_owned())
            .collect();
        for base_name in decl
            .fields
            .iter()
            .filter(|field| field.name.is_none())
            .map(|field| field.type_name.as_str())
            .chain(decl.alias_target.as_deref())
        {
            let sub = substitute_type_params(base_name, decl.file_id, &params, owner_type_args);
            if matches!(sub, Substitution::Declared(_)) {
                continue;
            }
            let ResolvedType::Internal(target) =
                classify_substituted(index, registry, decl.file_id, sub)
            else {
                continue;
            };
            if target.ids.is_empty() || target.ids.iter().all(|tid| ids.contains(tid)) {
                continue;
            }
            if !out.iter().any(|existing| existing.ids == target.ids) {
                out.push(*target);
            }
        }
    }
    out
}

/// Replaces `type_params` in `raw` (declared in `decl_file`) with `type_args`.
fn substitute_type_params<'text>(
    raw: &'text str,
    decl_file: FileId,
    type_params: &'text [String],
    type_args: &'text [(FileId, String)],
) -> Substitution<'text> {
    substitute_type_params_depth(raw, decl_file, type_params, type_args, 0)
}

/// Depth-bounded worker for [`substitute_type_params`] supporting nested generic arguments
/// (e.g., `Spanned<StmtP<P>>` with `P -> Payload`).
fn substitute_type_params_depth<'text>(
    raw: &'text str,
    decl_file: FileId,
    type_params: &'text [String],
    type_args: &'text [(FileId, String)],
    depth: u8,
) -> Substitution<'text> {
    if type_params.is_empty() || depth >= 4 {
        return Substitution::Declared(raw);
    }

    let trimmed = raw
        .trim()
        .trim_start_matches(['*', '&'])
        .trim_start_matches("[]")
        .trim();

    // Direct match: `[]T` or `*T` -> `types.ClassName`, or fall back to `"T: Bound"` when no
    // call-site type argument was supplied.
    for (idx, param) in type_params.iter().enumerate() {
        let (pname, pbound) = param
            .split_once(": ")
            .map_or((param.as_str(), None), |(name, bound)| (name, Some(bound)));
        if trimmed == pname {
            if let Some((file, arg)) = type_args.get(idx)
                && !arg.is_empty()
            {
                return Substitution::Argument(*file, arg.as_str());
            }
            if let Some(bound) = pbound {
                return Substitution::Declared(bound);
            }
        }
    }

    if type_args.is_empty() {
        return Substitution::Declared(raw);
    }

    // Parameterized container match: `*SortedSet[T]` -> `SortedSet[types.ClassName]`,
    // and nested generics (`Spanned<StmtP<P>>` -> `Spanned[StmtP[Payload]]`).
    let inner_args = extract_bracket_args(raw);
    if !inner_args.is_empty() {
        let base = raw.split(['[', '<']).next().unwrap_or(raw).trim();
        let mut changed = false;
        let replaced: Vec<(FileId, String)> = inner_args
            .iter()
            .map(|&arg| {
                if let Some((_, concrete)) = type_params
                    .iter()
                    .zip(type_args.iter())
                    .find(|(param, _)| arg.trim() == param.as_str())
                {
                    changed = true;
                    return concrete.clone();
                }
                if arg.contains(['<', '[']) {
                    match substitute_type_params_depth(
                        arg,
                        decl_file,
                        type_params,
                        type_args,
                        depth.saturating_add(1),
                    ) {
                        Substitution::Argument(file, concrete) => {
                            changed = true;
                            return (file, concrete.to_owned());
                        }
                        Substitution::Container(nested_text, _) => {
                            changed = true;
                            return (decl_file, nested_text);
                        }
                        Substitution::Declared(_) => {}
                    }
                }
                (decl_file, arg.to_owned())
            })
            .collect();
        if !changed {
            return Substitution::Declared(raw);
        }
        let text = format!(
            "{base}[{}]",
            replaced
                .iter()
                .map(|(_, arg)| arg.as_str())
                .collect::<Vec<_>>()
                .join(", ")
        );
        return Substitution::Container(text, replaced);
    }

    Substitution::Declared(raw)
}

/// Invokes `visit` for each comma-separated generic type argument inside `[...]` or `<...>`,
/// without allocating an intermediate `Vec`.
pub(crate) fn for_each_bracket_arg<'expr>(expr: &'expr str, mut visit: impl FnMut(&'expr str)) {
    let bytes = expr.as_bytes();
    let mut start = None;
    let mut open_ch = b'<';
    let mut close_ch = b'>';
    for (idx, &byte) in bytes.iter().enumerate() {
        if byte == b'(' {
            break;
        }
        if byte == b'[' || byte == b'<' {
            start = Some(idx);
            open_ch = byte;
            close_ch = if byte == b'[' { b']' } else { b'>' };
            break;
        }
    }
    let Some(open_idx) = start else {
        return;
    };
    let mut depth = 1_usize;
    let mut paren_depth = 0_usize;
    let mut other_bracket_depth = 0_usize;
    let mut seg_start = open_idx.saturating_add(1);
    let mut idx = seg_start;
    // Buffer up to 4 slices inline so we only emit when the closing bracket balances.
    let mut inline_buf = [""; 4];
    let mut inline_len = 0_usize;
    let mut heap_buf: Option<Vec<&'expr str>> = None;
    let mut push_part = |part: &'expr str| {
        if let Some(vec) = heap_buf.as_mut() {
            vec.push(part);
        } else if let Some(slot) = inline_buf.get_mut(inline_len) {
            *slot = part;
            inline_len = inline_len.saturating_add(1);
        } else {
            let mut vec = Vec::with_capacity(inline_buf.len().saturating_add(4));
            vec.extend_from_slice(&inline_buf);
            vec.push(part);
            heap_buf = Some(vec);
        }
    };
    while let Some(&byte) = bytes.get(idx) {
        // Skip `->` so the `>` in a function return type never closes `<`.
        if byte == b'-' && bytes.get(idx.saturating_add(1)) == Some(&b'>') {
            idx = idx.saturating_add(2);
            continue;
        }
        if byte == b'(' {
            paren_depth = paren_depth.saturating_add(1);
        } else if byte == b')' {
            paren_depth = paren_depth.saturating_sub(1);
        } else if byte == open_ch {
            depth = depth.saturating_add(1);
        } else if byte == close_ch {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                if let Some(part) = expr.get(seg_start..idx) {
                    let trimmed = part.trim();
                    if !trimmed.is_empty() {
                        push_part(trimmed);
                    }
                }
                if let Some(vec) = heap_buf {
                    for part in vec {
                        visit(part);
                    }
                } else {
                    for &part in inline_buf.get(..inline_len).unwrap_or(&[]) {
                        visit(part);
                    }
                }
                return;
            }
        } else if byte == b'[' || byte == b'<' {
            other_bracket_depth = other_bracket_depth.saturating_add(1);
        } else if byte == b']' || byte == b'>' {
            other_bracket_depth = other_bracket_depth.saturating_sub(1);
        } else if byte == b',' && depth == 1 && paren_depth == 0 && other_bracket_depth == 0 {
            if let Some(part) = expr.get(seg_start..idx) {
                let trimmed = part.trim();
                if !trimmed.is_empty() {
                    push_part(trimmed);
                }
            }
            seg_start = idx.saturating_add(1);
        } else {
            // Ordinary type text character.
        }
        idx = idx.saturating_add(1);
    }
}

/// Extracts comma-separated generic type arguments inside `[...]` or `<...>`.
fn extract_bracket_args(expr: &str) -> Vec<&str> {
    let mut out = Vec::new();
    for_each_bracket_arg(expr, |arg| out.push(arg));
    out
}

/// The type a call of the generated name `callee` through its module returns: what the
/// generator fixes for a free function (Go `userpb.NewUserServiceClient(conn)` is a
/// `UserServiceClient`, [`GeneratedRole::Function`]), and for a generated type the value it
/// constructs or converts to (Python `user_pb2_grpc.UserServiceStub(channel)`,
/// `user_pb2.GetUserRequest(id = ..)`). A registration function returns nothing.
fn generated_function_return(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    callee: &str,
) -> Option<ResolvedType> {
    if index.generated_types.is_empty() {
        return None;
    }
    let face = generated_face(callee);
    let lang = index.files.get(file_id.idx())?.language_id;
    let functions = index.lookup_generated_as(file_id, callee, GeneratedRole::Function);
    if !functions.is_empty() {
        let extras = &index.generated_extras;
        if let Some(shape) = extras.shape(&functions, lang, face, hir::GENERATED_CALL_MEMBER) {
            let slot = generated::slot_of(shape, 0);
            return Some(generated_slot_value(index, registry, &functions, slot));
        }
        let decl = functions.first().and_then(|id| index.types.get(id.idx()))?;
        return Some(ResolvedType::internal(
            decl.name.clone(),
            Vec::new(),
            functions,
        ));
    }
    for role in [GeneratedRole::Registrar, GeneratedRole::Descriptor] {
        if !index.lookup_generated_as(file_id, callee, role).is_empty() {
            return None;
        }
    }
    let ids = index.lookup_generated(file_id, callee);
    (!ids.is_empty()).then(|| ResolvedType::internal(face.to_owned(), Vec::new(), ids))
}

/// The value the shape slot `slot` ([`hir::GENERATED_SHAPE_GRAMMAR`]) describes, for a
/// member of the generated declarations `ids`: a value still inside runtime layers is named
/// by them ([`generated::WRAPPED_PREFIX`]); a message is the declaration its proto type text
/// names in the `.proto` file of `ids`.
fn generated_slot_value(
    index: &Workspace,
    registry: &Registry,
    ids: &[TypeId],
    slot: &str,
) -> ResolvedType {
    let layers = generated::layers_of(slot);
    let rest = slot.get(layers.len()..).unwrap_or("");
    let message = |text: &str| {
        let decl = ids.first().and_then(|id| index.types.get(id.idx()))?;
        match classify_type_expr(index, registry, decl.file_id, text) {
            ResolvedType::Internal(inner) if !inner.ids.is_empty() => Some(inner),
            ResolvedType::Internal(_)
            | ResolvedType::Package(_)
            | ResolvedType::External {
                is_stdlib: _,
                origin: _,
                member: _,
            }
            | ResolvedType::Union(_)
            | ResolvedType::Builtin
            | ResolvedType::InterfaceLiteral(_)
            | ResolvedType::Unknown => None,
        }
    };
    let wrapped = |marker: &str, target_ids: Vec<TypeId>| {
        ResolvedType::internal(
            format!("{}{layers}{marker}", generated::WRAPPED_PREFIX),
            Vec::new(),
            target_ids,
        )
    };
    match generated::target_of(rest) {
        generated::Target::Message(text) => match (message(text), layers.is_empty()) {
            (Some(inner), true) => ResolvedType::Internal(inner),
            (Some(inner), false) => wrapped("=", inner.ids),
            // A message the workspace does not declare (`google.protobuf.Empty`).
            (None, true) => ResolvedType::Unknown,
            (None, false) => {
                if text.is_empty() {
                    wrapped("", ids.to_vec())
                } else {
                    wrapped(&format!("={text}"), ids.to_vec())
                }
            }
        },
        generated::Target::Name(name) if layers.is_empty() => {
            ResolvedType::internal(name.to_owned(), Vec::new(), ids.to_vec())
        }
        generated::Target::Name(_) | generated::Target::Builtin | generated::Target::Nothing
            if !layers.is_empty() =>
        {
            wrapped(rest, ids.to_vec())
        }
        generated::Target::Builtin => ResolvedType::Builtin,
        generated::Target::Name(_) | generated::Target::Nothing => ResolvedType::Unknown,
    }
}

/// A generated value as its members are looked up: `owner` and `ids` themselves, or, for a
/// generated name that only renames a runtime type (Go `Chat_ListServer`, a
/// `grpc.ServerStreamingServer[Msg]`: the name's [`hir::GENERATED_SELF_MEMBER`] shape), the
/// wrapped value that shape describes.
pub(crate) fn generated_value<'own>(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    owner: &'own str,
    ids: &'own [TypeId],
) -> (Cow<'own, str>, Cow<'own, [TypeId]>) {
    let as_is = (Cow::Borrowed(owner), Cow::Borrowed(ids));
    if owner.starts_with(generated::WRAPPED_PREFIX) {
        return as_is;
    }
    let Some(lang) = index.files.get(file_id.idx()).map(|file| file.language_id) else {
        return as_is;
    };
    let face = generated_face(owner);
    let Some(shape) = index
        .generated_extras
        .shape(ids, lang, face, hir::GENERATED_SELF_MEMBER)
    else {
        return as_is;
    };
    match generated_slot_value(index, registry, ids, generated::slot_of(shape, 0)) {
        ResolvedType::Internal(inner) => (Cow::Owned(inner.name), Cow::Owned(inner.ids)),
        ResolvedType::Package(_)
        | ResolvedType::External {
            is_stdlib: _,
            origin: _,
            member: _,
        }
        | ResolvedType::Union(_)
        | ResolvedType::Builtin
        | ResolvedType::InterfaceLiteral(_)
        | ResolvedType::Unknown => as_is,
    }
}

/// What the member `method` of the wrapped generated value `spec` (the name after
/// [`generated::WRAPPED_PREFIX`]) with target declarations `ids` returns in return slot
/// `slot`: the rest of the value for a member the outermost layer yields, the layer type's
/// own unknown member otherwise. `Err` hands back the generated name and member to look up
/// instead, when every layer left is see-through and does not yield `method`.
fn wrapped_member_return<'spec>(
    spec: &'spec str,
    ids: &[TypeId],
    index: &Workspace,
    method: &str,
    slot: usize,
) -> Result<ResolvedType, &'spec str> {
    let mut rest = spec;
    while let Some((layer, inner)) = generated::split_layer(rest) {
        match layer.yield_of(method) {
            generated::Yield::Inner { extra_slots } => {
                if extra_slots && slot > 0 {
                    return Ok(ResolvedType::Builtin);
                }
                if generated::split_layer(inner).is_some() {
                    return Ok(ResolvedType::internal(
                        format!("{}{inner}", generated::WRAPPED_PREFIX),
                        Vec::new(),
                        ids.to_vec(),
                    ));
                }
                return Ok(match generated::target_of(inner) {
                    generated::Target::Message(text) => {
                        if text.is_empty() {
                            ids.first().and_then(|id| index.types.get(id.idx())).map_or(
                                ResolvedType::Unknown,
                                |decl| {
                                    ResolvedType::internal(
                                        decl.name.clone(),
                                        Vec::new(),
                                        ids.to_vec(),
                                    )
                                },
                            )
                        } else {
                            ResolvedType::Unknown
                        }
                    }
                    generated::Target::Name(name) => {
                        ResolvedType::internal(name.to_owned(), Vec::new(), ids.to_vec())
                    }
                    generated::Target::Builtin => ResolvedType::Builtin,
                    generated::Target::Nothing => ResolvedType::Unknown,
                });
            }
            generated::Yield::Opaque if layer.transparent => rest = inner,
            generated::Yield::Opaque => {
                return Ok(ResolvedType::External {
                    is_stdlib: layer.is_stdlib,
                    origin: layer.origin.to_owned(),
                    member: Some(format!("{}.{method}", layer.type_name)),
                });
            }
        }
    }
    match generated::target_of(rest) {
        generated::Target::Name(name) => Err(name),
        generated::Target::Message(_) => Err(""),
        generated::Target::Builtin => Ok(ResolvedType::Builtin),
        generated::Target::Nothing => Ok(ResolvedType::Unknown),
    }
}

/// What a generated stub call returns when the extractor recorded it as the type its callee
/// names (`call = stub.List(req)` in a language where a call and a construction read the
/// same): `type_name` is `<value>.<method>`, with the value a generated one. `None` for
/// anything else.
fn generated_call_as_type(
    index: &Workspace,
    registry: &Registry,
    (file_id, enclosing_callable, call_span): (FileId, Option<CallableId>, Span),
    type_name: &str,
    depth: u8,
) -> Option<ResolvedType> {
    if index.generated_rpcs.is_empty() || depth >= 4 {
        return None;
    }
    let (value, method) = type_name.rsplit_once('.')?;
    let ResolvedType::Internal(inner) = resolve_expr_type(
        index,
        registry,
        file_id,
        enclosing_callable,
        call_span,
        value,
        depth.saturating_add(1),
    ) else {
        return None;
    };
    if !index.is_generated_reference(file_id, &inner.ids) {
        return None;
    }
    generated_member_return(
        index,
        registry,
        file_id,
        (&inner.name, &inner.ids),
        method,
        0,
    )
}

/// The element a loop over a generated stream handle binds (Python `for item in
/// stub.List(req)`): what the handle's iteration member yields. `None` when `collection` is
/// no value inside a generated runtime layer, or the layer is not iterated.
fn generated_stream_element(
    index: &Workspace,
    registry: &Registry,
    (file_id, enclosing_callable, call_span): (FileId, Option<CallableId>, Span),
    collection: &str,
    depth: u8,
) -> Option<ResolvedType> {
    if index.generated_rpcs.is_empty() || depth >= 4 || !collection.ends_with(')') {
        return None;
    }
    let ResolvedType::Internal(inner) = resolve_expr_type(
        index,
        registry,
        file_id,
        enclosing_callable,
        call_span,
        collection,
        depth.saturating_add(1),
    ) else {
        return None;
    };
    let spec = inner.name.strip_prefix(generated::WRAPPED_PREFIX)?;
    let (layer, _) = generated::split_layer(spec)?;
    let iterated = ["__next__", "__anext__"].into_iter().find(|member| {
        matches!(
            layer.yield_of(member),
            generated::Yield::Inner { extra_slots: _ }
        )
    })?;
    wrapped_member_return(spec, &inner.ids, index, iterated, 0).ok()
}

/// The type of the generated method `name` of a generated value read without being called
/// (`stub.Get.future(req)`): the shape the generator gives the member as a value
/// ([`hir::GENERATED_VALUE_SUFFIX`]), else nothing typed. In no case what calling it would
/// return. `None` for any other member (a field, a member of a runtime layer).
fn generated_member_read(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    (owner, ids): (&str, &[TypeId]),
    name: &str,
) -> Option<ResolvedType> {
    let lang = index.files.get(file_id.idx())?.language_id;
    let (value, value_ids) = generated_value(index, registry, file_id, owner, ids);
    if value.starts_with(generated::WRAPPED_PREFIX) {
        return None;
    }
    let extras = &index.generated_extras;
    let face = generated_face(value.as_ref());
    let read = format!("{name}{}", hir::GENERATED_VALUE_SUFFIX);
    if let Some(shape) = extras.shape(value_ids.as_ref(), lang, face, &read) {
        let slot = generated::slot_of(shape, 0);
        let mut val = generated_slot_value(index, registry, value_ids.as_ref(), slot);
        if lang == "python"
            && let ResolvedType::Internal(inner) = &mut val
        {
            inner.generated_member = Some(name.to_owned());
        }
        return Some(val);
    }
    extras
        .shape(value_ids.as_ref(), lang, face, name)
        .map(|_| ResolvedType::Unknown)
}

/// What Python gRPC `MultiCallable` `.future(...)` / `.with_call(...)` returns in slot `slot`:
/// `[grpc|Future|result]=<Resp>` for `.future()`, and `<Resp>` / `[grpc|Call|]` for
/// `.with_call()`.
fn generated_multicallable_return(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    ids: &[TypeId],
    rpc_method: &str,
    method_name: &str,
    slot: usize,
) -> Option<ResolvedType> {
    let lang = index.files.get(file_id.idx())?.language_id;
    if lang != "python" || !matches!(method_name, "future" | "with_call") {
        return None;
    }
    let lang_owned = lang.to_owned();
    let rpc_owned = rpc_method.to_owned();
    let mut resp_type: Option<String> = None;
    for &id in ids {
        for &rpc in index
            .generated_rpcs
            .get(&(id, lang_owned.clone(), rpc_owned.clone()))
            .into_iter()
            .flatten()
        {
            if let Some(callable) = index.callables.get(rpc.idx())
                && let Some(ret) = callable.return_types.first()
            {
                if resp_type.as_ref().is_some_and(|prev| prev != ret) {
                    return None;
                }
                resp_type = Some(ret.clone());
            }
        }
    }
    let ret = resp_type?;
    let slot_shape = match method_name {
        "future" => format!("[grpc|Future|result]={ret}"),
        "with_call" => {
            if slot == 0 {
                format!("={ret}")
            } else {
                "[grpc|Call|]".to_owned()
            }
        }
        _ => return None,
    };
    Some(generated_slot_value(index, registry, ids, &slot_shape))
}

/// The type a member call on a generated value (`owner` naming it, `ids` declared in another
/// language than `file_id`) returns in return slot `slot`, so chains stay typed:
/// - what the generator fixes for the member ([`hir::GeneratedName::returns`]: a stub method
///   returns its rpc's response, or the stream handle, future or `Result` around it, by
///   language and rpc kind; a factory the stub);
/// - for a value still inside a runtime layer, the rest of it from a member that layer
///   yields (`stream.Recv()`), nothing typed from any other;
/// - an accessor (`getFoo`, `GetFoo`, `foo`, `has_foo`) the declared field's type;
/// - any other member (builders, setters, `build`) the generated value itself.
fn generated_member_return(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    (written_owner, written_ids): (&str, &[TypeId]),
    method_name: &str,
    slot: usize,
) -> Option<ResolvedType> {
    let lang = index.files.get(file_id.idx())?.language_id;
    let (value, value_ids) = generated_value(index, registry, file_id, written_owner, written_ids);
    let (owner, ids) = (value.as_ref(), value_ids.as_ref());
    let mut face = generated_face(owner);
    if let Some(spec) = owner.strip_prefix(generated::WRAPPED_PREFIX) {
        match wrapped_member_return(spec, ids, index, method_name, slot) {
            Ok(resolved) => return Some(resolved),
            Err(inner) => face = inner,
        }
    }
    if let Some(shape) = index.generated_extras.shape(ids, lang, face, method_name) {
        let slot_text = generated::slot_of(shape, slot);
        return Some(generated_slot_value(index, registry, ids, slot_text));
    }
    if !index.generated_rpcs.is_empty() {
        let lang_owned = lang.to_owned();
        let method_owned = method_name.to_owned();
        for id in ids {
            for rpc in index
                .generated_rpcs
                .get(&(*id, lang_owned.clone(), method_owned.clone()))
                .map_or(&[][..], Vec::as_slice)
            {
                // A stub the generator's shapes do not cover: the rpc's response.
                if let Some(callable) = index.callables.get(rpc.idx())
                    && let Some(ret) = callable.return_types.first()
                {
                    return Some(classify_type_expr(index, registry, callable.file_id, ret));
                }
            }
        }
    }
    let squash = |text: &str| text.replace('_', "").to_ascii_lowercase();
    let member = squash(method_name);
    if let Some(flag) = member.strip_prefix("has")
        && field_of(index, ids, flag).is_some()
    {
        return Some(ResolvedType::Builtin);
    }
    let accessor = member.strip_prefix("get").unwrap_or(&member);
    if let Some((decl_file, field_type)) = field_of(index, ids, accessor) {
        let resolved = classify_type_expr(index, registry, decl_file, &field_type);
        return Some(match resolved {
            internal @ ResolvedType::Internal(_) => internal,
            union @ ResolvedType::Union(_) => union,
            ResolvedType::Package(_)
            | ResolvedType::External {
                is_stdlib: _,
                origin: _,
                member: _,
            }
            | ResolvedType::Builtin
            | ResolvedType::InterfaceLiteral(_)
            | ResolvedType::Unknown => ResolvedType::External {
                is_stdlib: true,
                origin: field_type,
                member: None,
            },
        });
    }
    // The value itself, under the generated name it has (a stub stays that stub flavour).
    let name = if face.is_empty() {
        ids.first()
            .and_then(|id| index.types.get(id.idx()))
            .map(|decl| decl.name.clone())?
    } else {
        face.to_owned()
    };
    Some(ResolvedType::internal(name, Vec::new(), ids.to_vec()))
}

/// Whether `name` with `'_'` removed equals `squashed` ASCII case-insensitively.
fn eq_ignore_underscores_ascii_case(name: &str, squashed: &str) -> bool {
    let mut left = name.bytes().filter(|&byte| byte != b'_');
    let mut right = squashed.bytes();
    loop {
        match (left.next(), right.next()) {
            (Some(lhs), Some(rhs)) if lhs.eq_ignore_ascii_case(&rhs) => {}
            (None, None) => return true,
            _ => return false,
        }
    }
}

/// The declaring file and type of the field of `ids` whose name, without `_` and
/// case-insensitively, is `squashed`.
fn field_of(index: &Workspace, ids: &[TypeId], squashed: &str) -> Option<(FileId, String)> {
    ids.iter()
        .filter_map(|id| index.types.get(id.idx()))
        .find_map(|decl| {
            decl.fields
                .iter()
                .find(|field| {
                    field
                        .name
                        .as_deref()
                        .is_some_and(|name| eq_ignore_underscores_ascii_case(name, squashed))
                })
                .map(|field| (decl.file_id, field.type_name.clone()))
        })
}

/// Classifies a raw type expression (e.g. `"*SortedSet[types.ClassName]"`, `"fmt.State"`,
/// or `"error"`) into `Internal`, `External`, or `Builtin`.
pub(crate) fn classify_type_expr(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    raw: &str,
) -> ResolvedType {
    let epoch = index.lookup_memo_epoch;
    if epoch == 0 {
        return classify_type_expr_within(index, registry, file_id, raw, 0);
    }
    let recording = dep::is_recording();
    let hit = CLASSIFY_TYPE_MEMO.with_borrow_mut(|memo| {
        if memo.0 != epoch {
            memo.0 = epoch;
            memo.1.clear();
        }
        let (found, deps) = memo.1.get(file_id.idx())?.get(raw)?;
        if recording {
            let saved = (*deps)?;
            if !dep::replay_slab(epoch, saved) {
                return None;
            }
        }
        Some(found.clone())
    });
    if let Some(found) = hit {
        return found;
    }
    let mark = dep::begin_memo_frame();
    let resolved = classify_type_expr_within(index, registry, file_id, raw, 0);
    let deps = dep::finish_memo_frame_slab(epoch, mark);
    CLASSIFY_TYPE_MEMO.with_borrow_mut(|memo| {
        if memo.0 == epoch {
            let idx = file_id.idx();
            if memo.1.len() <= idx {
                memo.1
                    .resize_with(idx.saturating_add(1), FxHashMap::default);
            }
            if let Some(slot) = memo.1.get_mut(idx) {
                drop(slot.insert(raw.to_owned(), (resolved.clone(), deps)));
            }
        }
    });
    resolved
}

/// How many union aliases (`LN = Union[Leaf, Node]`) one type expression is expanded through.
const MAX_UNION_ALIAS_DEPTH: u8 = 3;

/// [`classify_type_expr`], `aliases` union aliases deep.
#[expect(
    clippy::cognitive_complexity,
    clippy::too_many_lines,
    reason = "classifies builtins, unions, workspace types, parameterized aliases, and externals"
)]
fn classify_type_expr_within(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    raw: &str,
    aliases: u8,
) -> ResolvedType {
    let cleaned = clean_raw_type(raw);
    // An untyped parameter's binding (`def f(conn)`) only shadows: its value has no type.
    if cleaned.is_empty() {
        return ResolvedType::Unknown;
    }
    let language = file_language(index, file_id);
    if cleaned.ends_with("#assoc")
        && let Some(bound) = associated_type_bound(index, registry, file_id, cleaned)
    {
        return bound;
    }
    // Go's predeclared `error`; elsewhere `error` is an ordinary name (a Rust module, a local).
    if cleaned.starts_with("interface{")
        && let Some(methods) = index
            .files
            .get(file_id.idx())
            .and_then(|file| registry.by_id(file.language_id))
            .and_then(|adapter| adapter.interface_literal_methods(cleaned))
    {
        return ResolvedType::interface_literal(file_id, methods);
    }
    if cleaned == "error" && language == Some("go")
        || cleaned.starts_with("func(")
        || cleaned.starts_with("interface{")
    {
        return ResolvedType::Builtin;
    }
    if let Some(members) = union_members(language, cleaned) {
        return classify_union(index, registry, file_id, &members, aliases);
    }
    // A top type (`Any`, `any`, `unknown`, `object`) says nothing about the value: never the
    // module that declares it (`typing`) nor anything else a call on it could be named by.
    if is_top_type(language, cleaned)
        && !matches!(index.lookup_type(file_id, cleaned), TypeLookup::Found(_))
    {
        return ResolvedType::Unknown;
    }

    // Rust smart-pointer wrappers (`Arc<T>`, `Rc<T>`, `Box<T>`, `Pin<T>`): unwrap to `T` when
    // the wrapper is not itself a workspace type, recording the wrapper name on `InternalType`
    // so trait impls on the wrapper itself (`impl<T> Trait for Arc<T>`) remain reachable.
    if language == Some("rust")
        && let Some((is_std_prefixed, wrapper_name, inner_arg)) = split_rust_smart_pointer(cleaned)
        && (is_std_prefixed
            || !matches!(
                index.lookup_type(file_id, wrapper_name),
                TypeLookup::Found(_)
            ))
    {
        let resolved = classify_type_expr_within(index, registry, file_id, inner_arg, aliases);
        return match resolved {
            ResolvedType::Internal(mut inner) => {
                if !inner.wrappers.iter().any(|w| w == wrapper_name) {
                    inner.wrappers.push(wrapper_name.to_owned());
                }
                ResolvedType::Internal(inner)
            }
            ResolvedType::Union(mut members) => {
                for member in &mut members {
                    if let ResolvedType::Internal(inner) = member
                        && !inner.wrappers.iter().any(|w| w == wrapper_name)
                    {
                        inner.wrappers.push(wrapper_name.to_owned());
                    }
                }
                ResolvedType::Union(members)
            }
            ResolvedType::External {
                is_stdlib: _,
                origin: _,
                member: _,
            }
            | ResolvedType::Builtin
            | ResolvedType::Unknown => ResolvedType::External {
                is_stdlib: true,
                origin: wrapper_name.to_owned(),
                member: None,
            },
            other @ (ResolvedType::Package(_) | ResolvedType::InterfaceLiteral(_)) => other,
        };
    }

    // C++ smart pointers (`std::unique_ptr<T>`, `std::shared_ptr<T>`): unwrap to `T` when the
    // wrapper is `std::`-prefixed or not a workspace type.
    if language == Some("cpp")
        && let Some(open) = cleaned.find('<')
        && cleaned.ends_with('>')
    {
        let wrapper = trim_fast(cleaned.get(..open).unwrap_or(""));
        let short_wrapper = wrapper.rsplit(['.', ':']).next().unwrap_or(wrapper);
        let is_std = wrapper.starts_with("std::") || wrapper.starts_with("std.");
        if matches!(short_wrapper, "unique_ptr" | "shared_ptr")
            && (is_std
                || !matches!(
                    index.lookup_type(file_id, short_wrapper),
                    TypeLookup::Found(_)
                ))
        {
            let inner = cleaned
                .get(open.saturating_add(1)..cleaned.len().saturating_sub(1))
                .unwrap_or("");
            let first_arg = split_top_level_3(inner, ',').0[0].trim();
            if !first_arg.is_empty() {
                return classify_type_expr_within(index, registry, file_id, first_arg, aliases);
            }
        }
    }

    // TS/JS trailing array types (`Todo[]`, `readonly Todo[]`, `Todo[][]`) are `Array`, never
    // unwrapped by `index.lookup_type` -> `strip_type_wrappers` to `Todo`.
    if matches!(language, Some("ts" | "tsx" | "js" | "jsx")) {
        let stripped = cleaned
            .strip_prefix("readonly ")
            .map_or(cleaned, str::trim_start);
        if stripped.ends_with("[]") {
            return ResolvedType::External {
                is_stdlib: true,
                origin: "Array".to_owned(),
                member: None,
            };
        }
    }

    match index.lookup_type(file_id, cleaned) {
        TypeLookup::Found(ids) => {
            if let Some((alias_file, members)) = union_alias_members(index, &ids) {
                return if aliases < MAX_UNION_ALIAS_DEPTH {
                    classify_union(
                        index,
                        registry,
                        alias_file,
                        &members,
                        aliases.saturating_add(1),
                    )
                } else {
                    ResolvedType::Unknown
                };
            }
            let mut type_args: Vec<(FileId, String)> = Vec::new();
            for_each_bracket_arg(cleaned, |arg| {
                type_args.push((file_id, trim_fast(arg).to_owned()));
            });
            if aliases < MAX_UNION_ALIAS_DEPTH
                && let [alias_id] = ids.as_slice()
                && let Some(decl) = index.types.get(alias_id.idx())
                && decl.kind == TypeKind::Alias
                && let Some(target) = decl.alias_target.as_deref()
            {
                let target_resolved = if !target.contains(['<', '[']) {
                    let resolved = classify_type_expr_within(
                        index,
                        registry,
                        decl.file_id,
                        target,
                        aliases.saturating_add(1),
                    );
                    let transparent = decl
                        .fields
                        .iter()
                        .any(|field| field.name.as_deref() == Some(hir::TRANSPARENT_ALIAS_FIELD));
                    let external = matches!(
                        resolved,
                        ResolvedType::External {
                            is_stdlib: _,
                            origin: _,
                            member: _
                        }
                    );
                    let stdlib = matches!(
                        resolved,
                        ResolvedType::External {
                            is_stdlib: true,
                            origin: _,
                            member: _
                        }
                    );
                    (stdlib || transparent && external).then_some(resolved)
                } else if type_args.is_empty() {
                    Some(classify_type_expr_within(
                        index,
                        registry,
                        decl.file_id,
                        target,
                        aliases.saturating_add(1),
                    ))
                } else if !type_args.is_empty() && !decl.type_params.is_empty() {
                    let params: Vec<String> = decl
                        .type_params
                        .iter()
                        .map(|param| type_param_name(param).to_owned())
                        .collect();
                    let sub = substitute_type_params(target, decl.file_id, &params, &type_args);
                    Some(match sub {
                        Substitution::Declared(declared) => classify_type_expr_within(
                            index,
                            registry,
                            decl.file_id,
                            declared,
                            aliases.saturating_add(1),
                        ),
                        Substitution::Argument(arg_file, arg) => classify_type_expr_within(
                            index,
                            registry,
                            arg_file,
                            arg,
                            aliases.saturating_add(1),
                        ),
                        Substitution::Container(text, replaced_args) => {
                            let resolved = classify_type_expr_within(
                                index,
                                registry,
                                decl.file_id,
                                &text,
                                aliases.saturating_add(1),
                            );
                            if let ResolvedType::Internal(mut inner) = resolved {
                                if inner.type_args.len() == replaced_args.len() {
                                    inner.type_args = replaced_args;
                                }
                                ResolvedType::Internal(inner)
                            } else {
                                resolved
                            }
                        }
                    })
                } else {
                    None
                };
                if let Some(ResolvedType::External {
                    is_stdlib: true,
                    origin,
                    member: _,
                }) = target_resolved.as_ref()
                    && matches!(origin.as_str(), "Result" | "Option")
                    && decl.methods.is_empty()
                {
                    return ResolvedType::Internal(Box::new(InternalType {
                        name: normalize_type_name(cleaned).to_owned(),
                        type_args,
                        ids,
                        wrappers: vec![origin.clone()],
                        generated_member: None,
                    }));
                }
                // A transparent alias (`uhdiff_hir::hir::TRANSPARENT_ALIAS_FIELD`: Go
                // `type C = lib.Client`, Python `SessionDep = Annotated[Session, ...]`)
                // denotes its external target itself, wherever it is imported.
                if decl.methods.is_empty()
                    && decl
                        .fields
                        .iter()
                        .any(|field| field.name.as_deref() == Some(hir::TRANSPARENT_ALIAS_FIELD))
                    && let Some(
                        external @ ResolvedType::External {
                            is_stdlib: _,
                            origin: _,
                            member: _,
                        },
                    ) = target_resolved.as_ref()
                {
                    return external.clone();
                }
                if let Some(ResolvedType::Internal(target_inner)) = target_resolved
                    && (!target_inner.type_args.is_empty() || !target_inner.wrappers.is_empty())
                {
                    let mut merged_ids = vec![*alias_id];
                    for tid in target_inner.ids {
                        if !merged_ids.contains(&tid) {
                            merged_ids.push(tid);
                        }
                    }
                    let scoped_args: Vec<(FileId, String)> = target_inner
                        .type_args
                        .into_iter()
                        .map(|(arg_file, arg)| {
                            let qualified =
                                nested_in_owner_scope(index, arg_file, Some(&decl.name), &arg)
                                    .unwrap_or(arg);
                            (arg_file, qualified)
                        })
                        .collect();
                    return ResolvedType::Internal(Box::new(InternalType {
                        name: target_inner.name,
                        type_args: scoped_args,
                        ids: merged_ids,
                        wrappers: target_inner.wrappers,
                        generated_member: None,
                    }));
                }
            }
            return ResolvedType::internal(normalize_type_name(cleaned).to_owned(), type_args, ids);
        }
        TypeLookup::External { import_path } => {
            let is_stdlib = index
                .files
                .get(file_id.idx())
                .and_then(|file| registry.by_id(file.language_id))
                .is_some_and(|adapter| adapter.is_stdlib_import(&import_path));
            let origin = if is_stdlib && language == Some("rust") {
                let no_ext = cleaned.strip_suffix("#ext").unwrap_or(cleaned);
                let tail = normalize_type_name(no_ext)
                    .rsplit(['.', ':'])
                    .next()
                    .unwrap_or_default();
                if matches!(tail, "Result" | "Option") {
                    tail.to_owned()
                } else {
                    import_path
                }
            } else {
                import_path
            };
            // The type the expression names inside its origin (`http.Client` ->
            // `Client`), unless the origin is that type itself (Java `java.util.List`).
            let no_ext = cleaned.strip_suffix("#ext").unwrap_or(cleaned);
            if let Some((declared_origin, declared_member)) =
                declared_external_identity(index, registry, file_id, no_ext)
            {
                // A top type reached through a module alias (`t.Any`) is still one.
                let qualified = declared_member
                    .as_deref()
                    .map(|name| format!("{declared_origin}.{name}"));
                if qualified
                    .as_deref()
                    .is_some_and(|name| is_top_type(language, name))
                {
                    return ResolvedType::Unknown;
                }
                return ResolvedType::External {
                    is_stdlib,
                    origin: declared_origin,
                    member: declared_member,
                };
            }
            let short = normalize_type_name(no_ext)
                .rsplit(['.', ':', '/', '$'])
                .next()
                .unwrap_or_default();
            let member = (!short.is_empty()
                && short.chars().all(|ch| ch.is_alphanumeric() || ch == '_')
                && !origin
                    .strip_suffix(short)
                    .is_some_and(|head| head.is_empty() || head.ends_with(['.', '/', ':', '$'])))
            .then(|| short.to_owned());
            return ResolvedType::External {
                is_stdlib,
                origin,
                member,
            };
        }
        TypeLookup::NotFound => {}
    }
    let norm = normalize_type_name(cleaned);

    // Qualified package type whose target is re-exported through a module (e.g. Rust
    // `pkg.Type` where `pkg/src/lib.rs` has `pub use inner::Type;` alongside a derive macro
    // `pub use pkg_derive::Type;`).
    let cleaned_base = cleaned
        .strip_suffix("#ext")
        .unwrap_or(cleaned)
        .split_once(['<', '['])
        .map_or_else(
            || cleaned.strip_suffix("#ext").unwrap_or(cleaned),
            |(before, _)| before,
        )
        .trim();
    if let Some((head, tail)) = cleaned_base.rsplit_once('.')
        && let Some(ResolvedType::Package(scope)) =
            match_file_import(index, registry, file_id, head)
        && let Some(ResolvedType::Internal(mut inner)) =
            imported_symbol_type(index, registry, file_id, &scope, tail, 0)
    {
        if inner.type_args.is_empty() {
            for_each_bracket_arg(cleaned, |arg| {
                inner.type_args.push((file_id, trim_fast(arg).to_owned()));
            });
        }
        return ResolvedType::Internal(inner);
    }

    // Check unqualified imported types (Java `import java.io.InputStream;`, Rust `use std::process::Command;`
    // or synthesized module-chain aliases like `crate__values__AllocStaticSimple`).
    if let Some(imp) = match_file_import(index, registry, file_id, norm)
        && matches!(
            imp,
            ResolvedType::Internal(_)
                | ResolvedType::External {
                    is_stdlib: _,
                    origin: _,
                    member: _
                }
        )
    {
        return imp;
    }

    if let Some(file) = index.files.get(file_id.idx())
        && let Some(adapter) = registry.by_id(file.language_id)
        && adapter.is_stdlib_qualifier(norm)
    {
        return ResolvedType::External {
            is_stdlib: true,
            origin: norm.to_owned(),
            member: None,
        };
    }

    // A Python / Starlark builtin value type no workspace type or import shadows
    // (`s: str`, `xs: list[int]`): its methods are the language's own.
    if matches!(language, Some("python" | "starlark")) && is_dynamic_builtin_type(cleaned_base) {
        return ResolvedType::Builtin;
    }

    // Any other builtin type of the language (`Exception`, `builtins.dict`), which no
    // workspace type or import shadows either.
    if index
        .files
        .get(file_id.idx())
        .and_then(|file| registry.by_id(file.language_id))
        .is_some_and(|adapter| adapter.is_builtin_type(cleaned_base))
    {
        return ResolvedType::Builtin;
    }

    ResolvedType::Unknown
}

/// Whether `name` is a Python / Starlark builtin value type (`str`, `list`, `dict`, ..).
fn is_dynamic_builtin_type(name: &str) -> bool {
    matches!(
        name,
        "str"
            | "bytes"
            | "bytearray"
            | "list"
            | "dict"
            | "set"
            | "frozenset"
            | "tuple"
            | "int"
            | "float"
            | "complex"
            | "bool"
    )
}

/// Whether the receiver text `qualifier` of a Python / Starlark call is a literal whose type
/// is a builtin (`"/".join(..)`, `f"{x}".strip()`, `[].append(..)`, `{}.get(..)`).
pub(crate) fn is_dynamic_builtin_literal(
    index: &Workspace,
    file_id: FileId,
    qualifier: &str,
) -> bool {
    if !matches!(file_language(index, file_id), Some("python" | "starlark")) {
        return false;
    }
    let prefix_len = qualifier
        .bytes()
        .take_while(|byte| matches!(byte.to_ascii_lowercase(), b'r' | b'b' | b'f' | b'u'))
        .count();
    let rest = qualifier.get(prefix_len..).unwrap_or_default();
    prefix_len <= 2 && rest.starts_with(['"', '\'']) || qualifier.starts_with(['[', '{'])
}

/// Whether a chain walk stops at `current` before the `next` step: an untyped, builtin or
/// external receiver gives the rest of the chain nothing to look up, except a collection
/// that an element accessor (`items.pop()`) reads next.
fn chain_stops(
    index: &Workspace,
    file_id: FileId,
    current: &ResolvedType,
    next: Option<&&str>,
) -> bool {
    if may_be_collection(current)
        && next.is_some_and(|step| is_element_accessor(index, file_id, step))
    {
        return false;
    }
    matches!(
        current,
        ResolvedType::Unknown
            | ResolvedType::Builtin
            | ResolvedType::InterfaceLiteral(_)
            | ResolvedType::External {
                is_stdlib: _,
                origin: _,
                member: _
            }
    )
}

/// The workspace element type that the accessor step `step` (`pop()`, `get`) reads from
/// the collection `receiver` of type `current`; `None` when `current` is no collection,
/// `step` no accessor, or the element no workspace type to look a method up on.
fn accessed_element(
    (index, registry): (&Workspace, &Registry),
    site: (FileId, Option<CallableId>, Span),
    (current, receiver, step): (&ResolvedType, &str, &str),
    path_root: bool,
    depth: u8,
) -> Option<ResolvedType> {
    if let ResolvedType::Internal(inner) = current
        && file_language(index, site.0) == Some("rust")
        && is_rust_lock_accessor(step)
        && is_rust_lock_alias(index, &inner.ids)
    {
        if let Some((field_file, field_ty)) =
            owner_field(index, &inner.name, &inner.ids, "#elem", site.0)
        {
            let resolved = classify_type_expr(index, registry, field_file, &field_ty);
            if matches!(resolved, ResolvedType::Internal(_) | ResolvedType::Union(_)) {
                return Some(resolved);
            }
        }
        let clean_recv = receiver.trim().trim_end_matches(['.', ':', '?']).trim();
        if !clean_recv.is_empty() && depth < 4 {
            let elem_expr = format!("{clean_recv}#elem");
            let resolved = resolve_chain(
                index,
                registry,
                site.0,
                site.1,
                site.2,
                &elem_expr,
                path_root,
                depth.saturating_add(1),
            );
            if matches!(resolved, ResolvedType::Internal(_) | ResolvedType::Union(_)) {
                return Some(resolved);
            }
        }
    }
    if !may_be_collection(current) || !is_element_accessor(index, site.0, step) {
        return None;
    }
    let element = collection_element(index, registry, site, receiver, path_root, depth);
    matches!(element, ResolvedType::Internal(_) | ResolvedType::Union(_)).then_some(element)
}

/// Whether `step` is a Rust lock/cell guard acquisition method (`read()`, `write()`, `lock()`,
/// `borrow()`, `borrow_mut()`, and their `try_*` counterparts).
fn is_rust_lock_accessor(step: &str) -> bool {
    let name = step.split(['(', '[', '<']).next().unwrap_or(step).trim();
    matches!(
        name,
        "read"
            | "write"
            | "lock"
            | "try_read"
            | "try_write"
            | "try_lock"
            | "borrow"
            | "borrow_mut"
            | "try_borrow"
            | "try_borrow_mut"
            | "get"
            | "get_or_init"
            | "get_mut"
            | "into_inner"
    )
}

/// Whether any declaration in `ids` (or its transitive aliases) aliases an external Rust
/// lock/cell type (`RwLock`, `Mutex`, `RefCell`, `OnceLock`, `OnceCell`, `LazyLock`, etc.).
fn is_rust_lock_alias(index: &Workspace, ids: &[TypeId]) -> bool {
    let expanded = index.expand_aliases(ids);
    expanded.iter().any(|id| {
        index.types.get(id.idx()).is_some_and(|decl| {
            decl.kind == TypeKind::Alias
                && decl.alias_target.as_deref().is_some_and(|target| {
                    let base = target
                        .split(['<', '['])
                        .next()
                        .unwrap_or(target)
                        .rsplit(['.', ':'])
                        .next()
                        .unwrap_or(target);
                    let clean = base.strip_suffix("#ext").unwrap_or(base);
                    matches!(
                        clean,
                        "RwLock"
                            | "Mutex"
                            | "RefCell"
                            | "ReentrantMutex"
                            | "FairMutex"
                            | "SyncUnsafeCell"
                            | "UnsafeCell"
                            | "Cell"
                            | "OnceLock"
                            | "OnceCell"
                            | "LazyLock"
                            | "Lazy"
                    )
                })
        })
    })
}

/// Whether `current` may be a builtin or standard-library collection (`list[A]`,
/// `Dict[str, A]`, `deque[A]`), whose element type only the written declaration says. A
/// workspace type or third-party type has its own accessors, which return what they declare.
const fn may_be_collection(current: &ResolvedType) -> bool {
    matches!(
        current,
        ResolvedType::Unknown
            | ResolvedType::Builtin
            | ResolvedType::InterfaceLiteral(_)
            | ResolvedType::External {
                is_stdlib: true,
                origin: _,
                member: _
            }
    )
}

/// The element type of the builtin collection `collection` written `receiver`
/// (`self.items`, `self.table.`): what an index into it (`self.items[0]`) reads.
fn collection_element(
    index: &Workspace,
    registry: &Registry,
    (file_id, enclosing_callable, call_span): (FileId, Option<CallableId>, Span),
    receiver: &str,
    path_root: bool,
    depth: u8,
) -> ResolvedType {
    let collection = receiver.trim_end().trim_end_matches('.').trim_end();
    resolve_chain(
        index,
        registry,
        file_id,
        enclosing_callable,
        call_span,
        &format!("{collection}[0]"),
        path_root,
        depth.saturating_add(1),
    )
}

/// A Python builtin-collection method that returns one of the collection's elements or
/// values (`items.pop()`, `table.get(k)`, `table.setdefault(k, v)`, `queue.popleft()`),
/// written as the step `pop()` or the bare name `pop`. Only asked of a receiver that is a
/// builtin, never of a workspace type defining its own `get`.
fn is_element_accessor(index: &Workspace, file_id: FileId, step: &str) -> bool {
    let name = step.split('(').next().unwrap_or(step).trim();
    match file_language(index, file_id) {
        Some("python") => {
            matches!(name, "pop" | "get" | "setdefault" | "popleft")
                && (step == name || step.ends_with(')'))
        }
        Some("swift") => step == "pointee",
        // A JDK container's element or value read (`list.get(0)`, `map.get(k)`,
        // `opt.orElseThrow()`, `it.next()`): what its type argument says, as an index reads it.
        Some("java") => matches!(
            name,
            "get"
                | "getFirst"
                | "getLast"
                | "getOrDefault"
                | "computeIfAbsent"
                | "orElse"
                | "orElseGet"
                | "orElseThrow"
                | "next"
                | "previous"
                | "peek"
                | "peekFirst"
                | "peekLast"
                | "poll"
                | "pollFirst"
                | "pollLast"
                | "pop"
                | "element"
                | "first"
                | "last"
                | "firstElement"
                | "lastElement"
                | "take"
        ),
        _ => false,
    }
}

/// The adapter id of `file_id`'s language (`"go"`, `"python"`).
fn file_language(index: &Workspace, file_id: FileId) -> Option<&'static str> {
    index.files.get(file_id.idx()).map(|file| file.language_id)
}

/// Whether `ty`, in the TS/JS file `file_id`, is a library collection of the platform
/// (`Array`, `NodeList`, `Map`, ..) that the adapter's return table types without its
/// elements (`Object.keys(o)`, `querySelectorAll(..)`): an element of it is unknown, never
/// the collection itself.
fn js_untyped_collection(index: &Workspace, file_id: FileId, ty: &ResolvedType) -> bool {
    matches!(
        ty,
        ResolvedType::External {
            is_stdlib: true,
            origin,
            member: None,
        } if matches!(
            origin.as_str(),
            "Array"
                | "ReadonlyArray"
                | "NodeList"
                | "HTMLCollection"
                | "Set"
                | "Map"
                | "URLSearchParams"
                | "Headers"
        )
    ) && file_language(index, file_id)
        .is_some_and(|lang| matches!(lang, "ts" | "tsx" | "js" | "jsx"))
}

/// Languages whose adapters mark every module-qualified call as a path
/// ([`crate::hir::CallSite::qualifier_is_path`]), so a non-path qualifier is always a value.
const PATH_QUALIFIER_LANGUAGES: [&str; 1] = ["rust"];

/// Whether `file_id`'s language reaches a module only through a `::` path, never a `.`.
pub(crate) fn marks_path_qualifiers(index: &Workspace, file_id: FileId) -> bool {
    file_language(index, file_id).is_some_and(|lang| PATH_QUALIFIER_LANGUAGES.contains(&lang))
}

/// Whether a non-glob `use a::b;` of `file_id` binds the lowercase `name` to a module or
/// function `b` (`use std::io;` binds `io`), which a value of that name shadows. A type
/// (`System.alloc()` on a unit struct, the primitive `str` of a literal's `"1".parse()`) is a
/// value itself, and the adapter's own module aliases (`core__mem` for the prelude's `drop`)
/// bind no item.
pub(crate) fn imports_item_as(index: &Workspace, file_id: FileId, name: &str) -> bool {
    if !name.starts_with(|first: char| first.is_ascii_lowercase()) {
        return false;
    }
    let Some(file) = index.files.get(file_id.idx()) else {
        return false;
    };
    let Some(&idx) = file.import_by_name.get(name) else {
        return false;
    };
    let matches_import = |import: &Import| {
        !import.is_glob
            && !import.path.ends_with("::primitive")
            && import
                .symbol
                .as_deref()
                .is_some_and(|symbol| import.alias.as_deref().unwrap_or(symbol) == name)
    };
    file.imports.get(idx).is_some_and(matches_import)
        || file
            .imports
            .get(idx.saturating_add(1)..)
            .is_some_and(|rest| rest.iter().any(matches_import))
}

/// Whether a chain's first two `steps` spell a bare call of an imported item
/// (`terminated.terminated()`; see [`names_imported_item`]), whose root is the import's path.
fn calls_imported_item(index: &Workspace, file_id: FileId, steps: &[&str]) -> bool {
    let [first, next, ..] = steps else {
        return false;
    };
    let member = next.split(['(', '<', '!']).next().unwrap_or_default();
    names_imported_item(index, file_id, first, member)
}

/// Whether `qualifier.member` is how the adapter spells a bare call of an imported item
/// (`service_fn(hello)` after `use http_lib::service::service_fn` is `service_fn.service_fn`):
/// a non-glob import of `file_id` binds `qualifier` to an item named `member`.
pub(crate) fn names_imported_item(
    index: &Workspace,
    file_id: FileId,
    qualifier: &str,
    member: &str,
) -> bool {
    let Some(file) = index.files.get(file_id.idx()) else {
        return false;
    };
    let Some(&idx) = file.import_by_name.get(qualifier) else {
        return false;
    };
    let matches_import = |import: &Import| {
        !import.is_glob
            && import.symbol.as_deref() == Some(member)
            && import.alias.as_deref().unwrap_or(member) == qualifier
    };
    file.imports.get(idx).is_some_and(matches_import)
        || file
            .imports
            .get(idx.saturating_add(1)..)
            .is_some_and(|rest| rest.iter().any(matches_import))
}

/// Languages whose annotations spell unions as `A | B`, `Union[A, B]` or `Optional[A]`.
const UNION_LANGUAGES: [&str; 2] = ["python", "java"];

/// The members of a union annotation (`A | B`, `Union[A, B]`, `Optional[A]`, any of them
/// quoted), `None` excluded; `None` when `raw` is not a union in a union-spelling language.
fn union_members<'raw>(language: Option<&str>, raw: &'raw str) -> Option<Vec<&'raw str>> {
    if !UNION_LANGUAGES.contains(&language?) {
        return None;
    }
    let unquoted = raw.trim().trim_matches(['"', '\'']).trim();
    if !unquoted.contains(['|', '[']) {
        return None;
    }
    let bars = if unquoted.contains('|') {
        split_top_level(unquoted, '|')
    } else {
        Vec::new()
    };
    let members = if bars.len() > 1 {
        bars
    } else {
        let open = unquoted.find('[')?;
        let head = unquoted.get(..open)?.trim();
        let head_name = head.rsplit('.').next().unwrap_or(head);
        if !matches!(head_name, "Union" | "Optional") || !unquoted.ends_with(']') {
            return None;
        }
        let inner = unquoted.get(open.saturating_add(1)..unquoted.len().saturating_sub(1))?;
        split_top_level(inner, ',')
    };
    Some(
        members
            .into_iter()
            .map(|member| member.trim().trim_matches(['"', '\'']).trim())
            .filter(|member| !member.is_empty() && *member != "None")
            .collect(),
    )
}

/// The members of the union a lone alias names (`LN = Union[Leaf, Node]`), with the file
/// that declares the alias, where they resolve.
fn union_alias_members<'ws>(
    index: &'ws Workspace,
    ids: &[TypeId],
) -> Option<(FileId, Vec<&'ws str>)> {
    let [id] = ids else {
        return None;
    };
    let decl = index.types.get(id.idx())?;
    if decl.kind != TypeKind::Alias {
        return None;
    }
    let target = decl.alias_target.as_deref()?;
    let members = union_members(file_language(index, decl.file_id), target)?;
    Some((decl.file_id, members))
}

/// A union types a receiver as one type only when every member resolves to it (`None` is
/// left out). Members that differ, a builtin member among them (`A | str`), give a
/// [`ResolvedType::Union`] of the workspace members, with an [`ResolvedType::Unknown`]
/// member standing for the rest, so a call reaches each workspace member only possibly; a
/// union of builtins alone is a builtin, and one with no workspace member is unknown
/// (`date | str` is either).
fn classify_union(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    members: &[&str],
    aliases: u8,
) -> ResolvedType {
    let adapter = index
        .files
        .get(file_id.idx())
        .and_then(|file| registry.by_id(file.language_id));
    let resolved: Vec<(ResolvedType, bool)> = members
        .iter()
        .map(|member| {
            let resolved = classify_type_expr_within(index, registry, file_id, member, aliases);
            let head = member.split('[').next().unwrap_or(member).trim();
            let builtin = resolved == ResolvedType::Builtin
                || resolved == ResolvedType::Unknown
                    && adapter.is_some_and(|language| language.is_builtin(head));
            (resolved, builtin)
        })
        .collect();
    let Some((first, _)) = resolved.first() else {
        return ResolvedType::Unknown;
    };
    if resolved.iter().all(|(_, builtin)| *builtin) {
        return ResolvedType::Builtin;
    }
    if resolved
        .iter()
        .all(|(member, builtin)| !builtin && member == first)
    {
        return first.clone();
    }
    let mut union = ResolvedType::Unknown;
    for (position, (member, builtin)) in resolved.iter().enumerate() {
        let alternative = if *builtin {
            ResolvedType::Unknown
        } else {
            member.clone()
        };
        union = if position == 0 {
            alternative
        } else {
            either_type(union, alternative)
        };
    }
    union
}

/// Classifies a declared type after generic substitution. A type argument is resolved in the
/// file that wrote it (where the generic was instantiated), the rest in `decl_file`.
fn classify_substituted(
    index: &Workspace,
    registry: &Registry,
    decl_file: FileId,
    substituted: Substitution<'_>,
) -> ResolvedType {
    match substituted {
        Substitution::Argument(file, text) => classify_type_expr(index, registry, file, text),
        Substitution::Declared(text) => classify_type_expr(index, registry, decl_file, text),
        Substitution::Container(text, args) => {
            match classify_type_expr(index, registry, decl_file, &text) {
                ResolvedType::Internal(mut inner) => {
                    inner.type_args = args;
                    ResolvedType::Internal(inner)
                }
                other @ (ResolvedType::Package(_)
                | ResolvedType::External {
                    is_stdlib: _,
                    origin: _,
                    member: _,
                }
                | ResolvedType::Union(_)
                | ResolvedType::Builtin
                | ResolvedType::InterfaceLiteral(_)
                | ResolvedType::Unknown) => other,
            }
        }
    }
}

/// Extracts the target type from a parenthesized Go conversion like `(*time.Duration)(d)`.
fn extract_paren_conversion_type(segment: &str) -> Option<&str> {
    let inner = segment.strip_prefix('(')?;
    let close = inner.find(")(")?;
    inner.get(..close).map(str::trim)
}

/// Unwraps a slice, array or map type alias (`type StackTrace []Frame`, `type HM [3]Entry`) to
/// its element type (`Frame`, `Entry`). An element that resolves to no type (an anonymous
/// `struct{..}`) gives no type: never the collection's own, whose methods its elements lack.
/// A collection resolved only as a whole is otherwise kept: a `[]T` or `map[K]V` already
/// resolves to its element type.
fn unwrap_collection_alias(
    index: &Workspace,
    registry: &Registry,
    resolved: &ResolvedType,
) -> ResolvedType {
    if let ResolvedType::Internal(inner) = resolved {
        for type_id in &inner.ids {
            if let Some(decl) = index.types.get(type_id.idx())
                && let Some(alias_target) = decl.alias_target.as_deref()
            {
                let (target_file, substituted) = instantiate_alias_target(
                    decl.file_id,
                    alias_target,
                    &decl.type_params,
                    &inner.type_args,
                );
                let trimmed = substituted.trim();
                let array_elem = (file_language(index, decl.file_id) == Some("go"))
                    .then(|| go_array_element(trimmed))
                    .flatten();
                if array_elem.is_some() || trimmed.starts_with("[]") {
                    let elem = array_elem.unwrap_or(trimmed);
                    return classify_type_expr(index, registry, target_file, elem);
                }
                if trimmed.starts_with("map[") {
                    let elem = element_type_expr(trimmed, ElementPart::Values).unwrap_or(trimmed);
                    return classify_type_expr(index, registry, target_file, elem);
                }
                if matches!(
                    file_language(index, decl.file_id),
                    Some("ts" | "tsx" | "js" | "jsx")
                ) && (trimmed.starts_with("Record<") || trimmed.starts_with("ReadonlyRecord<"))
                    && let Some(val) = element_type_expr(trimmed, ElementPart::Values)
                {
                    return classify_type_expr(index, registry, target_file, val);
                }
            }
        }
    }
    resolved.clone()
}

/// Instantiates a `TypeKind::Alias`'s `alias_target` with concrete `type_args` when `type_params`
/// are present, returning the file context and substituted text.
fn instantiate_alias_target<'target>(
    decl_file: FileId,
    alias_target: &'target str,
    type_params: &[String],
    type_args: &[(FileId, String)],
) -> (FileId, Cow<'target, str>) {
    if type_params.is_empty() || type_args.is_empty() {
        return (decl_file, Cow::Borrowed(alias_target));
    }
    let mut target_file = decl_file;
    let mut text = Cow::Borrowed(alias_target);
    for (param, (arg_file, arg_text)) in type_params.iter().zip(type_args) {
        let param_name = type_param_name(param);
        if arg_text.is_empty() {
            continue;
        }
        if text.trim() == param_name {
            target_file = *arg_file;
            text = Cow::Owned(arg_text.clone());
            break;
        }
        if let Cow::Owned(replaced) = replace_type_ident(&text, param_name, arg_text) {
            text = Cow::Owned(replaced);
        }
    }
    (target_file, text)
}

/// The element type of a Go fixed-size array type expression: `T` for `[3]T` or `[N]T`.
fn go_array_element(ty: &str) -> Option<&str> {
    let rest = ty.strip_prefix('[')?;
    let close = rest.find(']')?;
    let length = rest.get(..close)?.trim();
    if length.is_empty()
        || !length
            .chars()
            .all(|ch| ch.is_ascii_alphanumeric() || matches!(ch, '_' | '.'))
    {
        return None;
    }
    rest.get(close.saturating_add(1)..).map(str::trim)
}

/// The element of a Python value of type `collection` that an iteration or a subscript
/// binds: what the type's declared `__iter__` (or `__aiter__`) iterator yields
/// (`-> Iterator[Text]`) and what its declared `__getitem__` returns, when those agree. A
/// type declaring neither, and any non-workspace type, gives no element type.
fn iterated_element(
    index: &Workspace,
    registry: &Registry,
    collection: &ResolvedType,
) -> ResolvedType {
    let ResolvedType::Internal(inner) = collection else {
        return ResolvedType::Unknown;
    };
    let declared = |method: &str| method_return(index, (&inner.name, &inner.ids), method, None, 0);
    let iterated = ["__iter__", "__aiter__"]
        .into_iter()
        .find_map(declared)
        .map(|(file_id, raw)| {
            element_type_expr(&raw, ElementPart::Element).map_or(ResolvedType::Unknown, |elem| {
                classify_type_expr(index, registry, file_id, elem)
            })
        })
        .or_else(|| {
            let (begin_file, begin_raw) = declared("begin")?;
            let ResolvedType::Internal(iter_inner) =
                classify_type_expr(index, registry, begin_file, &begin_raw)
            else {
                return None;
            };
            let (deref_file, deref_raw) = method_return(
                index,
                (&iter_inner.name, &iter_inner.ids),
                "operator*",
                None,
                0,
            )?;
            Some(classify_type_expr(index, registry, deref_file, &deref_raw))
        });
    let indexed = declared("__getitem__")
        .map(|(file_id, raw)| classify_type_expr(index, registry, file_id, &raw));
    match (iterated, indexed) {
        (Some(one), None) | (None, Some(one)) => one,
        (Some(one), Some(other)) if one == other => one,
        (Some(_) | None, Some(_) | None) => ResolvedType::Unknown,
    }
}

/// Whether `file_id`'s language types an index into a value only by what the value's declared
/// type says it holds ([`Adapter::index_reads_declared_element`]).
fn index_reads_declared_element(index: &Workspace, registry: &Registry, file_id: FileId) -> bool {
    index
        .files
        .get(file_id.idx())
        .and_then(|file| registry.by_id(file.language_id))
        .is_some_and(Adapter::index_reads_declared_element)
}

/// What one index reads from a value of type `value` whose declared type text names no
/// element ([`Adapter::index_reads_declared_element`]): what the workspace type's
/// `__getitem__` declares, or what the adapter knows a library type's returns (a Python
/// `Counter` holds counts). Unknown otherwise: never `value` itself, whose methods its
/// elements lack.
fn subscripted_value(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    value: &ResolvedType,
) -> ResolvedType {
    match value {
        ResolvedType::Internal(inner) => {
            let Some((ret_file, ret)) =
                method_return(index, (&inner.name, &inner.ids), "__getitem__", None, 0)
            else {
                return ResolvedType::Unknown;
            };
            if clean_type_path(&ret) == "Self" {
                return value.clone();
            }
            let owner_params = if inner.type_args.is_empty() {
                Vec::new()
            } else {
                owner_type_params(index, &inner.name, &inner.ids)
            };
            instantiate(
                index,
                registry,
                ret_file,
                &ret,
                (&owner_params, &inner.type_args),
            )
        }
        ResolvedType::External {
            is_stdlib: _,
            origin: _,
            member: _,
        } => external_member_return(index, registry, file_id, value, ("__getitem__", 0))
            .unwrap_or(ResolvedType::Unknown),
        ResolvedType::Union(members) => members
            .iter()
            .map(|member| subscripted_value(index, registry, file_id, member))
            .reduce(either_type)
            .unwrap_or(ResolvedType::Unknown),
        ResolvedType::Package(_)
        | ResolvedType::Builtin
        | ResolvedType::InterfaceLiteral(_)
        | ResolvedType::Unknown => ResolvedType::Unknown,
    }
}

/// The declared type `ty` (written in `ty_file`) of an element an index read: unknown for
/// the language's top type (`list[Any]`), which names nothing to call.
fn classify_element(
    index: &Workspace,
    registry: &Registry,
    ty_file: FileId,
    ty: &str,
) -> ResolvedType {
    if is_top_type(file_language(index, ty_file), ty) {
        ResolvedType::Unknown
    } else {
        classify_type_expr(index, registry, ty_file, ty)
    }
}

/// The type of `segment`, the call `call` (of result type `returned`) with any index groups
/// written after it. `load()[0]`, `defaultdict(list)[k]`: what the call's declared result
/// holds ([`indexed_call_result`]), never the result's own type.
fn call_segment_value(
    index: &Workspace,
    registry: &Registry,
    scope: (FileId, Option<CallableId>, Span),
    (call, segment, returned): (&str, &str, ResolvedType),
    depth: u8,
) -> ResolvedType {
    if let Some(suffix) = segment.get(call.len()..)
        && index_groups(suffix).is_some_and(|elements| elements > 0)
        && index_reads_declared_element(index, registry, scope.0)
    {
        return indexed_call_result(index, registry, scope, (call, suffix, &returned), depth);
    }
    returned
}

/// What the index groups `suffix` read from the result of the call `call`, of type
/// `returned` (`load()[0]`, `defaultdict(list)[k]`), where only a declaration types an index
/// ([`Adapter::index_reads_declared_element`]): the element the callee's declared return type
/// names, else what the returned type's own subscript gives ([`subscripted_value`]).
fn indexed_call_result(
    index: &Workspace,
    registry: &Registry,
    scope: (FileId, Option<CallableId>, Span),
    (call, suffix, returned): (&str, &str, &ResolvedType),
    depth: u8,
) -> ResolvedType {
    // `pair()[1]` on a callee declared to return several values (`-> tuple[A, B]`): the
    // slot the literal index names.
    if returned_type_text(index, registry, scope, (call, 1), depth).is_some() {
        let slot = suffix
            .trim()
            .strip_prefix('[')
            .and_then(|rest| rest.strip_suffix(']'))
            .and_then(|literal| literal.trim().parse::<usize>().ok());
        return slot
            .and_then(|slot_index| {
                returned_type_text(index, registry, scope, (call, slot_index), depth)
            })
            .filter(|(_, ty)| !ty.is_empty())
            .map_or(ResolvedType::Unknown, |(ty_file, ty)| {
                classify_element(index, registry, ty_file, &ty)
            });
    }
    if let Some((ty_file, ty)) = returned_type_text(index, registry, scope, (call, 0), depth)
        .and_then(|(ret_file, ret)| indexed_type_text(index, ret_file, ret, suffix))
    {
        return classify_element(index, registry, ty_file, &ty);
    }
    if index_groups(suffix) == Some(1) {
        subscripted_value(index, registry, scope.0, returned)
    } else {
        ResolvedType::Unknown
    }
}

/// What the index groups `suffix` read from the value a binding or a field holds
/// ([`indexed_source_value`] of a binding).
fn indexed_binding_value(
    index: &Workspace,
    registry: &Registry,
    binding: &IndexedBinding,
    indexed: (&str, &ResolvedType),
    depth: u8,
) -> ResolvedType {
    indexed_source_value(
        index,
        registry,
        (binding.file_id, binding.enclosing_callable, binding.span),
        &binding.source,
        indexed,
        depth,
    )
}

/// What the index groups `suffix` read from a value bound from `source` (a binding's or a
/// field's, evaluated in `scope`), of type `value`, where only a declaration types an index
/// ([`Adapter::index_reads_declared_element`]): the element its declared type names, the
/// same index into what it aliases or was returned (`ys = xs`, `xs = load()`), else what the
/// value's own subscript gives ([`subscripted_value`]).
fn indexed_source_value(
    index: &Workspace,
    registry: &Registry,
    (file_id, enclosing_callable, span): (FileId, Option<CallableId>, Span),
    source: &BindingSource,
    (suffix, value): (&str, &ResolvedType),
    depth: u8,
) -> ResolvedType {
    match source {
        BindingSource::ExplicitType { type_name } => {
            if let Some((ty_file, ty)) =
                indexed_type_text(index, file_id, type_name.clone(), suffix)
            {
                return classify_element(index, registry, ty_file, &ty);
            }
        }
        BindingSource::CallReturn {
            expr,
            return_index: 0,
        }
        | BindingSource::FieldAccess { expr }
        | BindingSource::Alias { target: expr } => {
            if depth < 8 && !expr.contains('#') {
                let element = resolve_expr_type(
                    index,
                    registry,
                    file_id,
                    enclosing_callable,
                    span,
                    &format!("{expr}{suffix}"),
                    depth.saturating_add(1),
                );
                if element != ResolvedType::Unknown {
                    return element;
                }
            }
        }
        BindingSource::CallReturn {
            expr: _,
            return_index: _,
        }
        | BindingSource::CollectionElem { collection: _ }
        | BindingSource::CollectionKey { collection: _ }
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
        } => {}
    }
    if index_groups(suffix) == Some(1) {
        subscripted_value(index, registry, file_id, value)
    } else {
        ResolvedType::Unknown
    }
}

/// The type a chain step asserts: `(*DirLock)` in `obj.(*DirLock).refs` (Go), whose
/// parentheses enclose the whole step.
fn asserted_type(step: &str) -> Option<&str> {
    let inner = step.strip_prefix('(')?.strip_suffix(')')?;
    let mut depth: u32 = 0;
    for byte in inner.bytes() {
        match byte {
            b'(' => depth = depth.saturating_add(1),
            b')' => depth = depth.checked_sub(1)?,
            _ => {}
        }
    }
    let ty = inner.trim();
    (depth == 0 && !ty.is_empty() && ty != "type").then_some(ty)
}

/// Inline-first buffer for [`split_chain`]: avoids heap allocation for chains up to 8 segments.
enum ChainSteps<'expr> {
    /// Up to 8 segments stored inline on the stack.
    Inline {
        /// Fixed stack array of segment slices.
        buf: [&'expr str; 8],
        /// Number of populated entries in `buf`.
        len: usize,
    },
    /// Overflow heap storage for chains longer than 8 segments.
    Heap(Vec<&'expr str>),
}

impl<'expr> ChainSteps<'expr> {
    /// Creates an empty inline [`ChainSteps`].
    const fn new() -> Self {
        Self::Inline {
            buf: [""; 8],
            len: 0,
        }
    }

    /// Appends `seg`, spilling to a `Vec` only if the chain exceeds 8 segments.
    fn push(&mut self, seg: &'expr str) {
        match self {
            Self::Inline { buf, len } => {
                if let Some(slot) = buf.get_mut(*len) {
                    *slot = seg;
                    *len = len.saturating_add(1);
                } else {
                    let mut heap = Vec::with_capacity(buf.len().saturating_add(4));
                    heap.extend_from_slice(buf);
                    heap.push(seg);
                    *self = Self::Heap(heap);
                }
            }
            Self::Heap(heap) => heap.push(seg),
        }
    }

    /// Returns the collected segments as a slice.
    fn as_slice(&self) -> &[&'expr str] {
        match self {
            Self::Inline { buf, len } => buf.get(..*len).unwrap_or(&[]),
            Self::Heap(heap) => heap.as_slice(),
        }
    }
}

/// Splits a dotted or `::`-scoped expression chain while respecting parentheses and brackets.
fn split_chain(expr: &str) -> ChainSteps<'_> {
    let mut parts = ChainSteps::new();
    let mut paren_depth: u32 = 0;
    let mut bracket_depth: u32 = 0;
    let mut start = 0;
    let bytes = expr.as_bytes();
    let mut idx = 0;

    while idx < bytes.len() {
        let byte = bytes.get(idx).copied().unwrap_or(0);
        match byte {
            b'(' => paren_depth = paren_depth.saturating_add(1),
            b')' => paren_depth = paren_depth.saturating_sub(1),
            b'[' | b'<' => bracket_depth = bracket_depth.saturating_add(1),
            b']' | b'>' => bracket_depth = bracket_depth.saturating_sub(1),
            b'.' if paren_depth == 0 && bracket_depth == 0 => {
                if let Some(seg) = expr.get(start..idx) {
                    let trimmed_seg = trim_fast(seg);
                    if !trimmed_seg.is_empty() {
                        parts.push(trimmed_seg);
                    }
                }
                start = idx.saturating_add(1);
            }
            b':' if paren_depth == 0
                && bracket_depth == 0
                && bytes.get(idx.saturating_add(1)) == Some(&b':') =>
            {
                if let Some(seg) = expr.get(start..idx) {
                    let trimmed_seg = trim_fast(seg);
                    if !trimmed_seg.is_empty() {
                        parts.push(trimmed_seg);
                    }
                }
                idx = idx.saturating_add(2);
                start = idx;
                continue;
            }
            _ => {}
        }
        idx = idx.saturating_add(1);
    }
    if let Some(tail) = expr.get(start..) {
        let trimmed_tail = trim_fast(tail);
        if !trimmed_tail.is_empty() {
            parts.push(trimmed_tail);
        }
    }
    parts
}

/// Returns the `return_index`-th result type of a function type expression
/// (`func(int) (*T, error)`, `func() T`, `fn(u8) -> T`), if any.
#[must_use]
pub fn func_type_return(type_expr: &str, return_index: usize) -> Option<&str> {
    let trimmed = type_expr.trim();
    let params = trimmed
        .strip_prefix("func")
        .or_else(|| trimmed.strip_prefix("fn"))?
        .trim_start();
    if !params.starts_with('(') {
        return None;
    }
    let mut depth = 0_usize;
    let mut close = None;
    for (pos, ch) in params.char_indices() {
        match ch {
            '(' | '[' | '{' => depth = depth.saturating_add(1),
            ')' | ']' | '}' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    close = Some(pos);
                    break;
                }
            }
            _ => {}
        }
    }
    let after = params.get(close?.saturating_add(1)..)?.trim();
    let rest = after.strip_prefix("->").map_or(after, str::trim);
    if rest.is_empty() {
        return None;
    }
    let results = rest
        .strip_prefix('(')
        .and_then(|inner| inner.strip_suffix(')'))
        .map_or_else(|| vec![rest], split_top_level_commas);
    results.get(return_index).map(|result| {
        // Named results (`n int`) keep only the type.
        let ty = result.trim();
        ty.split_once(' ')
            .filter(|(name, _)| name.chars().all(|ch| ch.is_alphanumeric() || ch == '_'))
            .map_or(ty, |(_, result_ty)| result_ty.trim())
    })
}

/// Which part of a collection an iteration yields.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ElementPart {
    /// The elements of a sequence, or the values of a map when the map is iterated directly.
    Element,
    /// A map's keys (`.keys`, `.keySet()`).
    Keys,
    /// A map's values (`.values`, `.values()`).
    Values,
}

/// Splits a trailing element-view member off an iterated expression: `cache.values` ->
/// (`cache`, `Values`), `items.iter()` -> (`items`, `Element`). Any other expression is iterated
/// as a whole.
fn split_element_view(collection: &str) -> (&str, ElementPart) {
    let trimmed = collection.trim();
    let Some((base, member)) = trimmed.rsplit_once('.') else {
        return (trimmed, ElementPart::Element);
    };
    let part = match member.trim() {
        "keys" | "keys()" | "keySet()" => ElementPart::Keys,
        "values" | "values()" => ElementPart::Values,
        "iter()" | "iter_mut()" | "into_iter()" | "reversed()" | "sorted()" | "lazy" => {
            ElementPart::Element
        }
        _ => return (trimmed, ElementPart::Element),
    };
    (base.trim(), part)
}

/// Whether `expr` contains a chain separator (`.` or `::`) in a single byte pass.
fn has_chain_separator(expr: &str) -> bool {
    let bytes = expr.as_bytes();
    for (idx, &byte) in bytes.iter().enumerate() {
        if byte == b'.' || (byte == b':' && bytes.get(idx.saturating_add(1)) == Some(&b':')) {
            return true;
        }
    }
    false
}

/// Whether `step` can reach a call branch in [`advance_step`] that consumes `arity`.
fn step_is_call_like(step: &str) -> bool {
    step.ends_with(')') || (step.ends_with(']') && step.contains('('))
}

/// Counts top-level segments separated by `separator` (outside brackets, parentheses, and
/// angle brackets) without allocating.
fn count_top_level(inner: &str, separator: char) -> usize {
    let mut count = 1_usize;
    let mut depth = 0_i32;
    for ch in inner.chars() {
        match ch {
            '[' | '(' | '<' | '{' => depth = depth.saturating_add(1_i32),
            ']' | ')' | '>' | '}' => depth = depth.saturating_sub(1_i32),
            _ if ch == separator && depth == 0_i32 => {
                count = count.saturating_add(1);
            }
            _ => {}
        }
    }
    count
}

/// Whether `separator` appears at top level (outside brackets, parentheses, and angle brackets).
fn has_top_level_char(inner: &str, separator: char) -> bool {
    let mut depth = 0_i32;
    for ch in inner.chars() {
        match ch {
            '[' | '(' | '<' | '{' => depth = depth.saturating_add(1_i32),
            ']' | ')' | '>' | '}' => depth = depth.saturating_sub(1_i32),
            _ if ch == separator && depth == 0_i32 => return true,
            _ => {}
        }
    }
    false
}

/// Splits `inner` on top-level `separator` into a stack buffer of up to 3 parts plus the exact
/// total part count, avoiding heap allocation for 1-3 argument generic types.
fn split_top_level_3(inner: &str, separator: char) -> ([&str; 3], usize) {
    let mut parts = [""; 3];
    let mut count = 0_usize;
    let mut depth = 0_i32;
    let mut start = 0_usize;
    for (offset, ch) in inner.char_indices() {
        match ch {
            '[' | '(' | '<' | '{' => depth = depth.saturating_add(1_i32),
            ']' | ')' | '>' | '}' => depth = depth.saturating_sub(1_i32),
            _ if ch == separator && depth == 0_i32 => {
                if let Some(slot) = parts.get_mut(count) {
                    *slot = inner.get(start..offset).unwrap_or_default().trim();
                }
                count = count.saturating_add(1);
                start = offset.saturating_add(ch.len_utf8());
            }
            _ => {}
        }
    }
    if let Some(slot) = parts.get_mut(count) {
        *slot = inner.get(start..).unwrap_or_default().trim();
    }
    count = count.saturating_add(1);
    (parts, count)
}

/// Splits `inner` on top-level commas (outside brackets, parentheses, and angle brackets).
fn split_top_level(inner: &str, separator: char) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0_i32;
    let mut start = 0_usize;
    for (offset, ch) in inner.char_indices() {
        match ch {
            '[' | '(' | '<' | '{' => depth = depth.saturating_add(1_i32),
            ']' | ')' | '>' | '}' => depth = depth.saturating_sub(1_i32),
            _ if ch == separator && depth == 0_i32 => {
                parts.push(inner.get(start..offset).unwrap_or_default().trim());
                start = offset.saturating_add(ch.len_utf8());
            }
            _ => {}
        }
    }
    parts.push(inner.get(start..).unwrap_or_default().trim());
    parts
}

/// Returns the element type a collection type expression yields for `part`: `[T]`, `[]T`,
/// `[T; N]`, `Array<T>`, `Set<T>`, `Vec<T>`, `List<T>`, `list[T]`, `Optional<T>`, `T?` -> `T`;
/// `[K: V]`, `map[K]V`, `Dictionary<K, V>`, `HashMap<K, V>`, `dict[K, V]` -> `K` for keys and
/// `V` for values. A map iterated directly yields pairs, which have no single element type,
/// except a Go `map[K]V`, whose indexed or second ranged element is a `V`.
/// Go's `iter.Seq[T]` yields `T`; `iter.Seq2[K, V]` yields `K` and `V`, but iterated directly
/// the bound variable may be either, so it has no single element type. A Go channel
/// (`chan T`, `<-chan T`, `chan<- T`) yields `T` when ranged over or received from.
#[expect(
    clippy::too_many_lines,
    reason = "matches standard collection, map, pointer, and span generic containers across languages"
)]
fn element_type_expr<'raw>(raw: &'raw str, part: ElementPart) -> Option<&'raw str> {
    let ty = raw
        .trim()
        .trim_start_matches('&')
        .trim_start_matches("mut ")
        .trim_start_matches(['*', '&'])
        .trim()
        .trim_end_matches(['?', '!'])
        .trim();
    let choose = |key: &'raw str, value: &'raw str| -> Option<&'raw str> {
        match part {
            ElementPart::Keys => Some(key),
            ElementPart::Values => Some(value),
            ElementPart::Element => None,
        }
    };
    if let Some(elem) = ty
        .strip_prefix("<-chan")
        .or_else(|| ty.strip_prefix("chan<-"))
        .or_else(|| ty.strip_prefix("chan"))
        .filter(|elem| elem.starts_with([' ', '\t', '(', '*', '[']))
    {
        return (part == ElementPart::Element).then(|| elem.trim());
    }
    let trimmed_ty = ty.strip_prefix("readonly ").map_or(ty, str::trim_start);
    if let Some(elem) = trimmed_ty
        .strip_prefix("[]")
        .or_else(|| trimmed_ty.strip_suffix("[]"))
    {
        return (part == ElementPart::Element).then(|| elem.trim());
    }
    if let Some(rest) = trimmed_ty.strip_prefix("map[")
        && let Some(close) = rest.find(']')
    {
        let value = rest
            .get(close.saturating_add(1)..)
            .unwrap_or_default()
            .trim();
        // Go: `m[k]` and the second `range` variable are the map's values.
        if part == ElementPart::Element {
            return (!value.is_empty()).then_some(value);
        }
        return choose(rest.get(..close).unwrap_or_default().trim(), value);
    }
    if let Some(inner) = trimmed_ty
        .strip_prefix('[')
        .and_then(|rest| rest.strip_suffix(']'))
    {
        let ([key, value, _], colon_count) = split_top_level_3(inner, ':');
        if colon_count == 2 {
            return choose(key, value);
        }
        let ([elem, _, _], _) = split_top_level_3(inner, ';');
        return (part == ElementPart::Element && !elem.is_empty()).then_some(elem);
    }
    let open = trimmed_ty.find(['<', '['])?;
    let close = trimmed_ty.rfind(['>', ']'])?;
    // Java names a type by its `/`-separated key (`java/util/List<com/acme/Pet>`).
    let written_head = normalize_type_name(trimmed_ty.get(..open)?);
    let head = written_head.rsplit('/').next().unwrap_or(written_head);
    let (args_buf, args_count) =
        split_top_level_3(trimmed_ty.get(open.saturating_add(1)..close)?, ',');
    let args_slice = args_buf.get(..args_count.min(3)).unwrap_or(&[]);
    match (head, args_count, args_slice) {
        (
            "Array"
            | "ReadonlyArray"
            | "ContiguousArray"
            | "ArraySlice"
            | "Set"
            | "ReadonlySet"
            | "WeakSet"
            | "HashSet"
            | "BTreeSet"
            | "Vec"
            | "VecDeque"
            | "List"
            | "ArrayList"
            | "LinkedList"
            | "Collection"
            | "Iterable"
            | "Iterator"
            | "Sequence"
            | "Optional"
            | "Option"
            | "list"
            | "set"
            | "frozenset"
            | "Seq"
            | "Queue"
            | "Deque"
            | "ArrayDeque"
            | "SortedSet"
            | "NavigableSet"
            | "TreeSet"
            | "LinkedHashSet"
            | "PriorityQueue"
            | "ImmutableList"
            | "ImmutableSet"
            | "AsyncIterator"
            | "AsyncIterable"
            // TS/JS: what `await` of a `Promise<T>` yields (the TS extractor lowers an
            // awaited value as the element of the awaited expression).
            | "Promise"
            | "PromiseLike"
            | "vector"
            | "deque"
            | "unordered_set"
            | "span"
            | "initializer_list"
            | "UnsafeBufferPointer"
            | "UnsafeMutableBufferPointer"
            | "UnsafePointer"
            | "UnsafeMutablePointer"
            | "Span"
            | "MutableSpan",
            1,
            [elem],
        ) => (part == ElementPart::Element).then_some(*elem),
        (
            "Dictionary" | "HashMap" | "BTreeMap" | "Map" | "ReadonlyMap" | "WeakMap"
            | "Record" | "ReadonlyRecord" | "TreeMap" | "LinkedHashMap" | "dict"
            | "defaultdict" | "DefaultDict" | "ChainMap"
            | "Mapping" | "OrderedDict" | "Seq2" | "ImmutableMap" | "SortedMap" | "NavigableMap"
            | "ConcurrentHashMap" | "unordered_map" | "map",
            2,
            [key, value],
        ) => choose(key, value),
        ("Generator" | "AsyncGenerator", _, [elem, ..]) => {
            (part == ElementPart::Element).then_some(*elem)
        }
        _ => None,
    }
}

/// How many element accesses the index groups of `suffix` (`[l]`, `[i][j]`) make: a slice
/// group (`[1:]`, `[a..b]`) keeps the collection's type. `None` when `suffix` is not only
/// balanced `[...]` groups.
fn index_groups(suffix: &str) -> Option<usize> {
    index_group_tokens(suffix).map(|tokens| tokens.len())
}

/// Inner tokens of each non-slice `[...]` index group in `suffix`, or `None` when `suffix`
/// is not only balanced `[...]` groups.
fn index_group_tokens(suffix: &str) -> Option<Vec<&str>> {
    let trimmed = suffix.trim();
    let mut tokens = Vec::new();
    let mut depth = 0_u32;
    let mut group_start = 0_usize;
    for (pos, ch) in trimmed.char_indices() {
        match ch {
            '[' => {
                if depth == 0 {
                    group_start = pos.saturating_add(1);
                }
                depth = depth.saturating_add(1);
            }
            ']' if depth == 1 => {
                depth = 0;
                let group = trimmed.get(group_start..pos).unwrap_or_default();
                if !has_top_level_char(group, ':') && !group.contains("..") {
                    tokens.push(group.trim());
                }
            }
            ']' => {
                depth = depth.saturating_sub(1);
            }
            _ if depth == 0 && !ch.is_whitespace() => return None,
            _ => {}
        }
    }
    (depth == 0).then_some(tokens)
}

/// The type `suffix`'s index groups (`[i]`, `[i][j]`, `[1:]`) read from a value of type `raw`
/// written in `file_id`, with the file that writes it. A named type indexes as the type it
/// is defined as (Go's `type errorMsgs []*Error`).
fn indexed_type_text(
    index: &Workspace,
    file_id: FileId,
    raw: String,
    suffix: &str,
) -> Option<(FileId, String)> {
    index_group_tokens(suffix)?
        .into_iter()
        .try_fold((file_id, raw), |(file, ty), token| {
            let mut current = (file, ty);
            for _ in 0..MAX_ALIAS_HOPS {
                if let Some(elem) = indexed_element_at(&current.1, Some(token)) {
                    return Some((current.0, elem.to_owned()));
                }
                if let Some(sub_ret) = subscript_return_type(index, current.0, &current.1) {
                    return Some(sub_ret);
                }
                current = defined_as_instantiated(index, current.0, &current.1)?;
            }
            None
        })
}

/// The return type of a workspace type's custom `subscript` member (e.g. Swift `subscript`),
/// when every `subscript` declared on that type agrees on one return type.
fn subscript_return_type(
    index: &Workspace,
    file_id: FileId,
    raw: &str,
) -> Option<(FileId, String)> {
    let stripped = raw.trim().trim_start_matches(['*', '&']).trim();
    let TypeLookup::Found(ids) = index.lookup_type(file_id, stripped) else {
        return None;
    };
    let [id] = ids.as_slice() else {
        return None;
    };
    let decl = index.types.get(id.idx())?;
    let cids = index
        .methods_of(*id, "subscript")
        .or_else(|| index.methods_of(*id, "operator[]"))?;
    let subs: Vec<&IndexedCallable> = cids
        .iter()
        .filter_map(|cid| index.callables.get(cid.idx()))
        .filter(|sub| {
            sub.return_types
                .first()
                .is_some_and(|text| !text.is_empty())
        })
        .collect();
    let non_range: Vec<&IndexedCallable> = subs
        .iter()
        .copied()
        .filter(|sub| {
            !sub.param_types.first().is_some_and(|param| {
                matches!(
                    normalize_type_name(param),
                    "Range"
                        | "ClosedRange"
                        | "PartialRangeFrom"
                        | "PartialRangeThrough"
                        | "PartialRangeUpTo"
                        | "RangeExpression"
                        | "UnboundedRange"
                )
            })
        })
        .collect();
    let pool = if non_range.is_empty() {
        subs
    } else {
        non_range
    };
    let mut agreed: Option<(FileId, String)> = None;
    for sub in pool {
        let Some(ret) = sub.return_types.first().filter(|text| !text.is_empty()) else {
            continue;
        };
        match &agreed {
            Some((_, prev)) if prev != ret => return None,
            Some(_) => {}
            None => agreed = Some((sub.file_id, ret.clone())),
        }
    }
    let (ret_file, raw_ret_ty) = agreed?;
    let ret_ty =
        nested_in_owner_scope(index, ret_file, Some(&decl.name), &raw_ret_ty).unwrap_or(raw_ret_ty);
    let mut args: Vec<(FileId, String)> = Vec::new();
    for_each_bracket_arg(stripped, |arg| {
        args.push((file_id, arg.trim().to_owned()));
    });
    match substitute_type_params(&ret_ty, ret_file, &decl.type_params, &args) {
        Substitution::Argument(arg_file, arg) => Some((arg_file, arg.to_owned())),
        Substitution::Declared(text) => Some((ret_file, text.to_owned())),
        Substitution::Container(text, _) => Some((ret_file, text)),
    }
}

/// How many named types an index follows to the collection type they are defined as.
const MAX_ALIAS_HOPS: u8 = 4;

/// The type a lone named type `raw` (written in `file_id`) is defined as, with its file.
fn defined_as(index: &Workspace, file_id: FileId, raw: &str) -> Option<(FileId, String)> {
    let stripped = raw.trim().trim_start_matches(['*', '&']).trim();
    let TypeLookup::Found(ids) = index.lookup_type(file_id, stripped) else {
        return None;
    };
    let [id] = ids.as_slice() else {
        return None;
    };
    let decl = index.types.get(id.idx())?;
    if decl.kind != TypeKind::Alias || !decl.type_params.is_empty() {
        return None;
    }
    let target = decl.alias_target.as_deref()?;
    let qualified = qualify_generic_args_in_scope(index, decl.file_id, Some(&decl.name), target);
    Some((decl.file_id, qualified))
}

/// Qualifies top-level generic type arguments inside `target` (e.g. `Rope<_Chunk>` declared
/// inside `BigString~_Rope` -> `Rope<BigString~_Chunk>`) via [`nested_in_owner_scope`].
fn qualify_generic_args_in_scope(
    index: &Workspace,
    file_id: FileId,
    owner_scope: Option<&str>,
    target: &str,
) -> String {
    let Some(open) = target.find('<') else {
        return nested_in_owner_scope(index, file_id, owner_scope, target)
            .unwrap_or_else(|| target.to_owned());
    };
    let Some(close) = target.rfind('>') else {
        return target.to_owned();
    };
    let (Some(head), Some(inner), Some(tail)) = (
        target.get(..open),
        target.get(open.saturating_add(1)..close),
        target.get(close.saturating_add(1)..),
    ) else {
        return target.to_owned();
    };
    let args: Vec<String> = split_top_level(inner, ',')
        .into_iter()
        .map(|arg| {
            nested_in_owner_scope(index, file_id, owner_scope, arg)
                .unwrap_or_else(|| arg.trim().to_owned())
        })
        .collect();
    format!("{head}<{}>{tail}", args.join(", "))
}

/// The type indexing a value of type `raw` yields: `[]T`, `[N]T`, `T[]`, `[T]`, `[T; N]`, `Vec<T>`,
/// `list[T]` -> `T`; `map[K]V`, `[K: V]`, `HashMap<K, V>`, `dict[K, V]` -> `V`.
fn indexed_element(raw: &str) -> Option<&str> {
    indexed_element_at(raw, None)
}

/// Like [`indexed_element`], also resolving literal integer indices into `tuple[A, B, ...]`
/// when `index_token` is supplied.
fn indexed_element_at<'raw>(raw: &'raw str, index_token: Option<&str>) -> Option<&'raw str> {
    let ty = raw.trim().trim_start_matches(['*', '&']).trim();
    if let Some(open) = ty.find('[')
        && ty.ends_with(']')
    {
        let head = normalize_type_name(ty.get(..open)?);
        let short_head = head.rsplit('.').next().unwrap_or(head);
        if matches!(short_head, "tuple" | "Tuple") {
            let inner = ty.get(open.saturating_add(1)..ty.len().saturating_sub(1))?;
            let args = split_top_level(inner, ',');
            if args.len() == 2 && args.get(1) == Some(&"...") {
                return args.first().copied().filter(|elem| !elem.is_empty());
            }
            if args.last() == Some(&"...") {
                return None;
            }
            let pos = index_token?.trim().parse::<isize>().ok()?;
            let idx = if pos >= 0 {
                usize::try_from(pos).ok()?
            } else {
                args.len()
                    .checked_sub(usize::try_from(pos.checked_neg()?).ok()?)?
            };
            return args.get(idx).copied().filter(|elem| !elem.is_empty());
        }
    }
    // Java's and C's array `T[]`.
    if let Some(elem) = ty.strip_suffix("[]").map(str::trim)
        && !elem.is_empty()
    {
        return Some(elem);
    }
    // Go's fixed array `[N]T`.
    if let Some(rest) = ty.strip_prefix('[')
        && let Some(close) = rest.find(']')
        && close > 0
        && !rest
            .get(..close)
            .unwrap_or_default()
            .contains([':', ';', '[', '<'])
        && let Some(elem) = rest.get(close.saturating_add(1)..).map(str::trim)
        && !elem.is_empty()
    {
        return Some(elem);
    }
    element_type_expr(ty, ElementPart::Values)
        .or_else(|| element_type_expr(ty, ElementPart::Element))
}

/// Whether `raw` is a generic type (`iter.Seq2[K, V]`, `Stream<T>`) that
/// [`element_type_expr`] cannot see into: its elements are then of unknown type, and never the
/// collection type itself (which a `[]T` or `map[K]V` resolves to).
fn is_opaque_generic(raw: &str) -> bool {
    let ty = raw
        .trim()
        .trim_start_matches('&')
        .trim_start_matches("mut ")
        .trim_start_matches(['*', '&'])
        .trim();
    !ty.starts_with('[') && !ty.starts_with("map[") && ty.contains(['[', '<'])
}

/// The declared (raw) type of the `return_index`th result of a method call `recv.method(args)`
/// on a workspace type.
pub(super) fn returned_type_text(
    index: &Workspace,
    registry: &Registry,
    (file_id, enclosing_callable, call_span): (FileId, Option<CallableId>, Span),
    (expr, return_index): (&str, usize),
    depth: u8,
) -> Option<(FileId, String)> {
    if depth > 4 || !expr.ends_with(')') {
        return None;
    }
    let callee_part = expr.get(..trailing_call_open(expr)?)?.trim();
    let (callee, _) = split_member_type_args(callee_part);
    let Some((prefix, method, is_path)) = split_last_member(callee) else {
        return bare_returned_type_text(
            index,
            registry,
            (file_id, enclosing_callable, call_span),
            (callee, return_index),
        );
    };
    let ResolvedType::Internal(inner) = resolve_chain(
        index,
        registry,
        file_id,
        enclosing_callable,
        call_span,
        prefix,
        is_path,
        depth.saturating_add(1),
    ) else {
        return None;
    };
    method_return(
        index,
        (&inner.name, &inner.ids),
        method,
        call_arg_count(expr),
        return_index,
    )
}

/// The declared (raw) type of the `return_index`th result of a bare call `f(args)` of a
/// workspace function: one the file imports by name (re-exports followed), else the one the
/// file declares itself. A function is read like a method ([`returned_type_text`]), so
/// `for x in load()` and `load()[0]` have the element type `-> list[T]` declares. `None` for
/// a name a local binding shadows, a generic function (its result depends on the call's type
/// arguments), and same-named declarations that disagree.
fn bare_returned_type_text(
    index: &Workspace,
    registry: &Registry,
    (file_id, enclosing_callable, call_span): (FileId, Option<CallableId>, Span),
    (callee, return_index): (&str, usize),
) -> Option<(FileId, String)> {
    if callee.is_empty()
        || !callee.chars().all(|ch| ch.is_alphanumeric() || ch == '_')
        || find_binding_in_scope(index, file_id, enclosing_callable, call_span, callee)
            .is_some_and(|binding| binding.enclosing_callable.is_some())
    {
        return None;
    }
    let declared = |callable: &IndexedCallable| {
        (callable.owner_type.is_none() && callable.type_params.is_empty())
            .then(|| callable.return_types.get(return_index))
            .flatten()
            .filter(|ret| !ret.is_empty())
            .map(|ret| (callable.file_id, ret.clone()))
    };
    if let Some(import) = index
        .find_import(file_id, callee)
        .and_then(|import_idx| index.files.get(file_id.idx())?.imports.get(import_idx))
    {
        // The file also declares the name: which of the two a call runs is not known here.
        if !index.file_callables_named(file_id, callee).is_empty() {
            return None;
        }
        let symbol = import.symbol.as_deref()?;
        let (ResolvedType::Package(scope), resolved_symbol) =
            match_file_import_with_symbol(index, registry, file_id, callee)?
        else {
            return None;
        };
        let name = resolved_symbol.as_deref().unwrap_or(symbol);
        return declared(package_function_decl(index, &scope, name, return_index, 0)?);
    }
    let mut agreed: Option<(FileId, String)> = None;
    for &cid in index.file_callables_named(file_id, callee) {
        let Some(callable) = index.callables.get(cid.idx()) else {
            continue;
        };
        if callable.owner_type.is_some() {
            continue;
        }
        let found = declared(callable)?;
        match &agreed {
            Some(seen) if *seen != found => return None,
            Some(_) => {}
            None => agreed = Some(found),
        }
    }
    agreed
}

/// Finds the declared (raw) type text of `expr`: a local or parameter with an explicit type, an
/// alias of one, or a field (`self.items`, `cfg.items`) of a resolved workspace type.
pub(crate) fn declared_type_text(
    index: &Workspace,
    registry: &Registry,
    (file_id, enclosing_callable, call_span): (FileId, Option<CallableId>, Span),
    raw_expr: &str,
    depth: u8,
) -> Option<(FileId, String)> {
    if depth > 4 {
        return None;
    }
    let expr = raw_expr.trim();
    if let Some((prefix, field)) = expr.rsplit_once('.') {
        let owner = resolve_expr_type(
            index,
            registry,
            file_id,
            enclosing_callable,
            call_span,
            prefix,
            depth.saturating_add(1),
        );
        let ResolvedType::Internal(inner) = owner else {
            return None;
        };
        return index.find_type_field(&inner.ids, field.trim(), 0);
    }
    let binding = find_binding_in_scope(index, file_id, enclosing_callable, call_span, expr)
        .or_else(|| imported_global_binding(index, file_id, expr))?;
    match &binding.source {
        BindingSource::ExplicitType { type_name } => Some((binding.file_id, type_name.clone())),
        BindingSource::Alias { target } | BindingSource::FieldAccess { expr: target } => {
            declared_type_text(
                index,
                registry,
                (binding.file_id, binding.enclosing_callable, binding.span),
                target,
                depth.saturating_add(1),
            )
        }
        // `fields = self.collect()`: the declared return type of the call.
        BindingSource::CallReturn {
            expr: call,
            return_index,
        } => returned_type_text(
            index,
            registry,
            (binding.file_id, binding.enclosing_callable, binding.span),
            (call, usize::try_from(*return_index).ok()?),
            depth.saturating_add(1),
        ),
        BindingSource::CollectionElem { collection: _ }
        | BindingSource::CollectionKey { collection: _ }
        | BindingSource::FunctionValue { target: _ }
        | BindingSource::Merged { targets: _ }
        | BindingSource::OrFallback {
            declared: _,
            fallback: _,
        } => None,
        BindingSource::LambdaParam {
            call: _,
            arg_index: _,
            param_index: _,
            declared: _,
        } => lambda_param_type(
            index,
            registry,
            (binding.file_id, binding.enclosing_callable, binding.span),
            &binding.source,
            depth.saturating_add(1),
        ),
    }
}

/// Resolves the key a `for key := range collection` binds to from the collection's declared or
/// returned map type (`map[K]V`, `[K: V]`) or func iterator (`func(yield func(K) bool)`,
/// `iter.Seq[K]`, or an iterator function itself: `range q.Levels`); `None` for any other
/// collection.
fn resolve_declared_key(
    index: &Workspace,
    registry: &Registry,
    scope: (FileId, Option<CallableId>, Span),
    collection: &str,
    depth: u8,
) -> Option<ResolvedType> {
    let base = collection.trim();
    let (decl_file, key) = declared_type_text(index, registry, scope, base, depth)
        .or_else(|| returned_type_text(index, registry, scope, (base, 0), depth))
        .and_then(|(decl_file, raw)| {
            element_type_expr(&raw, ElementPart::Keys)
                .or_else(|| func_iterator_key(&raw))
                .map(|key| (decl_file, key.to_owned()))
        })
        .or_else(|| iterator_function_key(index, registry, scope, base, depth))?;
    let resolved = classify_type_expr(index, registry, decl_file, &key);
    (resolved != ResolvedType::Unknown).then_some(resolved)
}

/// The first value a Go func iterator type yields: `K` of `func(yield func(K, ..) bool)`,
/// `iter.Seq[K]` or `iter.Seq2[K, V]`.
fn func_iterator_key(raw: &str) -> Option<&str> {
    let ty = raw.trim();
    if let Some(args) = ty
        .strip_prefix("iter.Seq2[")
        .or_else(|| ty.strip_prefix("iter.Seq["))
        .and_then(|rest| rest.strip_suffix(']'))
    {
        return split_top_level(args, ',')
            .first()
            .map(|key| key.trim())
            .filter(|key| !key.is_empty());
    }
    match func_type_params(ty)?.as_slice() {
        [yield_param] => yield_key(unnamed_param(yield_param)),
        _ => None,
    }
}

/// `K` of a yield function type `func(K, ..) bool`.
fn yield_key(yield_type: &str) -> Option<&str> {
    let ty = yield_type.trim();
    let params = func_type_params(ty)?;
    (func_type_return(ty, 0)?.trim() == "bool")
        .then(|| params.first().map(|key| unnamed_param(key)))
        .flatten()
        .filter(|key| !key.is_empty())
}

/// The top-level parameters of a `func(..)` type, as written (`l Level`, `int`).
fn func_type_params(func_type: &str) -> Option<Vec<&str>> {
    let inner = func_type.trim().strip_prefix("func")?.trim_start();
    let close = matching_close_paren(inner)?;
    let params = inner.get(1..close)?.trim();
    Some(if params.is_empty() {
        Vec::new()
    } else {
        split_top_level_commas(params)
    })
}

/// Byte offset of the `)` closing the `(` that starts `text`.
fn matching_close_paren(text: &str) -> Option<usize> {
    if !text.starts_with('(') {
        return None;
    }
    let mut depth = 0_usize;
    for (pos, ch) in text.char_indices() {
        match ch {
            '(' | '[' | '{' => depth = depth.saturating_add(1),
            ')' | ']' | '}' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(pos);
                }
            }
            _ => {}
        }
    }
    None
}

/// The type of a Go parameter written with or without its name (`l Level` -> `Level`).
fn unnamed_param(param: &str) -> &str {
    let trimmed = param.trim();
    match trimmed.split_once(char::is_whitespace) {
        Some((name, ty)) if name.chars().all(|ch| ch.is_alphanumeric() || ch == '_') => ty.trim(),
        _ => trimmed,
    }
}

/// The key that ranging over an iterator function itself yields (`range q.Levels`, `range
/// m.All`, with `func Levels(yield func(Level) bool)`): its one `yield` parameter, when every
/// free function or method that `collection` can name agrees on it.
fn iterator_function_key(
    index: &Workspace,
    registry: &Registry,
    (file_id, enclosing_callable, call_span): (FileId, Option<CallableId>, Span),
    collection: &str,
    depth: u8,
) -> Option<(FileId, String)> {
    let candidates: Vec<CallableId> = if let Some((prefix, name, is_path)) =
        split_last_member(collection)
    {
        match resolve_chain(
            index,
            registry,
            file_id,
            enclosing_callable,
            call_span,
            prefix,
            is_path,
            depth.saturating_add(1),
        ) {
            ResolvedType::Package(dir) => free_functions(index, index.scope_callables(&dir), name),
            ResolvedType::Internal(inner) => inner
                .ids
                .iter()
                .filter_map(|id| index.methods_of(*id, name))
                .flatten()
                .copied()
                .collect(),
            ResolvedType::External {
                is_stdlib: _,
                origin: _,
                member: _,
            }
            | ResolvedType::Union(_)
            | ResolvedType::Builtin
            | ResolvedType::InterfaceLiteral(_)
            | ResolvedType::Unknown => Vec::new(),
        }
    } else {
        // A variable of that name shadows the function, whatever its (unknown) type.
        if find_binding_in_scope(index, file_id, enclosing_callable, call_span, collection)
            .is_some()
        {
            return None;
        }
        let dir = index.files.get(file_id.idx())?.dir_path.as_str();
        let same_dir = index
            .callables_by_dir
            .get(dir)
            .map_or(&[][..], Vec::as_slice);
        free_functions(index, same_dir, collection)
    };
    let mut found: Option<(FileId, String)> = None;
    for cid in candidates {
        let callable = index.callables.get(cid.idx())?;
        let [yield_param] = callable.param_types.as_slice() else {
            return None;
        };
        if !callable.return_types.is_empty() {
            return None;
        }
        let key = yield_key(yield_param)?;
        match &found {
            Some((_, seen)) if seen != key => return None,
            Some(_) => {}
            None => found = Some((callable.file_id, key.to_owned())),
        }
    }
    found
}

/// The free functions (no owner type) named `name` among `cids`.
fn free_functions(index: &Workspace, cids: &[CallableId], name: &str) -> Vec<CallableId> {
    cids.iter()
        .copied()
        .filter(|cid| {
            index
                .callables
                .get(cid.idx())
                .is_some_and(|callable| callable.owner_type.is_none() && callable.name == name)
        })
        .collect()
}

/// The top-level function `name` that code of `file_id` reaches through the injection
/// marker `marker` ([`Adapter::injected_definition_files`]): the one the nearest listed file
/// defines, never `requester` itself (a pytest fixture that requests its own name overrides
/// the one further out). `None` when `marker` is no injection marker of the file's language
/// or no listed file defines the name.
pub(crate) fn injected_definition<'idx>(
    index: &'idx Workspace,
    registry: &Registry,
    file_id: FileId,
    (marker, name): (&str, &str),
    requester: Option<CallableId>,
) -> Option<&'idx IndexedCallable> {
    let file = index.files.get(file_id.idx())?;
    let adapter = registry.by_id(file.language_id)?;
    if let Some(prefix) = adapter.injected_binding_prefix() {
        let binding_name = format!("{prefix}{name}");
        let req_span = requester
            .and_then(|cid| index.callables.get(cid.idx()))
            .map(|callable| callable.span);
        return adapter
            .injected_definition_files(&file.rel_path, marker)
            .iter()
            .filter_map(|path| index.file_by_path(path))
            .find_map(|defining| {
                index
                    .file_bindings_named(defining, &binding_name)
                    .filter(|binding| {
                        binding.enclosing_callable.is_none()
                            && (defining != file_id
                                || req_span.is_none_or(|span| {
                                    binding.scope_span.start_byte <= span.start_byte
                                        && span.end_byte <= binding.scope_span.end_byte
                                }))
                    })
                    .find_map(|binding| {
                        let BindingSource::FunctionValue { target } = &binding.source else {
                            return None;
                        };
                        let (owner_opt, short) = target
                            .rsplit_once('.')
                            .map_or((None, target.as_str()), |(owner, short)| {
                                (Some(owner), short)
                            });
                        if defining != file_id && owner_opt.is_some() {
                            return None;
                        }
                        index
                            .file_callables_named(defining, short)
                            .iter()
                            .filter_map(|cid| index.callables.get(cid.idx()))
                            .find(|callable| {
                                callable.owner_type.as_deref() == owner_opt
                                    && !callable.is_initializer
                                    && callable.superseded_at.is_none()
                                    && Some(callable.id) != requester
                            })
                    })
            });
    }
    adapter
        .injected_definition_files(&file.rel_path, marker)
        .iter()
        .filter_map(|path| index.file_by_path(path))
        .find_map(|defining| {
            index
                .file_callables_named(defining, name)
                .iter()
                .filter_map(|cid| index.callables.get(cid.idx()))
                .find(|callable| {
                    callable.owner_type.is_none()
                        && !callable.is_initializer
                        && callable.superseded_at.is_none()
                        && Some(callable.id) != requester
                })
        })
}

/// The external module and the type in it that the type text `written` of file `file_id`
/// names, as the file's adapter reads them from the import that binds the name `written`
/// starts with ([`Adapter::external_type_identity`]). `None` where the adapter keeps the
/// written name.
fn declared_external_identity(
    index: &Workspace,
    registry: &Registry,
    file_id: FileId,
    written: &str,
) -> Option<(String, Option<String>)> {
    let file = index.files.get(file_id.idx())?;
    let adapter = registry.by_id(file.language_id)?;
    let name = written
        .split_once(['<', '['])
        .map_or(written, |(before, _)| before)
        .trim();
    // The import whose bound name starts the type: the longest dotted prefix that is one
    // (`import a.b` binds `a.b` as well as `a`).
    let mut prefix = name;
    let import = loop {
        if let Some(found) = index
            .find_import(file_id, prefix)
            .and_then(|import_idx| file.imports.get(import_idx))
        {
            break found;
        }
        prefix = prefix.rsplit_once('.')?.0;
    };
    adapter.external_type_identity(
        name,
        (
            import.path.as_str(),
            import.symbol.as_deref(),
            import.alias.as_deref(),
        ),
    )
}

/// Whether `ty` (a cleaned type expression of a file in `language`) is the language's top
/// type, which every value has and which names no methods to call: Python `Any`/`object`,
/// TypeScript `any`/`unknown`, Go `any`, Swift `Any`/`AnyObject`. (Java's `Object` is not:
/// calls on it compile only for `Object`'s own methods, which are real boundaries.)
fn is_top_type(language: Option<&str>, raw_ty: &str) -> bool {
    let ty = trim_fast(raw_ty);
    match language {
        Some("python") => matches!(
            ty.strip_prefix("typing.")
                .or_else(|| ty.strip_prefix("typing_extensions."))
                .unwrap_or(ty),
            "Any" | "object"
        ),
        Some("ts" | "tsx" | "js" | "jsx") => matches!(ty, "any" | "unknown"),
        Some("go") => ty == "any",
        Some("swift") => matches!(ty, "Any" | "AnyObject"),
        _ => false,
    }
}

/// Resolves the element a `for x in collection` / closure parameter binds to from the
/// collection's declared or returned type (`[T]`, `Vec<T>`, `[K: V].values`, `iter.Seq[T]`,
/// ...). `Some(Unknown)` for a generic collection whose element type is not known.
fn resolve_declared_element(
    index: &Workspace,
    registry: &Registry,
    scope: (FileId, Option<CallableId>, Span),
    collection: &str,
    depth: u8,
) -> Option<ResolvedType> {
    let (base, part) = split_element_view(collection);
    let (mut decl_file, mut raw) = declared_type_text(index, registry, scope, base, depth)
        .or_else(|| returned_type_text(index, registry, scope, (base, 0), depth))?;
    let mut found_elem: Option<String> = None;
    for _ in 0..=MAX_ALIAS_HOPS {
        if let Some(elem) = element_type_expr(&raw, part) {
            found_elem = Some(elem.to_owned());
            break;
        }
        if part == ElementPart::Element
            && matches!(
                file_language(index, decl_file),
                Some("ts" | "tsx" | "js" | "jsx")
            )
            && (raw.trim_start().starts_with("Record<")
                || raw.trim_start().starts_with("ReadonlyRecord<"))
            && let Some(val) = element_type_expr(&raw, ElementPart::Values)
        {
            found_elem = Some(val.to_owned());
            break;
        }
        let Some((next_file, next_ty)) = defined_as_instantiated(index, decl_file, &raw) else {
            break;
        };
        decl_file = next_file;
        raw = next_ty;
    }
    let Some(elem) = found_elem.as_deref() else {
        return is_opaque_generic(&raw).then_some(ResolvedType::Unknown);
    };
    // `any[]`, `list[Any]`: the element is declared, as a value of any type at all.
    if is_top_type(file_language(index, decl_file), elem) {
        return Some(ResolvedType::Unknown);
    }
    let resolved = classify_type_expr(index, registry, decl_file, elem);
    (resolved != ResolvedType::Unknown).then_some(resolved)
}

/// Like [`defined_as`], also instantiating parameterized `TypeKind::Alias` declarations when
/// `raw` supplies bracketed type arguments (`EventMap<Events>`).
fn defined_as_instantiated(
    index: &Workspace,
    file_id: FileId,
    raw: &str,
) -> Option<(FileId, String)> {
    if let Some(simple) = defined_as(index, file_id, raw) {
        return Some(simple);
    }
    let stripped = raw.trim().trim_start_matches(['*', '&']).trim();
    let TypeLookup::Found(ids) = index.lookup_type(file_id, stripped) else {
        return None;
    };
    let [id] = ids.as_slice() else {
        return None;
    };
    let decl = index.types.get(id.idx())?;
    if decl.kind != TypeKind::Alias || decl.type_params.is_empty() {
        return None;
    }
    let target = decl.alias_target.as_deref()?;
    let type_args = written_type_args(file_id, stripped);
    if type_args.is_empty() {
        return None;
    }
    let (target_file, substituted) =
        instantiate_alias_target(decl.file_id, target, &decl.type_params, &type_args);
    let qualified =
        qualify_generic_args_in_scope(index, target_file, Some(&decl.name), &substituted);
    Some((target_file, qualified))
}
